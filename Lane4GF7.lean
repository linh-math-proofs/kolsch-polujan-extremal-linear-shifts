module

public import Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KolschPolujan2302

abbrev V7 := Fin 7 → ZMod 2
abbrev W14 := Fin 14 → ZMod 2

def fst7 (z : W14) : V7 := fun i => z ⟨i.val, by omega⟩

def snd7 (z : W14) : V7 := fun i => z ⟨i.val + 7, by omega⟩

def pair7 (x y : V7) : W14 :=
  fun k => if hk : k.val < 7 then x ⟨k.val, hk⟩ else y ⟨k.val - 7, by omega⟩

@[simp]
lemma fst7_pair7 (x y : V7) : fst7 (pair7 x y) = x := by
  funext i
  simp [fst7, pair7, i.isLt]

@[simp]
lemma snd7_pair7 (x y : V7) : snd7 (pair7 x y) = y := by
  funext i
  have hlt : ¬ (i.val + 7 < 7) := by omega
  have hsub : i.val + 7 - 7 = i.val := by omega
  simp [snd7, pair7, hlt, hsub]

@[simp]
lemma pair7_fst7_snd7 (z : W14) : pair7 (fst7 z) (snd7 z) = z := by
  funext k
  by_cases hk : k.val < 7
  · simp [pair7, fst7, hk]
  · have hadd : k.val - 7 + 7 = k.val := by omega
    simp [pair7, snd7, hk, hadd]

def pair7Equiv : V7 × V7 ≃ W14 where
  toFun p := pair7 p.1 p.2
  invFun z := (fst7 z, snd7 z)
  left_inv p := by
    rcases p with ⟨x, y⟩
    simp
  right_inv z := pair7_fst7_snd7 z

lemma pair7_add (x₁ x₂ y₁ y₂ : V7) :
    pair7 (x₁ + x₂) (y₁ + y₂) = pair7 x₁ y₁ + pair7 x₂ y₂ := by
  funext k
  by_cases hk : k.val < 7 <;> simp [pair7, hk]

lemma dot_pair7 (u v x y : V7) :
    dot (pair7 u v) (pair7 x y) = dot u x + dot v y := by
  unfold dot
  change Finset.univ.sum (fun k : Fin (7 + 7) => pair7 u v k * pair7 x y k) = _
  rw [Fin.sum_univ_add]
  have h1 : Finset.univ.sum (fun i : Fin 7 => pair7 u v (Fin.castAdd 7 i) * pair7 x y (Fin.castAdd 7 i)) =
      Finset.univ.sum (fun i : Fin 7 => u i * x i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [pair7, Fin.castAdd, i.isLt]
  have h2 : Finset.univ.sum (fun i : Fin 7 => pair7 u v (Fin.natAdd 7 i) * pair7 x y (Fin.natAdd 7 i)) =
      Finset.univ.sum (fun i : Fin 7 => v i * y i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hlt : ¬ (7 + i.val < 7) := by omega
    have hsub : 7 + i.val - 7 = i.val := by omega
    simp [pair7, Fin.natAdd, hlt, hsub]
  rw [h1, h2]

lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma vec_add_self {n : ℕ} (u : Fin n → ZMod 2) : u + u = 0 := by
  funext i
  exact zmod2_add_self (u i)

lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

lemma dot_comm_v {n : ℕ} (x y : Fin n → ZMod 2) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

lemma dot_add_left {n : ℕ} (x₁ x₂ y : Fin n → ZMod 2) :
    dot (x₁ + x₂) y = dot x₁ y + dot x₂ y := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [add_mul]

lemma dot_add_right {n : ℕ} (x y₁ y₂ : Fin n → ZMod 2) :
    dot x (y₁ + y₂) = dot x y₁ + dot x y₂ := by
  rw [dot_comm_v, dot_add_left, dot_comm_v y₁ x, dot_comm_v y₂ x]

lemma dot_zero_left {n : ℕ} (y : Fin n → ZMod 2) : dot 0 y = 0 := by
  simp [dot]

lemma dot_zero_right {n : ℕ} (x : Fin n → ZMod 2) : dot x 0 = 0 := by
  simp [dot]

lemma dot_smul_left {n : ℕ} (c : ZMod 2) (x y : Fin n → ZMod 2) :
    dot (c • x) y = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_assoc]

lemma dot_single_left {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) (y : Fin n → ZMod 2) :
    dot (Pi.single i 1) y = y i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma pi_eq_sum_univ {n : ℕ} (x : Fin n → ZMod 2) :
    x = Finset.univ.sum (fun i : Fin n => x i • Pi.single i (1 : ZMod 2)) := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

def chi (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

lemma chi_zero : chi 0 = 1 := rfl
lemma chi_one : chi 1 = -1 := rfl

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

lemma chi_sub (a b : ZMod 2) : chi (a - b) = chi a * chi b := by
  rw [zmod2_sub_eq_add, chi_add]

lemma chi_sq (a : ZMod 2) : (chi a) ^ 2 = 1 := by
  fin_cases a <;> decide

lemma chi_eq_neg_iff : ∀ a b : ZMod 2, chi a = - chi b ↔ a = b + 1 := by
  decide

lemma card_V7 : Fintype.card V7 = 128 := by
  simp [V7, ZMod.card]

lemma sum_chi_dot_V7 (w : V7) :
    Finset.univ.sum (fun x : V7 => chi (dot w x)) = if w = 0 then (128 : ℤ) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [dot_zero_left, chi_zero]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ i : Fin 7, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    rcases hex with ⟨i, hi⟩
    have hwi : w i = 1 := by
      rcases zmod2_eq_zero_or_one (w i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let S : ℤ := Finset.univ.sum (fun x : V7 => chi (dot w x))
    have hneg : S = -S := by
      dsimp [S]
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2)))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Equiv.coe_addRight]
      have hd : dot w (x + Pi.single i 1) = dot w x + 1 := by
        rw [dot_add_right, dot_comm_v w (Pi.single i 1), dot_single_left, hwi]
      rw [hd, chi_add, chi_one]
      ring
    linarith

/-! ### Transported `GF(2^7)` field multiplication on `V7 = Fin 7 → ZMod 2` -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable def gf7Equiv : GaloisField 2 7 ≃ₗ[ZMod 2] V7 :=
  LinearEquiv.ofFinrankEq (GaloisField 2 7) V7 (by
    rw [GaloisField.finrank 2 (by decide : (7 : ℕ) ≠ 0), Module.finrank_fin_fun])

noncomputable def mul7 (a b : V7) : V7 :=
  gf7Equiv (gf7Equiv.symm a * gf7Equiv.symm b)

noncomputable def div7 (a b : V7) : V7 :=
  gf7Equiv ((gf7Equiv.symm a)⁻¹ * gf7Equiv.symm b)

lemma mul7_add (a b c : V7) : mul7 a (b + c) = mul7 a b + mul7 a c := by
  simp [mul7, mul_add]

lemma add_mul7 (a b c : V7) : mul7 (a + b) c = mul7 a c + mul7 b c := by
  simp [mul7, add_mul]

lemma smul_mul7 (r : ZMod 2) (a b : V7) : mul7 (r • a) b = r • mul7 a b := by
  simp [mul7]

lemma mul7_zero (a : V7) : mul7 a 0 = 0 := by
  simp [mul7]

lemma zero_mul7 (a : V7) : mul7 0 a = 0 := by
  simp [mul7]

lemma eq_div7_iff {a y b : V7} (ha : a ≠ 0) : y = div7 a b ↔ mul7 a y = b := by
  have ha' : gf7Equiv.symm a ≠ 0 := by
    intro h
    apply ha
    simpa using congrArg gf7Equiv h
  unfold div7 mul7
  constructor
  · rintro rfl
    simp [mul_inv_cancel_left₀ ha']
  · intro h
    have h' : gf7Equiv.symm a * gf7Equiv.symm y = gf7Equiv.symm b := by
      simpa using congrArg gf7Equiv.symm h
    have hy : gf7Equiv.symm y = (gf7Equiv.symm a)⁻¹ * gf7Equiv.symm b := by
      rw [← h', inv_mul_cancel_left₀ ha']
    simpa using congrArg gf7Equiv hy

/-! ### Maiorana–McFarland family `mm7 G : W14 → V7` and its Walsh transform -/

noncomputable def mm7Core (x y : V7) : V7 :=
  fun j => dot (mul7 (Pi.single j 1) y) x

noncomputable def mm7 (G : V7 → V7) (z : W14) : V7 :=
  mm7Core (fst7 z) (snd7 z) + G (snd7 z)

lemma dot_mm7Core (b x y : V7) : dot b (mm7Core x y) = dot (mul7 b y) x := by
  have hb := pi_eq_sum_univ b
  have hmul : mul7 b y = Finset.univ.sum (fun j : Fin 7 => b j • mul7 (Pi.single j 1) y) := by
    conv_lhs => rw [hb]
    have hlin : (LinearMap.mk (AddHom.mk (fun v : V7 => mul7 v y) (fun u v => add_mul7 u v y))
        (fun r v => smul_mul7 r v y) : V7 →ₗ[ZMod 2] V7)
        (Finset.univ.sum (fun j : Fin 7 => b j • Pi.single j (1 : ZMod 2))) =
        Finset.univ.sum (fun j : Fin 7 => b j • mul7 (Pi.single j 1) y) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp
    exact hlin
  rw [hmul]
  unfold dot mm7Core
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    Finset.univ.sum (fun j : Fin 7 => b j * Finset.univ.sum (fun i : Fin 7 => mul7 (Pi.single j 1) y i * x i))
      = Finset.univ.sum (fun j : Fin 7 => Finset.univ.sum (fun i : Fin 7 => b j * (mul7 (Pi.single j 1) y i * x i))) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
    _ = Finset.univ.sum (fun i : Fin 7 => Finset.univ.sum (fun j : Fin 7 => (b j * mul7 (Pi.single j 1) y i) * x i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    _ = Finset.univ.sum (fun i : Fin 7 => (Finset.univ.sum (fun j : Fin 7 => b j * mul7 (Pi.single j 1) y i)) * x i) := by
        refine Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)

lemma walsh_mm7 (G : V7 → V7) {b : V7} (hb : b ≠ 0) (u v : V7) :
    walsh (fun z => dot b (mm7 G z)) (pair7 u v) =
      (128 : ℤ) * chi (dot b (G (div7 b u)) + dot v (div7 b u)) := by
  unfold walsh
  have h1 :
      Finset.univ.sum (fun z : W14 => if dot b (mm7 G z) - dot (pair7 u v) z = 0 then (1 : ℤ) else -1) =
      Finset.univ.sum (fun z : W14 => chi (dot b (mm7 G z) - dot (pair7 u v) z)) := rfl
  rw [h1, ← Equiv.sum_comp pair7Equiv, Fintype.sum_prod_type_right]
  have hinner : ∀ y : V7,
      Finset.univ.sum (fun x : V7 =>
        chi (dot b (mm7 G (pair7Equiv (x, y))) - dot (pair7 u v) (pair7Equiv (x, y)))) =
      if y = div7 b u then (128 : ℤ) * chi (dot b (G y) + dot v y) else 0 := by
    intro y
    have hrew : ∀ x : V7,
        chi (dot b (mm7 G (pair7Equiv (x, y))) - dot (pair7 u v) (pair7Equiv (x, y))) =
        chi (dot (mul7 b y + u) x) * chi (dot b (G y) + dot v y) := by
      intro x
      dsimp [pair7Equiv, mm7]
      rw [fst7_pair7, snd7_pair7, dot_add_right, dot_mm7Core, dot_pair7, zmod2_sub_eq_add]
      have hexp : dot (mul7 b y) x + dot b (G y) + (dot u x + dot v y) =
          (dot (mul7 b y) x + dot u x) + (dot b (G y) + dot v y) := by ring
      rw [hexp, ← dot_add_left, chi_add]
    simp_rw [hrew, ← Finset.sum_mul, sum_chi_dot_V7]
    have hcond : (mul7 b y + u = 0) ↔ (y = div7 b u) := by
      rw [eq_div7_iff hb]
      constructor
      · intro h
        have h2 : (mul7 b y + u) + u = 0 + u := congrArg (· + u) h
        rw [add_assoc, vec_add_self u, add_zero, zero_add] at h2
        exact h2
      · intro h
        rw [h, vec_add_self u]
    by_cases hy : y = div7 b u
    · have hc : mul7 b y + u = 0 := hcond.mpr hy
      rw [ite_cond_eq_true _ _ (eq_true hc), ite_cond_eq_true _ _ (eq_true hy)]
    · have hc : mul7 b y + u ≠ 0 := mt hcond.mp hy
      simp only [hc, hy, ↓reduceIte, zero_mul]
  simp_rw [hinner]
  simp

theorem mm7_isVectorialBent (G : V7 → V7) : IsVectorialBent (mm7 G) := by
  refine ⟨by omega, by omega, fun b hb => ⟨by omega, fun a => ?_⟩⟩
  rw [← pair7_fst7_snd7 a, walsh_mm7 G hb (fst7 a) (snd7 a)]
  calc
    ((128 : ℤ) * chi (dot b (G (div7 b (fst7 a))) + dot (snd7 a) (div7 b (fst7 a)))) ^ 2
      = (128 : ℤ) ^ 2 * (chi (dot b (G (div7 b (fst7 a))) + dot (snd7 a) (div7 b (fst7 a)))) ^ 2 := by ring
    _ = (128 : ℤ) ^ 2 * 1 := by rw [chi_sq]
    _ = (2 : ℤ) ^ 14 := by norm_num

end KolschPolujan2302

end
