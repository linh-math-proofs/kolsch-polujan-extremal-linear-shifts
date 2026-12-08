module

public import Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace KolschPolujan2302.Lane3

/-!
# Universal Positive Resolution at Output Dimension `m = 2`

While `ExtremalLinearShiftQuestion` is **false** in general (failing already at `(n, m) = (10, 5)`
on the quadratic Maiorana–McFarland map `F(x, y) = x y + y¹²` over `𝔽₃₂`, and unconditionally by
counting at `(n, m) = (14, 7)`), we prove here that for `m = 2` and **every** `n ≥ 1`, **every**
vectorial Boolean bent function `F : 𝔽₂ⁿ → 𝔽₂²` admits linear shifts `F + L₊` and `F + L₋`
attaining both `(+)` and `(-)` extremal value distributions.
-/

private def chi (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

private lemma chi_zero : chi 0 = 1 := rfl

private lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  revert a b
  decide

private lemma chi_sub_eq_add (a b : ZMod 2) : chi (a - b) = chi (a + b) := by
  have h : a - b = a + b := by
    revert a b
    decide
  rw [h]

private lemma chi_pair_cancel (z : ZMod 2) : chi z + chi (z + 1) = 0 := by
  revert z
  decide

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

private lemma vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

private lemma vec_add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun u => u + y) h
    simpa [add_assoc, vec_add_self] using h2
  · rintro rfl
    exact vec_add_self x

private lemma dot_comm_v {n : ℕ} (x y : Fin n → ZMod 2) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

private lemma dot_add_left {n : ℕ} (x₁ x₂ y : Fin n → ZMod 2) :
    dot (x₁ + x₂) y = dot x₁ y + dot x₂ y := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => add_mul (x₁ i) (x₂ i) (y i))

private lemma dot_add_right {n : ℕ} (x y₁ y₂ : Fin n → ZMod 2) :
    dot x (y₁ + y₂) = dot x y₁ + dot x y₂ := by
  rw [dot_comm_v, dot_add_left, dot_comm_v y₁ x, dot_comm_v y₂ x]

private lemma dot_smul_right {n : ℕ} (c : ZMod 2) (x y : Fin n → ZMod 2) :
    dot x (c • y) = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change x i * (c * y i) = c * (x i * y i)
  ring

private lemma dot_zero_left {n : ℕ} (x : Fin n → ZMod 2) : dot 0 x = 0 := by
  simp [dot]

private lemma dot_zero_right {n : ℕ} (x : Fin n → ZMod 2) : dot x 0 = 0 := by
  simp [dot]

private lemma card_fin_zmod2 (n : ℕ) :
    (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
  simp [ZMod.card]

/-- Character orthogonality over `𝔽₂ⁿ = Fin n → ZMod 2`. -/
private lemma sum_chi_dot {n : ℕ} (d : Fin n → ZMod 2) :
    Finset.univ.sum (fun u : Fin n → ZMod 2 => chi (dot u d)) =
      if d = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hd : d = 0
  · subst hd
    rw [Finset.sum_congr rfl (fun u _ => by rw [dot_zero_right, chi_zero])]
    simp
  · simp only [hd, ↓reduceIte]
    have hex : ∃ i₀ : Fin n, d i₀ = 1 := by
      by_contra hall
      push Not at hall
      apply hd
      funext i
      rcases zmod2_eq_zero_or_one (d i) with h0 | h1
      · exact h0
      · exact absurd h1 (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let e : Fin n → ZMod 2 := fun i => if i = i₀ then 1 else 0
    have hdot_e : dot e d = 1 := by
      unfold dot
      rw [Finset.sum_eq_single i₀]
      · simp [e, hi₀]
      · intro j _ hj
        simp [e, hj]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    let S : ℤ := Finset.univ.sum (fun u : Fin n → ZMod 2 => chi (dot u d))
    have hshift : S = Finset.univ.sum (fun u : Fin n → ZMod 2 => chi (dot u d + 1)) := by
      dsimp [S]
      rw [← Equiv.sum_comp (Equiv.addRight e)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      change chi (dot (u + e) d) = chi (dot u d + 1)
      rw [dot_add_left, hdot_e]
    have hdouble : S + S = 0 := by
      conv_lhs =>
        rhs
        rw [hshift]
      dsimp [S]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun u _ => chi_pair_cancel (dot u d))
    linarith

private lemma walsh_eq_sum_chi {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    walsh f a = Finset.univ.sum (fun x : Fin n → ZMod 2 => chi (f x + dot a x)) := by
  unfold walsh
  refine Finset.sum_congr rfl (fun x _ => ?_)
  change chi (f x - dot a x) = chi (f x + dot a x)
  exact chi_sub_eq_add (f x) (dot a x)

/-- Diagonal triple-convolution identity for three Boolean functions summing to `0`. -/
private lemma sum_triple_walsh {n : ℕ}
    (f₁ f₂ f₃ : (Fin n → ZMod 2) → ZMod 2)
    (hsum0 : ∀ z : Fin n → ZMod 2, f₁ z + f₂ z + f₃ z = 0) :
    Finset.univ.sum (fun u₁ : Fin n → ZMod 2 =>
      Finset.univ.sum (fun u₂ : Fin n → ZMod 2 =>
        walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂))) =
      (2 : ℤ) ^ (3 * n) := by
  have hexpand : ∀ u₁ u₂ : Fin n → ZMod 2,
      walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂) =
        Finset.univ.sum (fun x : Fin n → ZMod 2 =>
          Finset.univ.sum (fun y : Fin n → ZMod 2 =>
            Finset.univ.sum (fun z : Fin n → ZMod 2 =>
              chi (f₁ x + f₂ y + f₃ z) * chi (dot u₁ (x + z)) * chi (dot u₂ (y + z))))) := by
    intro u₁ u₂
    rw [walsh_eq_sum_chi f₁ u₁, walsh_eq_sum_chi f₂ u₂, walsh_eq_sum_chi f₃ (u₁ + u₂)]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← chi_add, ← chi_add, ← chi_add, ← chi_add]
    congr 1
    rw [dot_add_left, dot_add_right u₁ x z, dot_add_right u₂ y z]
    ring
  simp_rw [hexpand]
  conv_lhs => enter [2, u₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u₁, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, u₁, 2, x, 2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, y]; rw [Finset.sum_comm]
  have hinner : ∀ x y z : Fin n → ZMod 2,
      Finset.univ.sum (fun u₁ : Fin n → ZMod 2 =>
        Finset.univ.sum (fun u₂ : Fin n → ZMod 2 =>
          chi (f₁ x + f₂ y + f₃ z) * chi (dot u₁ (x + z)) * chi (dot u₂ (y + z)))) =
        chi (f₁ x + f₂ y + f₃ z) *
          (if x = z then (2 : ℤ) ^ n else 0) *
          (if y = z then (2 : ℤ) ^ n else 0) := by
    intro x y z
    have hfactor :
        Finset.univ.sum (fun u₁ : Fin n → ZMod 2 =>
          Finset.univ.sum (fun u₂ : Fin n → ZMod 2 =>
            chi (f₁ x + f₂ y + f₃ z) * chi (dot u₁ (x + z)) * chi (dot u₂ (y + z)))) =
          chi (f₁ x + f₂ y + f₃ z) *
            (Finset.univ.sum (fun u₁ : Fin n → ZMod 2 => chi (dot u₁ (x + z)))) *
            (Finset.univ.sum (fun u₂ : Fin n → ZMod 2 => chi (dot u₂ (y + z)))) := by
      symm
      rw [Finset.mul_sum (a := chi (f₁ x + f₂ y + f₃ z)), Finset.sum_mul_sum]
    rw [hfactor, sum_chi_dot (x + z), sum_chi_dot (y + z)]
    have hxz_iff : (x + z = 0) ↔ (x = z) := vec_add_eq_zero_iff x z
    have hyz_iff : (y + z = 0) ↔ (y = z) := vec_add_eq_zero_iff y z
    by_cases hxz : x = z <;> by_cases hyz : y = z <;>
      simp [vec_add_self, hxz_iff, hyz_iff, hxz, hyz]
  simp_rw [hinner]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  have hy : ∀ x z : Fin n → ZMod 2,
      Finset.univ.sum (fun y : Fin n → ZMod 2 =>
        chi (f₁ x + f₂ y + f₃ z) *
          (if x = z then (2 : ℤ) ^ n else 0) *
          (if y = z then (2 : ℤ) ^ n else 0)) =
        chi (f₁ x + f₂ z + f₃ z) *
          (if x = z then (2 : ℤ) ^ n else 0) * (2 : ℤ) ^ n := by
    intro x z
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hyz
      simp [hyz]
    · intro hmem
      exact absurd (Finset.mem_univ z) hmem
  simp_rw [hy]
  have hz : ∀ x : Fin n → ZMod 2,
      Finset.univ.sum (fun z : Fin n → ZMod 2 =>
        chi (f₁ x + f₂ z + f₃ z) *
          (if x = z then (2 : ℤ) ^ n else 0) * (2 : ℤ) ^ n) =
        (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [hsum0 x, chi_zero]
    · intro z _ hzx
      have hxz : x ≠ z := Ne.symm hzx
      simp [hxz]
    · intro hmem
      exact absurd (Finset.mem_univ x) hmem
  simp_rw [hz]
  rw [Finset.sum_const, card_fin_zmod2]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h3n : 3 * n = n + n + n := by omega
  rw [h3n, pow_add, pow_add]
  ring

/-! ### Four-Element Fiber Decomposition on `Fin 2 → ZMod 2` -/

private def y00 : Fin 2 → ZMod 2 := fun _ => 0
private def y10 : Fin 2 → ZMod 2 := fun j => if j.val = 0 then 1 else 0
private def y01 : Fin 2 → ZMod 2 := fun j => if j.val = 0 then 0 else 1
private def y11 : Fin 2 → ZMod 2 := fun _ => 1

private lemma fin2_cases (y : Fin 2 → ZMod 2) :
    y = y00 ∨ y = y10 ∨ y = y01 ∨ y = y11 := by
  rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
  rcases zmod2_eq_zero_or_one (y 1) with h1 | h1
  · left; funext j; fin_cases j <;> simp [y00, h0, h1]
  · right; right; left; funext j; fin_cases j <;> simp [y01, h0, h1]
  · right; left; funext j; fin_cases j <;> simp [y10, h0, h1]
  · right; right; right; funext j; fin_cases j <;> simp [y11, h0, h1]

private lemma y_distinct :
    y00 ≠ y10 ∧ y00 ≠ y01 ∧ y00 ≠ y11 ∧ y10 ≠ y01 ∧ y10 ≠ y11 ∧ y01 ≠ y11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro h
    first
    | (have := congrFun h 0; revert this; decide)
    | (have := congrFun h 1; revert this; decide)

private lemma y10_ne_zero : y10 ≠ 0 := y_distinct.1.symm
private lemma y01_ne_zero : y01 ≠ 0 := y_distinct.2.1.symm
private lemma y11_ne_zero : y11 ≠ 0 := y_distinct.2.2.1.symm

private lemma sum_three_nonzero (y : Fin 2 → ZMod 2) :
    dot y10 y + dot y01 y + dot y11 y = 0 := by
  rcases fin2_cases y with rfl | rfl | rfl | rfl <;> decide

private lemma four_fiber_walsh {n : ℕ} (H : (Fin n → ZMod 2) → (Fin 2 → ZMod 2)) :
    (fiberCard H y00 : ℤ) + (fiberCard H y10 : ℤ) +
        (fiberCard H y01 : ℤ) + (fiberCard H y11 : ℤ) = (2 : ℤ) ^ n ∧
    walsh (fun x => dot y10 (H x)) 0 =
      (fiberCard H y00 : ℤ) - (fiberCard H y10 : ℤ) +
        (fiberCard H y01 : ℤ) - (fiberCard H y11 : ℤ) ∧
    walsh (fun x => dot y01 (H x)) 0 =
      (fiberCard H y00 : ℤ) + (fiberCard H y10 : ℤ) -
        (fiberCard H y01 : ℤ) - (fiberCard H y11 : ℤ) ∧
    walsh (fun x => dot y11 (H x)) 0 =
      (fiberCard H y00 : ℤ) - (fiberCard H y10 : ℤ) -
        (fiberCard H y01 : ℤ) + (fiberCard H y11 : ℤ) := by
  let S (y : Fin 2 → ZMod 2) := Finset.univ.filter (fun x : Fin n → ZMod 2 => H x = y)
  have hdisj : ∀ {a b : Fin 2 → ZMod 2}, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_filter]
    intro x _ hxa hxb
    exact hab (hxa.symm.trans hxb)
  rcases y_distinct with ⟨h00_10, h00_01, h00_11, h10_01, h10_11, h01_11⟩
  have hd1 : Disjoint (S y00) (S y10) := hdisj h00_10
  have hd2 : Disjoint (S y00 ∪ S y10) (S y01) :=
    Finset.disjoint_union_left.mpr ⟨hdisj h00_01, hdisj h10_01⟩
  have hd3 : Disjoint ((S y00 ∪ S y10) ∪ S y01) (S y11) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj h00_11, hdisj h10_11⟩, hdisj h01_11⟩
  have hunion : ((S y00 ∪ S y10) ∪ S y01) ∪ S y11 = Finset.univ := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases fin2_cases (H x) with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hcard_nat :
      fiberCard H y00 + fiberCard H y10 + fiberCard H y01 + fiberCard H y11 = 2 ^ n := by
    change (S y00).card + (S y10).card + (S y01).card + (S y11).card = 2 ^ n
    rw [← Finset.card_union_of_disjoint hd1,
        ← Finset.card_union_of_disjoint hd2,
        ← Finset.card_union_of_disjoint hd3,
        hunion, card_fin_zmod2]
  have hcard :
      (fiberCard H y00 : ℤ) + (fiberCard H y10 : ℤ) +
        (fiberCard H y01 : ℤ) + (fiberCard H y11 : ℤ) = (2 : ℤ) ^ n := by
    exact_mod_cast hcard_nat
  have hwalsh_gen : ∀ b : Fin 2 → ZMod 2,
      walsh (fun x => dot b (H x)) 0 =
        chi (dot b y00) * (fiberCard H y00 : ℤ) +
        chi (dot b y10) * (fiberCard H y10 : ℤ) +
        chi (dot b y01) * (fiberCard H y01 : ℤ) +
        chi (dot b y11) * (fiberCard H y11 : ℤ) := by
    intro b
    rw [walsh_eq_sum_chi]
    have h0 : Finset.univ.sum (fun x : Fin n → ZMod 2 => chi (dot b (H x) + dot 0 x)) =
        Finset.univ.sum (fun x : Fin n → ZMod 2 => chi (dot b (H x))) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [dot_zero_left, add_zero]
    rw [h0, ← hunion,
        Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have hpart : ∀ y : Fin 2 → ZMod 2,
        (S y).sum (fun x => chi (dot b (H x))) = chi (dot b y) * (fiberCard H y : ℤ) := by
      intro y
      trans (S y).sum (fun _ => chi (dot b y))
      · refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [(Finset.mem_filter.mp hx).2]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    rw [hpart y00, hpart y10, hpart y01, hpart y11]
  have hc10 : chi (dot y10 y00) = 1 ∧ chi (dot y10 y10) = -1 ∧
      chi (dot y10 y01) = 1 ∧ chi (dot y10 y11) = -1 := by decide
  have hc01 : chi (dot y01 y00) = 1 ∧ chi (dot y01 y10) = 1 ∧
      chi (dot y01 y01) = -1 ∧ chi (dot y01 y11) = -1 := by decide
  have hc11 : chi (dot y11 y00) = 1 ∧ chi (dot y11 y10) = -1 ∧
      chi (dot y11 y01) = -1 ∧ chi (dot y11 y11) = 1 := by decide
  refine ⟨hcard, ?_, ?_, ?_⟩
  · have h := hwalsh_gen y10
    rw [hc10.1, hc10.2.1, hc10.2.2.1, hc10.2.2.2] at h
    linarith
  · have h := hwalsh_gen y01
    rw [hc01.1, hc01.2.1, hc01.2.2.1, hc01.2.2.2] at h
    linarith
  · have h := hwalsh_gen y11
    rw [hc11.1, hc11.2.1, hc11.2.2.1, hc11.2.2.2] at h
    linarith

/-- Explicit `𝔽₂`-linear map `x ↦ (⟨u₁, x⟩, ⟨u₂, x⟩)` from `𝔽₂ⁿ` to `𝔽₂²`. -/
private def linShift {n : ℕ} (u₁ u₂ : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x j := if j.val = 0 then dot u₁ x else dot u₂ x
  map_add' x y := by
    funext j
    fin_cases j <;> simp [dot_add_right]
  map_smul' c x := by
    funext j
    fin_cases j <;> simp [dot_smul_right]

private lemma walsh_shifted {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin 2 → ZMod 2)) (u₁ u₂ : Fin n → ZMod 2) :
    walsh (fun x => dot y10 (F x + linShift u₁ u₂ x)) 0 =
      walsh (fun x => dot y10 (F x)) u₁ ∧
    walsh (fun x => dot y01 (F x + linShift u₁ u₂ x)) 0 =
      walsh (fun x => dot y01 (F x)) u₂ ∧
    walsh (fun x => dot y11 (F x + linShift u₁ u₂ x)) 0 =
      walsh (fun x => dot y11 (F x)) (u₁ + u₂) := by
  have hu2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have hd10 : ∀ v : Fin 2 → ZMod 2, dot y10 v = v 0 := by
    intro v
    unfold dot
    rw [hu2, Finset.sum_pair h01_ne]
    simp [y10]
  have hd01 : ∀ v : Fin 2 → ZMod 2, dot y01 v = v 1 := by
    intro v
    unfold dot
    rw [hu2, Finset.sum_pair h01_ne]
    simp [y01]
  have hd11 : ∀ v : Fin 2 → ZMod 2, dot y11 v = v 0 + v 1 := by
    intro v
    unfold dot
    rw [hu2, Finset.sum_pair h01_ne]
    simp [y11]
  refine ⟨?_, ?_, ?_⟩
  · rw [walsh_eq_sum_chi, walsh_eq_sum_chi]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [dot_zero_left, add_zero, dot_add_right, hd10 (linShift u₁ u₂ x)]
    rfl
  · rw [walsh_eq_sum_chi, walsh_eq_sum_chi]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [dot_zero_left, add_zero, dot_add_right, hd01 (linShift u₁ u₂ x)]
    rfl
  · rw [walsh_eq_sum_chi, walsh_eq_sum_chi]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [dot_zero_left, add_zero, dot_add_right, hd11 (linShift u₁ u₂ x), dot_add_left]
    rfl

private lemma nat_sq_ne_two_pow_odd : ∀ (k a : ℕ), a ^ 2 ≠ 2 ^ (2 * k + 1)
  | 0, 0 => by decide
  | 0, 1 => by decide
  | 0, a + 2 => by
    have hsq : (a + 2) ^ 2 = a * a + 4 * a + 4 := by ring
    omega
  | k + 1, a => by
    intro h
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha1
    · obtain ⟨q, rfl⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [heq, pow_add]
        ring
      have hq : 4 * q ^ 2 = 4 * 2 ^ (2 * k + 1) := by linear_combination h - hpow
      exact nat_sq_ne_two_pow_odd k q (by omega)
    · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
      have hsq_odd : (a ^ 2) % 2 = 1 := by
        rw [hq]
        have hexp : (2 * q + 1) ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by ring
        rw [hexp]
        omega
      have hmod2 : (2 ^ (2 * (k + 1) + 1)) % 2 = 0 := by
        have heq : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [heq, pow_succ]
        omega
      omega

private lemma vectorial_bent_m2_even (n : ℕ)
    (F : (Fin n → ZMod 2) → (Fin 2 → ZMod 2)) (hF : IsVectorialBent F) :
    ∃ k : ℕ, 1 ≤ k ∧ n = 2 * k := by
  rcases hF with ⟨hn, _, hcomp⟩
  let z : ℤ := walsh (fun x => dot y11 (F x)) 0
  have hsq_int : z ^ 2 = (2 : ℤ) ^ n := (hcomp y11 y11_ne_zero).2 0
  let w : ℕ := z.natAbs
  have habs : (w : ℤ) = z ∨ (w : ℤ) = -z := by omega
  have hw_int : (w : ℤ) ^ 2 = (2 : ℤ) ^ n := by
    rcases habs with hw | hw
    · rw [hw, hsq_int]
    · calc
        (w : ℤ) ^ 2 = (-z) ^ 2 := by rw [hw]
        _ = z ^ 2 := by ring
        _ = (2 : ℤ) ^ n := hsq_int
  have hw_nat : w ^ 2 = 2 ^ n := by exact_mod_cast hw_int
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with heven | hodd
  · exact ⟨n / 2, by omega, by omega⟩
  · exfalso
    have hn_odd : n = 2 * (n / 2) + 1 := by omega
    rw [hn_odd] at hw_nat
    exact nat_sq_ne_two_pow_odd (n / 2) w hw_nat

private lemma bent_walsh_pm {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) (u : Fin (2 * k) → ZMod 2) :
    walsh f u = (2 : ℤ) ^ k ∨ walsh f u = -((2 : ℤ) ^ k) := by
  have hsq : (walsh f u) ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
    rw [hf.2 u, ← pow_mul, Nat.mul_comm]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma exists_both_triple_signs {k : ℕ} (hk : 1 ≤ k)
    (F : (Fin (2 * k) → ZMod 2) → (Fin 2 → ZMod 2)) (hF : IsVectorialBent F) :
    (∃ u₁ u₂ : Fin (2 * k) → ZMod 2,
      walsh (fun x => dot y10 (F x)) u₁ *
      walsh (fun x => dot y01 (F x)) u₂ *
      walsh (fun x => dot y11 (F x)) (u₁ + u₂) = (2 : ℤ) ^ (3 * k)) ∧
    (∃ u₁ u₂ : Fin (2 * k) → ZMod 2,
      walsh (fun x => dot y10 (F x)) u₁ *
      walsh (fun x => dot y01 (F x)) u₂ *
      walsh (fun x => dot y11 (F x)) (u₁ + u₂) = -((2 : ℤ) ^ (3 * k))) := by
  let f₁ := fun x => dot y10 (F x)
  let f₂ := fun x => dot y01 (F x)
  let f₃ := fun x => dot y11 (F x)
  have hf₁ : IsBent f₁ := hF.2.2 y10 y10_ne_zero
  have hf₂ : IsBent f₂ := hF.2.2 y01 y01_ne_zero
  have hf₃ : IsBent f₃ := hF.2.2 y11 y11_ne_zero
  have hsum0 : ∀ z : Fin (2 * k) → ZMod 2, f₁ z + f₂ z + f₃ z = 0 :=
    fun z => sum_three_nonzero (F z)
  have htot := sum_triple_walsh f₁ f₂ f₃ hsum0
  have h3_2k : 3 * (2 * k) = 6 * k := by omega
  rw [h3_2k] at htot
  have hterm_pm : ∀ u₁ u₂ : Fin (2 * k) → ZMod 2,
      walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂) = (2 : ℤ) ^ (3 * k) ∨
      walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂) = -((2 : ℤ) ^ (3 * k)) := by
    intro u₁ u₂
    have hcube : ((2 : ℤ) ^ k) * ((2 : ℤ) ^ k) * ((2 : ℤ) ^ k) = (2 : ℤ) ^ (3 * k) := by
      have h3k : 3 * k = k + k + k := by omega
      rw [h3k, pow_add, pow_add]
    rcases bent_walsh_pm hf₁ u₁ with h1 | h1 <;>
    rcases bent_walsh_pm hf₂ u₂ with h2 | h2 <;>
    rcases bent_walsh_pm hf₃ (u₁ + u₂) with h3 | h3 <;>
    rw [h1, h2, h3]
    · left; exact hcube
    · right; linear_combination -hcube
    · right; linear_combination -hcube
    · left; linear_combination hcube
    · right; linear_combination -hcube
    · left; linear_combination hcube
    · left; linear_combination hcube
    · right; linear_combination -hcube
  constructor
  · by_contra hno_pos
    push Not at hno_pos
    have hall_neg : ∀ u₁ u₂ : Fin (2 * k) → ZMod 2,
        walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂) = -((2 : ℤ) ^ (3 * k)) := by
      intro u₁ u₂
      rcases hterm_pm u₁ u₂ with hp | hn
      · exact absurd hp (hno_pos u₁ u₂)
      · exact hn
    have hsum_neg :
        Finset.univ.sum (fun u₁ : Fin (2 * k) → ZMod 2 =>
          Finset.univ.sum (fun u₂ : Fin (2 * k) → ZMod 2 =>
            walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂))) =
          -((2 : ℤ) ^ (7 * k)) := by
      simp_rw [hall_neg]
      simp only [Finset.sum_const, card_fin_zmod2, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h7k : 7 * k = 2 * k + (2 * k + 3 * k) := by omega
      rw [h7k, pow_add, pow_add]
      ring
    have hpos6 : (0 : ℤ) < (2 : ℤ) ^ (6 * k) := by positivity
    have hpos7 : (0 : ℤ) < (2 : ℤ) ^ (7 * k) := by positivity
    linarith
  · by_contra hno_neg
    push Not at hno_neg
    have hall_pos : ∀ u₁ u₂ : Fin (2 * k) → ZMod 2,
        walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂) = (2 : ℤ) ^ (3 * k) := by
      intro u₁ u₂
      rcases hterm_pm u₁ u₂ with hp | hn
      · exact hp
      · exact absurd hn (hno_neg u₁ u₂)
    have hsum_pos :
        Finset.univ.sum (fun u₁ : Fin (2 * k) → ZMod 2 =>
          Finset.univ.sum (fun u₂ : Fin (2 * k) → ZMod 2 =>
            walsh f₁ u₁ * walsh f₂ u₂ * walsh f₃ (u₁ + u₂))) =
          (2 : ℤ) ^ (7 * k) := by
      simp_rw [hall_pos]
      simp only [Finset.sum_const, card_fin_zmod2, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h7k : 7 * k = 2 * k + (2 * k + 3 * k) := by omega
      rw [h7k, pow_add, pow_add]
    have hlt : (2 : ℤ) ^ (6 * k) < (2 : ℤ) ^ (7 * k) := by
      have h67 : 6 * k < 7 * k := by omega
      have h67' : 7 * k = 6 * k + k := by omega
      have hpos6 : (0 : ℤ) < (2 : ℤ) ^ (6 * k) := by positivity
      have hk1 : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
        have hkeq : k = (k - 1) + 1 := by omega
        rw [hkeq, pow_succ]
        have hposk1 : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
        linarith
      rw [h67', pow_add]
      nlinarith
    linarith

private lemma nyberg_k_ge_two_m2 {k : ℕ} (hk : 1 ≤ k)
    (F : (Fin (2 * k) → ZMod 2) → (Fin 2 → ZMod 2)) (hF : IsVectorialBent F) :
    2 ≤ k := by
  by_contra hlt
  have hk1 : k = 1 := by omega
  subst hk1
  rcases (exists_both_triple_signs (le_rfl) F hF).2 with ⟨u₁, u₂, hprod⟩
  let H := fun x => F x + linShift u₁ u₂ x
  rcases walsh_shifted F u₁ u₂ with ⟨hw1, hw2, hw3⟩
  rcases four_fiber_walsh H with ⟨hsum, hf1, hf2, hf3⟩
  have h1pm := bent_walsh_pm (hF.2.2 y10 y10_ne_zero) u₁
  have h2pm := bent_walsh_pm (hF.2.2 y01 y01_ne_zero) u₂
  have h3pm := bent_walsh_pm (hF.2.2 y11 y11_ne_zero) (u₁ + u₂)
  rw [← hw1] at h1pm hprod
  rw [← hw2] at h2pm hprod
  rw [← hw3] at h3pm hprod
  have hc00 : (0 : ℤ) ≤ (fiberCard H y00 : ℤ) := Nat.cast_nonneg _
  have hc10 : (0 : ℤ) ≤ (fiberCard H y10 : ℤ) := Nat.cast_nonneg _
  have hc01 : (0 : ℤ) ≤ (fiberCard H y01 : ℤ) := Nat.cast_nonneg _
  have hc11 : (0 : ℤ) ≤ (fiberCard H y11 : ℤ) := Nat.cast_nonneg _
  rcases h1pm with h1 | h1 <;>
  rcases h2pm with h2 | h2 <;>
  rcases h3pm with h3 | h3
  · rw [h1, h2, h3] at hprod; norm_num at hprod
  · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3; norm_num at hsum hf1 hf2 hf3; linarith
  · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3; norm_num at hsum hf1 hf2 hf3; linarith
  · rw [h1, h2, h3] at hprod; norm_num at hprod
  · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3; norm_num at hsum hf1 hf2 hf3; linarith
  · rw [h1, h2, h3] at hprod; norm_num at hprod
  · rw [h1, h2, h3] at hprod; norm_num at hprod
  · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3; norm_num at hsum hf1 hf2 hf3; linarith

private lemma check_other_fibers {n : ℕ} (H : (Fin n → ZMod 2) → (Fin 2 → ZMod 2))
    (α : Fin 2 → ZMod 2) (B : ℤ)
    (h00 : α ≠ y00 → (fiberCard H y00 : ℤ) = B)
    (h10 : α ≠ y10 → (fiberCard H y10 : ℤ) = B)
    (h01 : α ≠ y01 → (fiberCard H y01 : ℤ) = B)
    (h11 : α ≠ y11 → (fiberCard H y11 : ℤ) = B) :
    ∀ β : Fin 2 → ZMod 2, β ≠ α → (fiberCard H β : ℤ) = B := by
  intro β hβ
  rcases fin2_cases β with rfl | rfl | rfl | rfl
  · exact h00 hβ.symm
  · exact h10 hβ.symm
  · exact h01 hβ.symm
  · exact h11 hβ.symm

/-- Universal positive theorem at `m = 2`: for every `n ≥ 1` and every vectorial Boolean bent
function `F : 𝔽₂ⁿ → 𝔽₂²`, linear perturbations `F + L₊` and `F + L₋` realize both `(+)` and `(-)`
extremal value distributions. -/
theorem extremal_linear_shift_m2
    (n : ℕ) (F : (Fin n → ZMod 2) → (Fin 2 → ZMod 2))
    (_hn : 1 ≤ n) (hF : IsVectorialBent F) :
    (∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2),
      IsAlmostBalancedPlus (fun x => F x + L x)) ∧
    (∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2),
      IsAlmostBalancedMinus (fun x => F x + L x)) := by
  obtain ⟨k, hk1, rfl⟩ := vectorial_bent_m2_even n F hF
  have hk2 : 2 ≤ k := nyberg_k_ge_two_m2 hk1 F hF
  have hpow2k : (2 : ℤ) ^ (2 * k) = 4 * (2 : ℤ) ^ (2 * k - 2) := by
    have heq : 2 * k = (2 * k - 2) + 2 := by omega
    conv_lhs => rw [heq, pow_add]
    ring
  have hpowk : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
    have heq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [heq, pow_add]
    ring
  have hcube : ((2 : ℤ) ^ k) * ((2 : ℤ) ^ k) * ((2 : ℤ) ^ k) = (2 : ℤ) ^ (3 * k) := by
    have h3k : 3 * k = k + k + k := by omega
    rw [h3k, pow_add, pow_add]
  have hpos3k : (0 : ℤ) < (2 : ℤ) ^ (3 * k) := by positivity
  rcases exists_both_triple_signs hk1 F hF with ⟨⟨u₁, u₂, hprod_p⟩, ⟨v₁, v₂, hprod_m⟩⟩
  rcases y_distinct with ⟨h00_10, h00_01, h00_11, h10_01, h10_11, h01_11⟩
  constructor
  · refine ⟨linShift u₁ u₂, k, rfl, hk2, ?_⟩
    let H := fun x => F x + linShift u₁ u₂ x
    rcases walsh_shifted F u₁ u₂ with ⟨hw1, hw2, hw3⟩
    rcases four_fiber_walsh H with ⟨hsum, hf1, hf2, hf3⟩
    have h1pm := bent_walsh_pm (hF.2.2 y10 y10_ne_zero) u₁
    have h2pm := bent_walsh_pm (hF.2.2 y01 y01_ne_zero) u₂
    have h3pm := bent_walsh_pm (hF.2.2 y11 y11_ne_zero) (u₁ + u₂)
    rw [← hw1] at h1pm hprod_p
    rw [← hw2] at h2pm hprod_p
    rw [← hw3] at h3pm hprod_p
    rcases h1pm with h1 | h1 <;>
    rcases h2pm with h2 | h2 <;>
    rcases h3pm with h3 | h3
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y00, by linarith, check_other_fibers H y00 _
        (fun h => absurd rfl h) (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)⟩
    · rw [h1, h2, h3] at hprod_p
      exfalso; linarith [show -(2 : ℤ) ^ (3 * k) = (2 : ℤ) ^ (3 * k) by linear_combination hprod_p + hcube]
    · rw [h1, h2, h3] at hprod_p
      exfalso; linarith [show -(2 : ℤ) ^ (3 * k) = (2 : ℤ) ^ (3 * k) by linear_combination hprod_p + hcube]
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y01, by linarith, check_other_fibers H y01 _
        (fun _ => by linarith) (fun _ => by linarith) (fun h => absurd rfl h) (fun _ => by linarith)⟩
    · rw [h1, h2, h3] at hprod_p
      exfalso; linarith [show -(2 : ℤ) ^ (3 * k) = (2 : ℤ) ^ (3 * k) by linear_combination hprod_p + hcube]
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y10, by linarith, check_other_fibers H y10 _
        (fun _ => by linarith) (fun h => absurd rfl h) (fun _ => by linarith) (fun _ => by linarith)⟩
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y11, by linarith, check_other_fibers H y11 _
        (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith) (fun h => absurd rfl h)⟩
    · rw [h1, h2, h3] at hprod_p
      exfalso; linarith [show -(2 : ℤ) ^ (3 * k) = (2 : ℤ) ^ (3 * k) by linear_combination hprod_p + hcube]
  · refine ⟨linShift v₁ v₂, k, rfl, hk2, ?_⟩
    let H := fun x => F x + linShift v₁ v₂ x
    rcases walsh_shifted F v₁ v₂ with ⟨hw1, hw2, hw3⟩
    rcases four_fiber_walsh H with ⟨hsum, hf1, hf2, hf3⟩
    have h1pm := bent_walsh_pm (hF.2.2 y10 y10_ne_zero) v₁
    have h2pm := bent_walsh_pm (hF.2.2 y01 y01_ne_zero) v₂
    have h3pm := bent_walsh_pm (hF.2.2 y11 y11_ne_zero) (v₁ + v₂)
    rw [← hw1] at h1pm hprod_m
    rw [← hw2] at h2pm hprod_m
    rw [← hw3] at h3pm hprod_m
    rcases h1pm with h1 | h1 <;>
    rcases h2pm with h2 | h2 <;>
    rcases h3pm with h3 | h3
    · rw [h1, h2, h3] at hprod_m
      exfalso; linarith [show (2 : ℤ) ^ (3 * k) = -((2 : ℤ) ^ (3 * k)) by linear_combination hprod_m - hcube]
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y11, by linarith, check_other_fibers H y11 _
        (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith) (fun h => absurd rfl h)⟩
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y10, by linarith, check_other_fibers H y10 _
        (fun _ => by linarith) (fun h => absurd rfl h) (fun _ => by linarith) (fun _ => by linarith)⟩
    · rw [h1, h2, h3] at hprod_m
      exfalso; linarith [show (2 : ℤ) ^ (3 * k) = -((2 : ℤ) ^ (3 * k)) by linear_combination hprod_m - hcube]
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y01, by linarith, check_other_fibers H y01 _
        (fun _ => by linarith) (fun _ => by linarith) (fun h => absurd rfl h) (fun _ => by linarith)⟩
    · rw [h1, h2, h3] at hprod_m
      exfalso; linarith [show (2 : ℤ) ^ (3 * k) = -((2 : ℤ) ^ (3 * k)) by linear_combination hprod_m - hcube]
    · rw [h1, h2, h3] at hprod_m
      exfalso; linarith [show (2 : ℤ) ^ (3 * k) = -((2 : ℤ) ^ (3 * k)) by linear_combination hprod_m - hcube]
    · rw [h1] at hf1; rw [h2] at hf2; rw [h3] at hf3
      refine ⟨y00, by linarith, check_other_fibers H y00 _
        (fun h => absurd rfl h) (fun _ => by linarith) (fun _ => by linarith) (fun _ => by linarith)⟩

end KolschPolujan2302.Lane3

end
