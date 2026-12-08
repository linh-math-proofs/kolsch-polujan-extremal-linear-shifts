module

public import Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace KolschPolujan2302

abbrev V7 := Fin 7 → ZMod 2
abbrev V14 := Fin 14 → ZMod 2
abbrev Mat7 := Fin 7 → V7

/-! ### 1. Characteristic-2 Vector Helpers on `V7` and `V14` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

private lemma zmod2_sign_pair (z : ZMod 2) :
    (if z = 0 then (1 : ℤ) else -1) + (if z + 1 = 0 then (1 : ℤ) else -1) = 0 := by
  revert z; decide

private lemma v7_add_self (x : V7) : x + x = 0 := by
  funext i; exact zmod2_add_self (x i)

private lemma v7_add_cancel_right (x y : V7) : x + y + y = x := by
  rw [add_assoc, v7_add_self, add_zero]

private lemma v7_add_eq_zero_iff (x y : V7) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun u => u + y) h
    simpa [v7_add_cancel_right] using h2
  · rintro rfl
    exact v7_add_self x

private lemma v7_card : Fintype.card V7 = 128 := by
  simp [V7, ZMod.card]

private lemma v7_univ_card : (Finset.univ : Finset V7).card = 128 :=
  v7_card

private lemma sum_fin7 {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    Finset.univ.sum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma sum_fin14 {M : Type*} [AddCommMonoid M] (f : Fin 14 → M) :
    Finset.univ.sum f =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  simp [Fin.sum_univ_succ, add_assoc]

def e7 (k : Fin 7) : V7 := fun j => if j = k then 1 else 0

private lemma exists_coord_one {w : V7} (hw : w ≠ 0) : ∃ i : Fin 7, w i = 1 := by
  by_contra h
  push Not at h
  apply hw
  funext i
  by_contra h0
  exact h i (zmod2_eq_one_of_ne_zero h0)

private lemma dot_e7 (w : V7) (i : Fin 7) : dot w (e7 i) = w i := by
  fin_cases i <;> simp [dot, sum_fin7, e7]

private lemma dot_add_right7 (w x₁ x₂ : V7) : dot w (x₁ + x₂) = dot w x₁ + dot w x₂ := by
  simp [dot, sum_fin7]
  ring

private lemma dot_add_left7 (w₁ w₂ x : V7) : dot (w₁ + w₂) x = dot w₁ x + dot w₂ x := by
  simp [dot, sum_fin7]
  ring

private lemma dot_zero_left7 (x : V7) : dot (0 : V7) x = 0 := by
  simp [dot, sum_fin7]

def fst7 (z : V14) : V7 := fun i => z ⟨i.val, by omega⟩
def snd7 (z : V14) : V7 := fun i => z ⟨i.val + 7, by omega⟩

def pair7 (x y : V7) : V14 :=
  fun j => if h : j.val < 7 then x ⟨j.val, h⟩ else y ⟨j.val - 7, by omega⟩

def split14Equiv : V14 ≃ V7 × V7 where
  toFun z := (fst7 z, snd7 z)
  invFun p := pair7 p.1 p.2
  left_inv z := by
    funext j
    dsimp only [pair7, fst7, snd7]
    split_ifs with h
    · congr 1
    · congr 1
      ext
      dsimp
      omega
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i
    · dsimp only [fst7, pair7]
      have h : i.val < 7 := i.isLt
      simp [h]
    · dsimp only [snd7, pair7]
      have h : ¬ (i.val + 7 < 7) := by omega
      simp [h]

private lemma dot_pair7 (a : V14) (x y : V7) :
    dot a (pair7 x y) = dot (fst7 a) x + dot (snd7 a) y := by
  simp [dot, sum_fin14, sum_fin7, pair7, fst7, snd7]
  ring

/-! ### 2. Concrete Field Multiplication `mul7` on `𝔽₂[T]/(T⁷ + T + 1)` -/

def mul7 (x y : V7) : V7 :=
  fun i =>
    if i.val = 0 then
      x 0 * y 0 + x 1 * y 6 + x 2 * y 5 + x 3 * y 4 + x 4 * y 3 + x 5 * y 2 + x 6 * y 1
    else if i.val = 1 then
      x 0 * y 1 + x 1 * y 0 + x 1 * y 6 + x 2 * y 5 + x 2 * y 6 + x 3 * y 4 + x 3 * y 5 +
        x 4 * y 3 + x 4 * y 4 + x 5 * y 2 + x 5 * y 3 + x 6 * y 1 + x 6 * y 2
    else if i.val = 2 then
      x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 2 * y 6 + x 3 * y 5 + x 3 * y 6 + x 4 * y 4 +
        x 4 * y 5 + x 5 * y 3 + x 5 * y 4 + x 6 * y 2 + x 6 * y 3
    else if i.val = 3 then
      x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + x 3 * y 6 + x 4 * y 5 + x 4 * y 6 +
        x 5 * y 4 + x 5 * y 5 + x 6 * y 3 + x 6 * y 4
    else if i.val = 4 then
      x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0 + x 4 * y 6 + x 5 * y 5 +
        x 5 * y 6 + x 6 * y 4 + x 6 * y 5
    else if i.val = 5 then
      x 0 * y 5 + x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1 + x 5 * y 0 + x 5 * y 6 +
        x 6 * y 5 + x 6 * y 6
    else
      x 0 * y 6 + x 1 * y 5 + x 2 * y 4 + x 3 * y 3 + x 4 * y 2 + x 5 * y 1 + x 6 * y 0 +
        x 6 * y 6

def one7 : V7 := fun i => if i.val = 0 then 1 else 0
def sq7 (x : V7) : V7 := mul7 x x

def inv7 (x : V7) : V7 :=
  let x2 := sq7 x
  let x4 := sq7 x2
  let x8 := sq7 x4
  let x16 := sq7 x8
  let x32 := sq7 x16
  let x64 := sq7 x32
  mul7 x2 (mul7 x4 (mul7 x8 (mul7 x16 (mul7 x32 x64))))

lemma mul7_add_left (x₁ x₂ y : V7) : mul7 (x₁ + x₂) y = mul7 x₁ y + mul7 x₂ y := by
  funext i; fin_cases i <;> simp [mul7] <;> ring

lemma mul7_add_right (x y₁ y₂ : V7) : mul7 x (y₁ + y₂) = mul7 x y₁ + mul7 x y₂ := by
  funext i; fin_cases i <;> simp [mul7] <;> ring

lemma mul7_zero_left (y : V7) : mul7 0 y = 0 := by
  funext i; fin_cases i <;> simp [mul7]

lemma mul7_comm (x y : V7) : mul7 x y = mul7 y x := by
  funext i; fin_cases i <;> simp [mul7] <;> ring

lemma mul7_assoc (x y z : V7) : mul7 (mul7 x y) z = mul7 x (mul7 y z) := by
  funext i; fin_cases i <;> simp [mul7] <;> ring

lemma mul7_one (x : V7) : mul7 x one7 = x := by
  funext i; fin_cases i <;> simp [mul7, one7]

lemma one_mul7 (x : V7) : mul7 one7 x = x := by
  rw [mul7_comm, mul7_one]

private def mkV7 (a0 a1 a2 a3 a4 a5 a6 : ZMod 2) : V7 :=
  fun i =>
    if i.val = 0 then a0
    else if i.val = 1 then a1
    else if i.val = 2 then a2
    else if i.val = 3 then a3
    else if i.val = 4 then a4
    else if i.val = 5 then a5
    else a6

private lemma eq_mkV7 (x : V7) : x = mkV7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  funext i; fin_cases i <;> rfl

private lemma mul7_inv7_mk :
    ∀ a0 a1 a2 a3 a4 a5 a6 : ZMod 2,
      mkV7 a0 a1 a2 a3 a4 a5 a6 = 0 ∨
      mul7 (mkV7 a0 a1 a2 a3 a4 a5 a6) (inv7 (mkV7 a0 a1 a2 a3 a4 a5 a6)) = one7 := by
  decide

lemma mul7_inv7 {x : V7} (hx : x ≠ 0) : mul7 x (inv7 x) = one7 := by
  have h := mul7_inv7_mk (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  rw [← eq_mkV7 x] at h
  rcases h with h0 | h1
  · exact absurd h0 hx
  · exact h1

def mul7LeftEquiv (x : V7) (hx : x ≠ 0) : V7 ≃ V7 where
  toFun y := mul7 x y
  invFun z := mul7 (inv7 x) z
  left_inv y := by
    dsimp only
    rw [← mul7_assoc, mul7_comm (inv7 x) x, mul7_inv7 hx, one_mul7]
  right_inv z := by
    dsimp only
    rw [← mul7_assoc, mul7_inv7 hx, one_mul7]

/-! ### 3. Maiorana–McFarland Family `mmFG G` is Vectorial Bent (`L2_C1`) -/

def mmFG (G : V7 → V7) (z : V14) : V7 :=
  mul7 (fst7 z) (snd7 z) + G (snd7 z)

def adj7 (b y : V7) : V7 :=
  fun i => dot b (mul7 (e7 i) y)

private lemma dot_mul7_eq (b x y : V7) : dot b (mul7 x y) = dot (adj7 b y) x := by
  simp [dot, sum_fin7, adj7, mul7, e7]
  ring

private lemma adj7_injective {b : V7} (hb : b ≠ 0) : Function.Injective (adj7 b) := by
  intro y₁ y₂ h
  by_contra hne
  have hd : y₁ + y₂ ≠ 0 := mt (v7_add_eq_zero_iff y₁ y₂).mp hne
  obtain ⟨i₀, hi₀⟩ := exists_coord_one hb
  let x : V7 := mul7 (e7 i₀) (inv7 (y₁ + y₂))
  have hxmul : mul7 x (y₁ + y₂) = e7 i₀ := by
    dsimp only [x]
    rw [mul7_assoc, mul7_comm (inv7 (y₁ + y₂)) (y₁ + y₂), mul7_inv7 hd, mul7_one]
  have h1 : dot b (mul7 x (y₁ + y₂)) = 1 := by
    rw [hxmul, dot_e7, hi₀]
  have h0 : dot b (mul7 x (y₁ + y₂)) = 0 := by
    rw [mul7_add_right, dot_add_right7, dot_mul7_eq b x y₁, dot_mul7_eq b x y₂, h, zmod2_add_self]
  rw [h0] at h1
  exact absurd h1 (by decide)

private lemma adj7_bijective {b : V7} (hb : b ≠ 0) : Function.Bijective (adj7 b) :=
  Finite.injective_iff_bijective.mp (adj7_injective hb)

private lemma inner_walsh_zero {w : V7} (hw : w ≠ 0) (c : ZMod 2) :
    (Finset.univ.sum (fun x : V7 => if dot w x + c = 0 then (1 : ℤ) else -1)) = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_one hw
  let g : V7 → ℤ := fun x => if dot w x + c = 0 then 1 else -1
  have hpair : ∀ x : V7, g x + g (x + e7 i₀) = 0 := by
    intro x
    dsimp only [g]
    have hdot : dot w (x + e7 i₀) + c = (dot w x + c) + 1 := by
      rw [dot_add_right7, dot_e7, hi₀]
      ring
    rw [hdot]
    exact zmod2_sign_pair (dot w x + c)
  have hshift : Finset.univ.sum (fun x : V7 => g (x + e7 i₀)) = Finset.univ.sum g :=
    Equiv.sum_comp (Equiv.addRight (e7 i₀)) g
  have hsum2 : Finset.univ.sum g + Finset.univ.sum g = 0 := by
    calc
      Finset.univ.sum g + Finset.univ.sum g
          = Finset.univ.sum g + Finset.univ.sum (fun x : V7 => g (x + e7 i₀)) := by rw [hshift]
      _ = Finset.univ.sum (fun x : V7 => g x + g (x + e7 i₀)) := (Finset.sum_add_distrib).symm
      _ = Finset.univ.sum (fun _ : V7 => (0 : ℤ)) := Finset.sum_congr rfl (fun x _ => hpair x)
      _ = 0 := by simp
  change Finset.univ.sum g = 0
  linarith

theorem mmFG_isVectorialBent (G : V7 → V7) : IsVectorialBent (mmFG G) := by
  refine ⟨by decide, by decide, fun b hb => ⟨by decide, fun a => ?_⟩⟩
  obtain ⟨yStar, hyStar⟩ := (adj7_bijective hb).surjective (fst7 a)
  have hwalsh_pair :
      walsh (fun z => dot b (mmFG G z)) a =
        Finset.univ.sum (fun y : V7 =>
          Finset.univ.sum (fun x : V7 =>
            if dot (adj7 b y + fst7 a) x + (dot b (G y) + dot (snd7 a) y) = 0 then (1 : ℤ) else -1)) := by
    unfold walsh
    rw [← split14Equiv.symm.sum_comp]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    have hexp :
        dot b (mmFG G (split14Equiv.symm (x, y))) - dot a (split14Equiv.symm (x, y)) =
          dot (adj7 b y + fst7 a) x + (dot b (G y) + dot (snd7 a) y) := by
      have hp : split14Equiv.symm (x, y) = pair7 x y := rfl
      have hfst : fst7 (pair7 x y) = x := congrArg Prod.fst (split14Equiv.right_inv (x, y))
      have hsnd : snd7 (pair7 x y) = y := congrArg Prod.snd (split14Equiv.right_inv (x, y))
      rw [hp, zmod2_sub_eq_add, dot_pair7]
      unfold mmFG
      rw [hfst, hsnd, dot_add_right7, dot_mul7_eq, dot_add_left7]
      ring
    rw [hexp]
  rw [hwalsh_pair]
  have hsingle :
      Finset.univ.sum (fun y : V7 =>
        Finset.univ.sum (fun x : V7 =>
          if dot (adj7 b y + fst7 a) x + (dot b (G y) + dot (snd7 a) y) = 0 then (1 : ℤ) else -1)) =
        Finset.univ.sum (fun x : V7 =>
          if dot (adj7 b yStar + fst7 a) x + (dot b (G yStar) + dot (snd7 a) yStar) = 0 then (1 : ℤ) else -1) := by
    refine Fintype.sum_eq_single yStar (fun y hy => ?_)
    have hadj_ne : adj7 b y ≠ fst7 a := by
      intro heq
      exact hy (adj7_injective hb (heq.trans hyStar.symm))
    have hw_ne : adj7 b y + fst7 a ≠ 0 := mt (v7_add_eq_zero_iff _ _).mp hadj_ne
    exact inner_walsh_zero hw_ne (dot b (G y) + dot (snd7 a) y)
  rw [hsingle, hyStar, v7_add_self]
  let cStar : ZMod 2 := dot b (G yStar) + dot (snd7 a) yStar
  have hconst :
      Finset.univ.sum (fun x : V7 =>
        if dot (0 : V7) x + cStar = 0 then (1 : ℤ) else -1) =
        (128 : ℤ) * (if cStar = 0 then 1 else -1) := by
    have hcongr :
        Finset.univ.sum (fun x : V7 => if dot (0 : V7) x + cStar = 0 then (1 : ℤ) else -1) =
          Finset.univ.sum (fun _ : V7 => if cStar = 0 then (1 : ℤ) else -1) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [dot_zero_left7, zero_add]
    rw [hcongr, Finset.sum_const, v7_univ_card]
    ring
  change (Finset.univ.sum (fun x : V7 => if dot (0 : V7) x + cStar = 0 then (1 : ℤ) else -1)) ^ 2 = (2 : ℤ) ^ 14
  rw [hconst]
  by_cases hc : cStar = 0 <;> simp [hc] <;> norm_num

/-! ### 4. Linear Decomposition, Slice Fibers, and Kernel-Sum Identity (`L2_C2`) -/

def linEval (M : Mat7) (x : V7) : V7 :=
  Finset.univ.sum (fun i : Fin 7 => x i • M i)

private lemma linEval_add (M : Mat7) (x₁ x₂ : V7) :
    linEval M (x₁ + x₂) = linEval M x₁ + linEval M x₂ := by
  unfold linEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact add_smul (x₁ i) (x₂ i) (M i)

private lemma linEval_zero (M : Mat7) : linEval M 0 = 0 := by
  unfold linEval
  simp

def matA (L : V14 →ₗ[ZMod 2] V7) : Mat7 := fun i => L (pair7 (e7 i) 0)
def matB (L : V14 →ₗ[ZMod 2] V7) : Mat7 := fun i => L (pair7 0 (e7 i))

private lemma decomp_v14_basis (z : V14) :
    z = Finset.univ.sum (fun i : Fin 7 => fst7 z i • pair7 (e7 i) 0) +
        Finset.univ.sum (fun i : Fin 7 => snd7 z i • pair7 0 (e7 i)) := by
  funext j
  fin_cases j <;> simp [sum_fin7, pair7, fst7, snd7, e7]

private lemma linear_decomp14 (L : V14 →ₗ[ZMod 2] V7) (z : V14) :
    L z = linEval (matA L) (fst7 z) + linEval (matB L) (snd7 z) := by
  conv_lhs => rw [decomp_v14_basis z]
  rw [map_add, map_sum, map_sum]
  simp only [map_smul]
  rfl

def sliceMap (A : Mat7) (y x : V7) : V7 := mul7 x y + linEval A x

private lemma sliceMap_add (A : Mat7) (y x₁ x₂ : V7) :
    sliceMap A y (x₁ + x₂) = sliceMap A y x₁ + sliceMap A y x₂ := by
  unfold sliceMap
  rw [mul7_add_left, linEval_add]
  funext i
  simp only [Pi.add_apply]
  ring

private lemma sliceMap_zero (A : Mat7) (y : V7) : sliceMap A y 0 = 0 := by
  unfold sliceMap
  rw [mul7_zero_left, linEval_zero, add_zero]

def kerSet (A : Mat7) (y : V7) : Finset V7 :=
  Finset.univ.filter (fun x : V7 => sliceMap A y x = 0)

def imSet (A : Mat7) (y : V7) : Finset V7 :=
  Finset.univ.image (sliceMap A y)

def fibSet (A : Mat7) (y w : V7) : Finset V7 :=
  Finset.univ.filter (fun x : V7 => sliceMap A y x = w)

private lemma zero_mem_kerSet (A : Mat7) (y : V7) : (0 : V7) ∈ kerSet A y := by
  simp [kerSet, sliceMap_zero]

private lemma one_le_kerSet_card (A : Mat7) (y : V7) : 1 ≤ (kerSet A y).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_kerSet A y⟩

private lemma fibSet_eq_empty_of_notMem {A : Mat7} {y w : V7} (hw : w ∉ imSet A y) :
    fibSet A y w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxw : sliceMap A y x = w := (Finset.mem_filter.mp hx).2
  exact hw (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hxw⟩)

private lemma fibSet_card_of_mem {A : Mat7} {y w : V7} (hw : w ∈ imSet A y) :
    (fibSet A y w).card = (kerSet A y).card := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hw
  have himg : (kerSet A y).image (fun u => u + x₀) = fibSet A y w := by
    ext x
    simp only [Finset.mem_image, kerSet, fibSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [sliceMap_add, hu, zero_add, hx₀]
    · intro hxw
      refine ⟨x + x₀, ?_, v7_add_cancel_right x x₀⟩
      rw [sliceMap_add, hxw, hx₀, v7_add_self]
  rw [← himg, Finset.card_image_of_injective _ (add_left_injective x₀)]

private lemma imSet_card_mul_kerSet_card (A : Mat7) (y : V7) :
    (imSet A y).card * (kerSet A y).card = 128 := by
  have hunion : (imSet A y).biUnion (fibSet A y) = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨sliceMap A y x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (imSet A y : Set V7) (fibSet A y) := by
    intro w₁ _ w₂ _ hne
    change Disjoint (fibSet A y w₁) (fibSet A y w₂)
    unfold fibSet
    rw [Finset.disjoint_filter]
    intro x _ hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, v7_univ_card] at hcard
  have hsum : (imSet A y).sum (fun w => (fibSet A y w).card) = (imSet A y).card * (kerSet A y).card := by
    calc
      (imSet A y).sum (fun w => (fibSet A y w).card)
          = (imSet A y).sum (fun _ => (kerSet A y).card) :=
            Finset.sum_congr rfl (fun w hw => fibSet_card_of_mem hw)
      _ = (imSet A y).card * (kerSet A y).card := by simp
  omega

private lemma imSet_eq_univ_of_kerSet_card_one {A : Mat7} {y : V7} (hk : (kerSet A y).card = 1) :
    imSet A y = Finset.univ := by
  have hmul := imSet_card_mul_kerSet_card A y
  rw [hk, mul_one] at hmul
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [v7_univ_card, hmul])

/-- Kernel-Sum Identity (`L2_C2`): `∑_{y ∈ V7} (|K(A, y)| - 1) = 127`. -/
theorem sum_kerSet_sub_one (A : Mat7) :
    Finset.univ.sum (fun y : V7 => (kerSet A y).card - 1) = 127 := by
  let nz : Finset V7 := Finset.univ.erase 0
  have hnz_card : nz.card = 127 := by
    dsimp only [nz]
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), v7_univ_card]
  have hterm : ∀ y : V7,
      (kerSet A y).card - 1 = nz.sum (fun x => if sliceMap A y x = 0 then 1 else 0) := by
    intro y
    rw [← Finset.card_erase_of_mem (zero_mem_kerSet A y)]
    have heq : (kerSet A y).erase 0 = nz.filter (fun x => sliceMap A y x = 0) := by
      ext x
      simp [kerSet, nz]
    rw [heq, Finset.card_filter]
  calc
    Finset.univ.sum (fun y : V7 => (kerSet A y).card - 1)
        = Finset.univ.sum (fun y : V7 => nz.sum (fun x => if sliceMap A y x = 0 then 1 else 0)) :=
          Finset.sum_congr rfl (fun y _ => hterm y)
    _ = nz.sum (fun x => Finset.univ.sum (fun y : V7 => if sliceMap A y x = 0 then 1 else 0)) :=
          Finset.sum_comm
    _ = nz.sum (fun _ => 1) := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          let yStar : V7 := mul7 (inv7 x) (linEval A x)
          have hiff : ∀ y : V7, sliceMap A y x = 0 ↔ y = yStar := by
            intro y
            unfold sliceMap
            rw [v7_add_eq_zero_iff]
            exact (mul7LeftEquiv x hx0).apply_eq_iff_eq_symm_apply
          have hsingle :
              Finset.univ.sum (fun y : V7 => if sliceMap A y x = 0 then 1 else 0) =
                if sliceMap A yStar x = 0 then 1 else 0 := by
            refine Fintype.sum_eq_single yStar (fun y hy => ?_)
            have hns : sliceMap A y x ≠ 0 := mt (hiff y).mp hy
            simp [hns]
          rw [hsingle, if_pos ((hiff yStar).mpr rfl)]
    _ = 127 := by simp [hnz_card]

/-! ### 5. Exact Primal `G`-Counting and Pigeonhole Disproof at `(14, 7)` (`L2_C3`) -/

private lemma nat_sum_eq_one_iff {s : Finset V7} {f : V7 → ℕ}
    (hsum : s.sum f = 1) :
    ∃ y₀ ∈ s, f y₀ = 1 ∧ ∀ y ∈ s, y ≠ y₀ → f y = 0 := by
  have hex : ∃ y₀ ∈ s, f y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : s.sum f = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨y₀, hy₀, hne0⟩ := hex
  have hsplit : f y₀ + (s.erase y₀).sum f = s.sum f := Finset.add_sum_erase s f hy₀
  have hfy₀ : f y₀ = 1 := by omega
  have herase : (s.erase y₀).sum f = 0 := by omega
  refine ⟨y₀, hy₀, hfy₀, fun y hy hne => ?_⟩
  have hmem : y ∈ s.erase y₀ := Finset.mem_erase.mpr ⟨hne, hy⟩
  exact (Finset.sum_eq_zero_iff.mp herase) y hmem

private lemma nat_sum_eq_card_imp_all_one {s : Finset V7} {f : V7 → ℕ}
    (hge : ∀ y ∈ s, 1 ≤ f y) (hsum : s.sum f = s.card) :
    ∀ y ∈ s, f y = 1 := by
  intro y hy
  have hsplit : f y + (s.erase y).sum f = s.sum f := Finset.add_sum_erase s f hy
  have hcard : (s.erase y).card + 1 = s.card := by
    have := Finset.card_erase_of_mem hy
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  have hlow : (s.erase y).card ≤ (s.erase y).sum f := by
    calc
      (s.erase y).card = (s.erase y).sum (fun _ => 1) := by simp
      _ ≤ (s.erase y).sum f := Finset.sum_le_sum (fun z hz => hge z (Finset.mem_of_mem_erase hz))
  have hge_y : 1 ≤ f y := hge y hy
  omega

def hasSingletonKerProfile (A : Mat7) : Prop :=
  ∃ y₀ : V7, (kerSet A y₀).card = 1 ∧ ∀ y : V7, y ≠ y₀ → (kerSet A y).card = 2

private lemma fiberCard_one_implies_profile {G : V7 → V7} {A B : Mat7} {α : V7}
    (hfib : fiberCard (fun z => mmFG G z + (linEval A (fst7 z) + linEval B (snd7 z))) α = 1) :
    ∃ y₀ : V7,
      ((kerSet A y₀).card = 1 ∧ ∀ y : V7, y ≠ y₀ → (kerSet A y).card = 2) ∧
      ∀ y : V7, y ≠ y₀ → G y ∉ (imSet A y).image (fun w => w + linEval B y + α) := by
  have hsum_slices :
      Finset.univ.sum (fun y : V7 => (fibSet A y (G y + linEval B y + α)).card) = 1 := by
    let f14 : V14 → ℕ := fun z =>
      if mmFG G z + (linEval A (fst7 z) + linEval B (snd7 z)) = α then 1 else 0
    have h14_eq : Finset.univ.sum f14 = 1 := by
      calc
        Finset.univ.sum f14
            = fiberCard (fun z => mmFG G z + (linEval A (fst7 z) + linEval B (snd7 z))) α :=
              (Finset.card_filter _ _).symm
        _ = 1 := hfib
    have hcomp : Finset.univ.sum (fun p : V7 × V7 => f14 (split14Equiv.symm p)) = Finset.univ.sum f14 :=
      split14Equiv.symm.sum_comp f14
    have hprod_eq :
        Finset.univ.sum (fun y : V7 => (fibSet A y (G y + linEval B y + α)).card) =
        Finset.univ.sum (fun p : V7 × V7 => f14 (split14Equiv.symm p)) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hfib_sum :
          (fibSet A y (G y + linEval B y + α)).card =
          Finset.univ.sum (fun x : V7 => if sliceMap A y x = G y + linEval B y + α then 1 else 0) :=
        Finset.card_filter _ _
      rw [hfib_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [f14]
      have hp : split14Equiv.symm (x, y) = pair7 x y := rfl
      have hfst : fst7 (pair7 x y) = x := congrArg Prod.fst (split14Equiv.right_inv (x, y))
      have hsnd : snd7 (pair7 x y) = y := congrArg Prod.snd (split14Equiv.right_inv (x, y))
      have hcond :
          (mmFG G (split14Equiv.symm (x, y)) +
            (linEval A (fst7 (split14Equiv.symm (x, y))) + linEval B (snd7 (split14Equiv.symm (x, y)))) = α) ↔
          sliceMap A y x = G y + linEval B y + α := by
        rw [hp]
        unfold mmFG sliceMap
        rw [hfst, hsnd]
        rw [← v7_add_eq_zero_iff, ← v7_add_eq_zero_iff (mul7 x y + linEval A x)]
        have hlhs :
            mul7 x y + G y + (linEval A x + linEval B y) + α =
            mul7 x y + linEval A x + (G y + linEval B y + α) := by
          funext i
          simp only [Pi.add_apply]
          ring
        rw [hlhs]
      by_cases hq : sliceMap A y x = G y + linEval B y + α
      · have hpq : mmFG G (split14Equiv.symm (x, y)) +
            (linEval A (fst7 (split14Equiv.symm (x, y))) + linEval B (snd7 (split14Equiv.symm (x, y)))) = α :=
          hcond.mpr hq
        simp [hpq, hq]
      · have hpq : mmFG G (split14Equiv.symm (x, y)) +
            (linEval A (fst7 (split14Equiv.symm (x, y))) + linEval B (snd7 (split14Equiv.symm (x, y)))) ≠ α :=
          mt hcond.mp hq
        simp [hpq, hq]
    exact hprod_eq.trans (hcomp.trans h14_eq)
  obtain ⟨y₀, _, hy₀_one, hy_zero⟩ := nat_sum_eq_one_iff hsum_slices
  have hk_y₀ : (kerSet A y₀).card = 1 := by
    by_cases hmem : G y₀ + linEval B y₀ + α ∈ imSet A y₀
    · rw [← fibSet_card_of_mem hmem]
      exact hy₀_one
    · rw [fibSet_eq_empty_of_notMem hmem] at hy₀_one
      simp at hy₀_one
  have hnot_im : ∀ y : V7, y ≠ y₀ → G y + linEval B y + α ∉ imSet A y := by
    intro y hne hmem
    have hzero := hy_zero y (Finset.mem_univ y) hne
    rw [fibSet_card_of_mem hmem] at hzero
    have hpos := one_le_kerSet_card A y
    omega
  have hk_ge2 : ∀ y : V7, y ≠ y₀ → 2 ≤ (kerSet A y).card := by
    intro y hne
    have hpos := one_le_kerSet_card A y
    by_contra hlt
    have hk1 : (kerSet A y).card = 1 := by omega
    have huniv := imSet_eq_univ_of_kerSet_card_one hk1
    exact hnot_im y hne (by rw [huniv]; exact Finset.mem_univ _)
  have hk_eq2 : ∀ y : V7, y ≠ y₀ → (kerSet A y).card = 2 := by
    have hsum127 := sum_kerSet_sub_one A
    have hsplit : ((kerSet A y₀).card - 1) +
        (Finset.univ.erase y₀).sum (fun y : V7 => (kerSet A y).card - 1) =
        Finset.univ.sum (fun y : V7 => (kerSet A y).card - 1) :=
      Finset.add_sum_erase Finset.univ (fun y : V7 => (kerSet A y).card - 1) (Finset.mem_univ y₀)
    rw [hk_y₀] at hsplit
    have herase_sum : (Finset.univ.erase y₀).sum (fun y : V7 => (kerSet A y).card - 1) = 127 := by omega
    have herase_card : (Finset.univ.erase y₀).card = 127 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), v7_univ_card]
    have hall1 := nat_sum_eq_card_imp_all_one
      (s := Finset.univ.erase y₀)
      (f := fun y : V7 => (kerSet A y).card - 1)
      (fun y hy => by
        have := hk_ge2 y (Finset.mem_erase.mp hy).1
        omega)
      (herase_sum.trans herase_card.symm)
    intro y hne
    have h1 := hall1 y (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
    have h2 := hk_ge2 y hne
    omega
  refine ⟨y₀, ⟨hk_y₀, hk_eq2⟩, fun y hne hmem => ?_⟩
  obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hmem
  have hGw : G y + linEval B y + α = w := by
    rw [← hw_eq]
    calc
      w + linEval B y + α + linEval B y + α
          = w + (linEval B y + linEval B y) + (α + α) := by
              funext i
              simp only [Pi.add_apply]
              ring
      _ = w := by rw [v7_add_self, v7_add_self, add_zero, add_zero]
  exact hnot_im y hne (by rwa [hGw])

noncomputable def boxG (A B : Mat7) (α : V7) : Finset (V7 → V7) :=
  @dite (Finset (V7 → V7)) (hasSingletonKerProfile A) (Classical.propDecidable _)
    (fun h =>
      let y₀ := Classical.choose h
      Fintype.piFinset (fun y : V7 =>
        if y = y₀ then Finset.univ
        else Finset.univ \ ((imSet A y).image (fun w => w + linEval B y + α))))
    (fun _ => ∅)

private lemma mem_boxG_of_fiberCard_one {G : V7 → V7} {A B : Mat7} {α : V7}
    (hfib : fiberCard (fun z => mmFG G z + (linEval A (fst7 z) + linEval B (snd7 z))) α = 1) :
    G ∈ boxG A B α := by
  obtain ⟨y₁, hprof₁, havoid₁⟩ := fiberCard_one_implies_profile hfib
  have hA : hasSingletonKerProfile A := ⟨y₁, hprof₁⟩
  unfold boxG
  rw [dif_pos hA]
  let y₀ := Classical.choose hA
  have hprof₀ := Classical.choose_spec hA
  have hy_eq : y₀ = y₁ := by
    by_contra hne
    have h1 : (kerSet A y₀).card = 1 := hprof₀.1
    have h2 : (kerSet A y₀).card = 2 := hprof₁.2 y₀ hne
    omega
  rw [Fintype.mem_piFinset]
  intro y
  split_ifs with hy
  · exact Finset.mem_univ (G y)
  · rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ (G y), ?_⟩
    have hy1 : y ≠ y₁ := by rwa [← hy_eq]
    exact havoid₁ y hy1

private lemma boxG_card_le (A B : Mat7) (α : V7) : (boxG A B α).card ≤ 2 ^ 769 := by
  unfold boxG
  letI : Decidable (hasSingletonKerProfile A) := Classical.propDecidable _
  split_ifs with hA
  · let y₀ := Classical.choose hA
    have hprof₀ := Classical.choose_spec hA
    rw [Fintype.card_piFinset]
    have hfactor : ∀ y : V7,
        (if y = y₀ then (Finset.univ : Finset V7)
         else Finset.univ \ ((imSet A y).image (fun w => w + linEval B y + α))).card =
        if y = y₀ then 128 else 64 := by
      intro y
      split_ifs with hy
      · exact v7_univ_card
      · have hk2 : (kerSet A y).card = 2 := hprof₀.2 y hy
        have hmul := imSet_card_mul_kerSet_card A y
        rw [hk2] at hmul
        have him64 : (imSet A y).card = 64 := by omega
        let sh : V7 → V7 := fun w => w + linEval B y + α
        have hsh_inj : Function.Injective sh := by
          intro w₁ w₂ heq
          dsimp only [sh] at heq
          exact add_right_cancel (add_right_cancel heq)
        have hsh_card : ((imSet A y).image sh).card = 64 := by
          rw [Finset.card_image_of_injective _ hsh_inj, him64]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), v7_univ_card, hsh_card]
    have hprod_congr :
        Finset.univ.prod (fun y : V7 =>
          (if y = y₀ then (Finset.univ : Finset V7)
           else Finset.univ \ ((imSet A y).image (fun w => w + linEval B y + α))).card) =
        Finset.univ.prod (fun y : V7 => if y = y₀ then 128 else 64) :=
      Finset.prod_congr rfl (fun y _ => hfactor y)
    rw [hprod_congr]
    have hsplit := Finset.mul_prod_erase Finset.univ (fun y : V7 => if y = y₀ then (128 : ℕ) else 64) (Finset.mem_univ y₀)
    rw [← hsplit, if_pos rfl]
    have herase_prod :
        (Finset.univ.erase y₀).prod (fun y : V7 => if y = y₀ then (128 : ℕ) else 64) = 64 ^ 127 := by
      calc
        (Finset.univ.erase y₀).prod (fun y : V7 => if y = y₀ then (128 : ℕ) else 64)
            = (Finset.univ.erase y₀).prod (fun _ => (64 : ℕ)) := by
                refine Finset.prod_congr rfl (fun y hy => ?_)
                rw [if_neg (Finset.mem_erase.mp hy).1]
        _ = 64 ^ (Finset.univ.erase y₀).card := by simp
        _ = 64 ^ 127 := by rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), v7_univ_card]
    rw [herase_prod]
    have h128 : (128 : ℕ) = 2 ^ 7 := by decide
    have h64 : (64 : ℕ) = 2 ^ 6 := by decide
    rw [h128, h64, ← pow_mul, ← pow_add]
  · rw [Finset.card_empty]
    exact Nat.zero_le _

private lemma pigeonhole_avoid {I J : Type*} [Fintype I] [Fintype J]
    (B : I → Finset J) (M : ℕ)
    (hB : ∀ i : I, (B i).card ≤ M)
    (hlt : Fintype.card I * M < Fintype.card J) :
    ∃ j : J, ∀ i : I, j ∉ B i := by
  by_contra hall
  push Not at hall
  let hit : I → J → ℕ := fun i j =>
    @ite ℕ (j ∈ B i) (Classical.propDecidable (j ∈ B i)) 1 0
  let total : ℕ := Finset.univ.sum (fun i : I => Finset.univ.sum (fun j : J => hit i j))
  have hlow : Fintype.card J ≤ total := by
    have hswap : total = Finset.univ.sum (fun j : J => Finset.univ.sum (fun i : I => hit i j)) :=
      Finset.sum_comm
    rw [hswap, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun j _ => ?_)
    obtain ⟨i₀, hi₀⟩ := hall j
    have h1 : hit i₀ j = 1 := by
      dsimp only [hit]
      exact @ite_cond_eq_true ℕ (j ∈ B i₀) (Classical.propDecidable _) 1 0 (eq_true hi₀)
    have hle_i₀ : hit i₀ j ≤ Finset.univ.sum (fun i : I => hit i j) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (hit i j)) (Finset.mem_univ i₀)
    omega
  have hhigh : total ≤ Fintype.card I * M := by
    have hrow : ∀ i : I, Finset.univ.sum (fun j : J => hit i j) ≤ M := by
      intro i
      let decMem : DecidablePred (fun j : J => j ∈ B i) :=
        fun j => Classical.propDecidable (j ∈ B i)
      have hsum_eq :
          Finset.univ.sum (fun j : J => hit i j) =
          (@Finset.filter J (fun j => j ∈ B i) decMem Finset.univ).card := by
        rw [@Finset.card_filter J (fun j => j ∈ B i) decMem Finset.univ]
      have hfilt_eq :
          @Finset.filter J (fun j => j ∈ B i) decMem Finset.univ = B i := by
        ext j
        simp only [@Finset.mem_filter J (fun j => j ∈ B i) decMem Finset.univ j,
          Finset.mem_univ, true_and]
      rw [hsum_eq, hfilt_eq]
      exact hB i
    have hsum_le : total ≤ Finset.univ.sum (fun _ : I => M) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    have hconst : Finset.univ.sum (fun _ : I => M) = Fintype.card I * M := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact hsum_le.trans (le_of_eq hconst)
  omega

theorem exists_bent_without_minus_shift :
    ∃ F : V14 → V7,
      IsVectorialBent F ∧
      ¬ ∃ L : V14 →ₗ[ZMod 2] V7, IsAlmostBalancedMinus (fun z => F z + L z) := by
  have h128 : (128 : ℕ) = 2 ^ 7 := by decide
  have hMat_card : Fintype.card Mat7 = 2 ^ 49 := by
    simp only [Mat7, Fintype.card_pi, Finset.prod_const, Finset.card_fin]
    rw [ZMod.card, ← pow_mul]
  have hIdx_card : Fintype.card (Mat7 × Mat7 × V7) = 2 ^ 105 := by
    rw [Fintype.card_prod, Fintype.card_prod, hMat_card, v7_card, h128, ← pow_add, ← pow_add]
  have hfun_card : Fintype.card (V7 → V7) = 2 ^ 896 := by
    rw [Fintype.card_fun, v7_card]
    conv_lhs => arg 1; rw [h128]
    rw [← pow_mul]
  have hlt : Fintype.card (Mat7 × Mat7 × V7) * 2 ^ 769 < Fintype.card (V7 → V7) := by
    rw [hIdx_card, hfun_card, ← pow_add]
    exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 105 + 769 < 896)
  obtain ⟨G₀, hG₀⟩ := pigeonhole_avoid
    (fun p : Mat7 × Mat7 × V7 => boxG p.1 p.2.1 p.2.2)
    (2 ^ 769)
    (fun p => boxG_card_le p.1 p.2.1 p.2.2)
    hlt
  refine ⟨mmFG G₀, mmFG_isVectorialBent G₀, ?_⟩
  rintro ⟨L, k, hk14, _, α, hfib_int, _⟩
  have hk7 : k = 7 := by omega
  subst hk7
  have hrhs : (2 : ℤ) ^ (2 * 7 - 7) - (2 : ℤ) ^ 7 + (2 : ℤ) ^ (7 - 7) = 1 := by decide
  rw [hrhs] at hfib_int
  have hfib_nat : fiberCard (fun z => mmFG G₀ z + L z) α = 1 := by exact_mod_cast hfib_int
  have hfun_eq :
      (fun z => mmFG G₀ z + L z) =
      (fun z => mmFG G₀ z + (linEval (matA L) (fst7 z) + linEval (matB L) (snd7 z))) := by
    funext z
    rw [linear_decomp14 L z]
  rw [hfun_eq] at hfib_nat
  exact hG₀ (matA L, matB L, α) (mem_boxG_of_fiberCard_one hfib_nat)

theorem not_extremalLinearShiftQuestion : ¬ ExtremalLinearShiftQuestion := by
  intro hQ
  obtain ⟨F, hBent, hNoMinus⟩ := exists_bent_without_minus_shift
  exact hNoMinus (hQ 14 7 F (by decide) (by decide) hBent).2

end KolschPolujan2302

end
