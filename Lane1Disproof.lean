module

public import Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace KolschPolujan2302

section Lane1Proof

private abbrev V7 := Fin 7 → ZMod 2
private abbrev U14 := Fin 14 → ZMod 2
private abbrev K7 := GaloisField 2 7

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def gfEquiv : V7 ≃ₗ[ZMod 2] K7 :=
  LinearEquiv.ofFinrankEq V7 K7 (by
    rw [Module.finrank_fin_fun, GaloisField.finrank 2 (by decide : 7 ≠ 0)])

private noncomputable instance : Fintype K7 := Fintype.ofFinite K7
private noncomputable instance : DecidableEq K7 := Classical.decEq K7

private lemma card_K7 : Fintype.card K7 = 128 := by
  rw [← Fintype.card_congr gfEquiv.toEquiv]
  simp [V7, ZMod.card]

private noncomputable def gfMul (a b : V7) : V7 :=
  gfEquiv.symm (gfEquiv a * gfEquiv b)

private noncomputable def gfInv (a : V7) : V7 :=
  gfEquiv.symm ((gfEquiv a)⁻¹)

private lemma add_gfMul (a b c : V7) : gfMul (a + b) c = gfMul a c + gfMul b c := by
  simp [gfMul, add_mul]

private lemma zero_gfMul (a : V7) : gfMul 0 a = 0 := by
  simp [gfMul]

private lemma smul_gfMul (c : ZMod 2) (a b : V7) : gfMul (c • a) b = c • gfMul a b := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl <;> simp [zero_gfMul]

private lemma sum_gfMul {n : ℕ} (s : Finset (Fin n)) (f : Fin n → V7) (y : V7) :
    gfMul (s.sum f) y = s.sum (fun i => gfMul (f i) y) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_gfMul]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_gfMul, ih]

private lemma gfMul_gfInv_mul (b u : V7) (hb : b ≠ 0) :
    gfMul b (gfMul (gfInv b) u) = u := by
  have hbe : gfEquiv b ≠ 0 := fun h => hb (gfEquiv.injective (by simpa using h))
  simp [gfMul, gfInv, mul_inv_cancel_left₀ hbe]

private lemma gfMul_eq_iff_eq_gfInv_mul (b y u : V7) (hb : b ≠ 0) :
    gfMul b y = u ↔ y = gfMul (gfInv b) u := by
  have hbe : gfEquiv b ≠ 0 := fun h => hb (gfEquiv.injective (by simpa using h))
  constructor
  · intro h
    have he : gfEquiv b * gfEquiv y = gfEquiv u := by
      have := congrArg gfEquiv h
      simpa [gfMul] using this
    apply gfEquiv.injective
    simpa [gfMul, gfInv] using (eq_inv_mul_iff_mul_eq₀ hbe).mpr he
  · rintro rfl
    exact gfMul_gfInv_mul b u hb

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod2_sub_eq_add : ∀ z w : ZMod 2, z - w = z + w := by decide

private lemma pi_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

private lemma pi_add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : x i + y i = 0 := congrFun h i
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
      simp_all
  · rintro rfl
    exact pi_add_self x

private lemma pi_eq_sum_single {n : ℕ} (x : Fin n → ZMod 2) :
    x = Finset.univ.sum (fun i : Fin n => x i • Pi.single i (1 : ZMod 2)) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private lemma chi_zero : chi 0 = 1 := rfl
private lemma chi_one : chi 1 = -1 := rfl
private lemma chi_add : ∀ z w : ZMod 2, chi (z + w) = chi z * chi w := by decide
private lemma chi_sq : ∀ z : ZMod 2, (chi z) ^ 2 = 1 := by decide

private lemma chi_inj {z w : ZMod 2} (h : chi z = chi w) : z = w := by
  revert z w h
  decide

private lemma dot_comm {n : ℕ} (x y : Fin n → ZMod 2) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

private lemma dot_add_left {n : ℕ} (x y z : Fin n → ZMod 2) :
    dot (x + y) z = dot x z + dot y z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp [add_mul])

private lemma dot_add_right {n : ℕ} (x y z : Fin n → ZMod 2) :
    dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y x, dot_comm z x]

private lemma dot_zero_left {n : ℕ} (x : Fin n → ZMod 2) : dot 0 x = 0 := by simp [dot]
private lemma dot_zero_right {n : ℕ} (x : Fin n → ZMod 2) : dot x 0 = 0 := by simp [dot]

private lemma dot_smul_right {n : ℕ} (c : ZMod 2) (x y : Fin n → ZMod 2) :
    dot x (c • y) = c * dot x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [dot_zero_right]

private lemma dot_sum_right {n m : ℕ} (x : Fin n → ZMod 2) (s : Finset (Fin m))
    (f : Fin m → (Fin n → ZMod 2)) :
    dot x (s.sum f) = s.sum (fun i => dot x (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_right]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_right, ih]

private lemma dot_single_left {n : ℕ} (i : Fin n) (c : ZMod 2) (x : Fin n → ZMod 2) :
    dot (Pi.single i c) x = c * x i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma dot_single_right {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) (c : ZMod 2) :
    dot x (Pi.single i c) = x i * c := by
  rw [dot_comm, dot_single_left, mul_comm]

private lemma exists_eq_one_of_ne_zero {n : ℕ} {b : Fin n → ZMod 2} (hb : b ≠ 0) :
    ∃ i : Fin n, b i = 1 := by
  by_contra h
  apply hb
  funext i
  rcases zmod2_eq_zero_or_one (b i) with h0 | h1
  · exact h0
  · exact absurd ⟨i, h1⟩ h

private lemma sum_chi_dot {n : ℕ} (b : Fin n → ZMod 2) :
    Finset.univ.sum (fun x : Fin n → ZMod 2 => chi (dot b x)) =
      if b = 0 then (2 : ℤ) ^ n else 0 := by
  split_ifs with hb
  · subst hb
    simp [dot_zero_left, chi_zero, ZMod.card]
  · obtain ⟨i₀, hi₀⟩ := exists_eq_one_of_ne_zero hb
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun x => x + Pi.single i₀ 1
        invFun := fun x => x + Pi.single i₀ 1
        left_inv := fun x => by dsimp; rw [add_assoc, pi_add_self, add_zero]
        right_inv := fun x => by dsimp; rw [add_assoc, pi_add_self, add_zero] }
    have hsum := Fintype.sum_equiv e (fun x => chi (dot b (e x))) (fun x => chi (dot b x)) (fun _ => rfl)
    have hneg : ∀ x : Fin n → ZMod 2, chi (dot b (e x)) = - chi (dot b x) := by
      intro x
      dsimp [e]
      rw [dot_add_right, dot_single_right, hi₀, mul_one, chi_add, chi_one]
      ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

private lemma card_V7 : Fintype.card V7 = 128 := by simp [V7, ZMod.card]

private lemma card_filter_dot_eq_K7 (b : V7) (hb : b ≠ 0) (c : ZMod 2) :
    (Finset.univ.filter (fun w : K7 => dot b (gfEquiv.symm w) = c)).card = 64 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_eq_one_of_ne_zero hb
  let delta : K7 := gfEquiv (Pi.single i₀ 1)
  have hdelta : gfEquiv.symm delta = Pi.single i₀ 1 := gfEquiv.symm_apply_apply _
  let S0 := Finset.univ.filter (fun w : K7 => dot b (gfEquiv.symm w) = c)
  let S1 := Finset.univ.filter (fun w : K7 => dot b (gfEquiv.symm w) = c + 1)
  have hdelta_add : ∀ w : K7, w + delta + delta = w := by
    intro w
    apply gfEquiv.symm.injective
    rw [map_add, map_add, hdelta, add_assoc, pi_add_self, add_zero]
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun w _ => w + delta) ?_ ?_ ?_
    · intro w hw
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_add, hdelta, dot_add_right, dot_single_right, hi₀, mul_one, hw]
    · intro w₁ _ w₂ _ h
      have := congrArg (fun z => z + delta) h
      simpa [hdelta_add] using this
    · intro w hw
      refine ⟨w + delta, ?_, hdelta_add w⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_add, hdelta, dot_add_right, dot_single_right, hi₀, mul_one, hw,
        add_assoc, zmod2_add_self, add_zero]
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro w _ hw0 hw1
    rw [hw0] at hw1
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> revert hw1 <;> decide
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext w
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_eq_zero_or_one (dot b (gfEquiv.symm w)) with h | h <;>
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      rw [h] <;> decide
  have hsum : S0.card + S1.card = 128 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact card_K7
  change S0.card = 64
  omega

private def fst7 (z : U14) : V7 := fun i => z (Fin.castAdd 7 i)
private def snd7 (z : U14) : V7 := fun i => z (Fin.natAdd 7 i)

private def join14 (p : V7 × V7) : U14 :=
  fun k => if hk : k.val < 7 then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - 7, by omega⟩

private def splitEquiv : U14 ≃ (V7 × V7) where
  toFun z := (fst7 z, snd7 z)
  invFun := join14
  left_inv z := by
    funext k
    dsimp [join14, fst7, snd7]
    split_ifs with hk
    · rfl
    · congr 1
      apply Fin.ext
      dsimp [Fin.natAdd]
      omega
  right_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · funext i
      dsimp [fst7, join14, Fin.castAdd]
      split_ifs with hk
      · rfl
      · exact absurd i.isLt hk
    · funext i
      dsimp [snd7, join14, Fin.natAdd]
      split_ifs with hk
      · omega
      · congr 1
        apply Fin.ext
        dsimp
        omega

private lemma fst7_join14 (x y : V7) : fst7 (join14 (x, y)) = x :=
  congrArg Prod.fst (splitEquiv.right_inv (x, y))

private lemma snd7_join14 (x y : V7) : snd7 (join14 (x, y)) = y :=
  congrArg Prod.snd (splitEquiv.right_inv (x, y))

private lemma join14_add (x₁ y₁ x₂ y₂ : V7) :
    join14 (x₁ + x₂, y₁ + y₂) = join14 (x₁, y₁) + join14 (x₂, y₂) := by
  funext k
  dsimp [join14]
  split_ifs <;> rfl

private lemma join14_smul (c : ZMod 2) (x y : V7) :
    join14 (c • x, c • y) = c • join14 (x, y) := by
  funext k
  dsimp [join14]
  split_ifs <;> rfl

private lemma join14_zero : join14 (0, 0) = 0 := by
  funext k
  dsimp [join14]
  split_ifs <;> rfl

private lemma dot_join14 (u v x y : V7) :
    dot (join14 (u, v)) (join14 (x, y)) = dot u x + dot v y := by
  have hsum := Fin.sum_univ_add (a := 7) (b := 7)
    (fun k : Fin (7 + 7) => join14 (u, v) k * join14 (x, y) k)
  unfold dot
  exact hsum.trans (congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun i _ => by
      change fst7 (join14 (u, v)) i * fst7 (join14 (x, y)) i = u i * x i
      rw [fst7_join14, fst7_join14]))
    (Finset.sum_congr rfl (fun i _ => by
      change snd7 (join14 (u, v)) i * snd7 (join14 (x, y)) i = v i * y i
      rw [snd7_join14, snd7_join14])))

private noncomputable def mmF0 (x y : V7) : V7 :=
  fun j => dot x (gfMul (Pi.single j 1) y)

private lemma dot_mmF0 (b x y : V7) : dot b (mmF0 x y) = dot x (gfMul b y) := by
  conv_rhs => rw [pi_eq_sum_single b]
  rw [sum_gfMul, dot_sum_right]
  have h1 : dot b (mmF0 x y) = Finset.univ.sum (fun j : Fin 7 => b j * dot x (gfMul (Pi.single j 1) y)) := rfl
  rw [h1]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_gfMul, dot_smul_right]

private noncomputable def mmF (G : V7 → V7) (z : U14) : V7 :=
  mmF0 (fst7 z) (snd7 z) + G (snd7 z)

private lemma walsh_eq_sum_chi {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    walsh f a = Finset.univ.sum (fun x => chi (f x + dot a x)) := by
  unfold walsh chi
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [zmod2_sub_eq_add]

private lemma sum_ite_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) (f : α → ℤ) :
    Finset.univ.sum (fun a : α => if a = a₀ then f a else 0) = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp only [↓reduceIte]
  · intro a _ hne
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ a₀) h

private lemma walsh_mmF (G : V7 → V7) (b u v : V7) (hb : b ≠ 0) :
    walsh (fun z => dot b (mmF G z)) (join14 (u, v)) =
      (128 : ℤ) * chi (dot b (G (gfMul (gfInv b) u)) + dot v (gfMul (gfInv b) u)) := by
  rw [walsh_eq_sum_chi]
  have hreidx := Fintype.sum_equiv splitEquiv.symm
    (fun p : V7 × V7 => chi (dot b (mmF G (splitEquiv.symm p)) + dot (join14 (u, v)) (splitEquiv.symm p)))
    (fun z : U14 => chi (dot b (mmF G z) + dot (join14 (u, v)) z))
    (fun _ => rfl)
  rw [← hreidx, Fintype.sum_prod_type_right]
  let y₀ : V7 := gfMul (gfInv b) u
  have hinner : ∀ y : V7,
      Finset.univ.sum (fun x : V7 =>
        chi (dot b (mmF G (join14 (x, y))) + dot (join14 (u, v)) (join14 (x, y)))) =
      if y = y₀ then (128 : ℤ) * chi (dot b (G y) + dot v y) else 0 := by
    intro y
    have hterm : ∀ x : V7,
        chi (dot b (mmF G (join14 (x, y))) + dot (join14 (u, v)) (join14 (x, y))) =
          chi (dot b (G y) + dot v y) * chi (dot (gfMul b y + u) x) := by
      intro x
      dsimp [mmF]
      rw [fst7_join14, snd7_join14, dot_add_right, dot_mmF0, dot_join14,
        dot_comm x (gfMul b y), ← chi_add]
      refine congrArg chi ?_
      rw [dot_add_left]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, sum_chi_dot]
    have hcond : (gfMul b y + u = 0) ↔ (y = y₀) := by
      rw [pi_add_eq_zero_iff, gfMul_eq_iff_eq_gfInv_mul b y u hb]
    split_ifs with h1 h2 h2
    · norm_num
      ring
    · exfalso; exact h2 (hcond.mp h1)
    · exfalso; exact h1 (hcond.mpr h2)
    · ring
  change Finset.univ.sum (fun y : V7 =>
    Finset.univ.sum (fun x : V7 =>
      chi (dot b (mmF G (join14 (x, y))) + dot (join14 (u, v)) (join14 (x, y))))) =
    (128 : ℤ) * chi (dot b (G y₀) + dot v y₀)
  rw [Finset.sum_congr rfl (fun y _ => hinner y)]
  exact sum_ite_eq_of_mem y₀ (fun y => (128 : ℤ) * chi (dot b (G y) + dot v y))

private lemma isVectorialBent_mmF (G : V7 → V7) : IsVectorialBent (mmF G) := by
  refine ⟨by decide, by decide, fun b hb => ⟨by decide, fun a => ?_⟩⟩
  have ha : a = join14 (fst7 a, snd7 a) := (splitEquiv.left_inv a).symm
  rw [ha, walsh_mmF G b (fst7 a) (snd7 a) hb, mul_pow, chi_sq]
  norm_num

private lemma walsh_of_isAlmostBalancedMinus (H : U14 → V7) (b : V7) (hb : b ≠ 0)
    (α : V7) (hα : (fiberCard H α : ℤ) = 1)
    (hβ : ∀ β : V7, β ≠ α → (fiberCard H β : ℤ) = 129) :
    walsh (fun z => dot b (H z)) 0 = (128 : ℤ) * chi (1 + dot b α) := by
  rw [walsh_eq_sum_chi]
  simp_rw [dot_zero_left, add_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (g := H) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : V7,
      (Finset.univ.filter (fun z : U14 => H z = y)).sum (fun z => chi (dot b (H z))) =
        (129 : ℤ) * chi (dot b y) - (if y = α then (128 : ℤ) * chi (dot b α) else 0) := by
    intro y
    have hconst : (Finset.univ.filter (fun z : U14 => H z = y)).sum (fun z => chi (dot b (H z))) =
        (fiberCard H y : ℤ) * chi (dot b y) := by
      trans (Finset.univ.filter (fun z : U14 => H z = y)).sum (fun _ => chi (dot b y))
      · refine Finset.sum_congr rfl (fun z hz => ?_)
        rw [(Finset.mem_filter.mp hz).2]
      · simp only [fiberCard, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    by_cases hy : y = α
    · subst hy
      simp only [↓reduceIte, hα]
      ring
    · simp only [hy, ↓reduceIte, hβ y hy]
      ring
  rw [Finset.sum_congr rfl (fun y _ => hfib y), Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_chi_dot b, sum_ite_eq_of_mem α (fun _ => (128 : ℤ) * chi (dot b α))]
  simp only [hb, ↓reduceIte, mul_zero, zero_sub, chi_add, chi_one]
  ring

private def linOfMat (M : Fin 14 → V7) : U14 →ₗ[ZMod 2] V7 where
  toFun z := Finset.univ.sum (fun k : Fin 14 => z k • M k)
  map_add' z₁ z₂ := by
    dsimp
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => add_smul (z₁ k) (z₂ k) (M k))
  map_smul' c z := by
    dsimp
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _ => mul_smul c (z k) (M k))

private lemma eq_linOfMat (L : U14 →ₗ[ZMod 2] V7) :
    L = linOfMat (fun k => L (Pi.single k 1)) := by
  apply LinearMap.ext
  intro z
  have hz := pi_eq_sum_single z
  have hL : L z = Finset.univ.sum (fun k : Fin 14 => z k • L (Pi.single k 1)) := by
    conv_lhs => rw [hz]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => map_smul L (z k) _)
  exact hL

private def adjA (L : U14 →ₗ[ZMod 2] V7) (b : V7) : V7 :=
  fun i => dot b (L (join14 (Pi.single i 1, 0)))

private def adjB (L : U14 →ₗ[ZMod 2] V7) (b : V7) : V7 :=
  fun i => dot b (L (join14 (0, Pi.single i 1)))

private lemma adjA_add (L : U14 →ₗ[ZMod 2] V7) (b₁ b₂ : V7) :
    adjA L (b₁ + b₂) = adjA L b₁ + adjA L b₂ := by
  funext i
  exact dot_add_left b₁ b₂ _

private lemma adjB_add (L : U14 →ₗ[ZMod 2] V7) (b₁ b₂ : V7) :
    adjB L (b₁ + b₂) = adjB L b₁ + adjB L b₂ := by
  funext i
  exact dot_add_left b₁ b₂ _

private lemma adjB_zero (L : U14 →ₗ[ZMod 2] V7) : adjB L 0 = 0 := by
  funext i
  exact dot_zero_left _

private lemma dot_L_join14 (L : U14 →ₗ[ZMod 2] V7) (b x y : V7) :
    dot b (L (join14 (x, y))) = dot (adjA L b) x + dot (adjB L b) y := by
  have hsplit : join14 (x, y) = join14 (x, 0) + join14 (0, y) := by
    funext k
    dsimp [join14]
    split_ifs <;> simp
  have hx : join14 (x, 0) = Finset.univ.sum (fun i : Fin 7 => x i • join14 (Pi.single i 1, 0)) := by
    conv_lhs => rw [pi_eq_sum_single x]
    induction (Finset.univ : Finset (Fin 7)) using Finset.induction_on with
    | empty => simp [join14_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      calc
        join14 (x i • Pi.single i 1 + s.sum (fun j => x j • Pi.single j 1), 0)
          = join14 (x i • Pi.single i 1 + s.sum (fun j => x j • Pi.single j 1), x i • 0 + 0) := by simp
        _ = join14 (x i • Pi.single i 1, x i • 0) + join14 (s.sum (fun j => x j • Pi.single j 1), 0) :=
              join14_add _ _ _ _
        _ = x i • join14 (Pi.single i 1, 0) + join14 (s.sum (fun j => x j • Pi.single j 1), 0) := by
              rw [join14_smul]
  have hy : join14 (0, y) = Finset.univ.sum (fun i : Fin 7 => y i • join14 (0, Pi.single i 1)) := by
    conv_lhs => rw [pi_eq_sum_single y]
    induction (Finset.univ : Finset (Fin 7)) using Finset.induction_on with
    | empty => simp [join14_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      calc
        join14 (0, y i • Pi.single i 1 + s.sum (fun j => y j • Pi.single j 1))
          = join14 (y i • 0 + 0, y i • Pi.single i 1 + s.sum (fun j => y j • Pi.single j 1)) := by simp
        _ = join14 (y i • 0, y i • Pi.single i 1) + join14 (0, s.sum (fun j => y j • Pi.single j 1)) :=
              join14_add _ _ _ _
        _ = y i • join14 (0, Pi.single i 1) + join14 (0, s.sum (fun j => y j • Pi.single j 1)) := by
              rw [join14_smul]
  rw [hsplit, map_add, dot_add_right, hx, hy, map_sum, map_sum, dot_sum_right, dot_sum_right]
  have ha1 : dot (adjA L b) x =
      Finset.univ.sum (fun i : Fin 7 => adjA L b i * x i) := rfl
  have hb1 : dot (adjB L b) y =
      Finset.univ.sum (fun i : Fin 7 => adjB L b i * y i) := rfl
  rw [ha1, hb1]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, dot_smul_right, mul_comm]
    rfl
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, dot_smul_right, mul_comm]
    rfl

-- Work on K7 -> K7 (where Fintype K7 is noncomputable/opaque, completely avoiding 128-way Pi.fintype WHNF unfolding!)
private noncomputable def yOfK (L : U14 →ₗ[ZMod 2] V7) (bk : K7) : K7 :=
  bk⁻¹ * gfEquiv (adjA L (gfEquiv.symm bk))

private noncomputable def rhsOfK (L : U14 →ₗ[ZMod 2] V7) (α : V7) (bk : K7) : ZMod 2 :=
  let b := gfEquiv.symm bk
  1 + dot b α + dot (adjB L b) (gfEquiv.symm (yOfK L bk))

private noncomputable def nzK7 : Finset K7 := Finset.univ.erase 0

private lemma card_nzK7 : nzK7.card = 127 := by
  rw [nzK7, Finset.card_erase_of_mem (Finset.mem_univ _)]
  change Fintype.card K7 - 1 = 127
  rw [card_K7]

private noncomputable def goodHs (L : U14 →ₗ[ZMod 2] V7) (α : V7) : Finset (K7 → K7) :=
  @Finset.filter (K7 → K7)
    (fun H => ∀ bk ∈ nzK7, dot (gfEquiv.symm bk) (gfEquiv.symm (H (yOfK L bk))) = rhsOfK L α bk)
    (Classical.decPred _) Finset.univ

private lemma mem_goodHs_iff (L : U14 →ₗ[ZMod 2] V7) (α : V7) (H : K7 → K7) :
    H ∈ goodHs L α ↔
      ∀ bk ∈ nzK7, dot (gfEquiv.symm bk) (gfEquiv.symm (H (yOfK L bk))) = rhsOfK L α bk := by
  unfold goodHs
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ H, h⟩⟩

private noncomputable def toV7Map (H : K7 → K7) : V7 → V7 :=
  fun y => gfEquiv.symm (H (gfEquiv y))

private lemma mem_goodHs_of_minus (H : K7 → K7) (L : U14 →ₗ[ZMod 2] V7)
    (hMinus : IsAlmostBalancedMinus (fun z => mmF (toV7Map H) z + L z)) :
    ∃ α : V7, H ∈ goodHs L α := by
  classical
  rcases hMinus with ⟨k, hk14, _, α, hα, hβ⟩
  have hk : k = 7 := by omega
  subst hk
  have hα' : (fiberCard (fun z => mmF (toV7Map H) z + L z) α : ℤ) = 1 := by
    calc
      (fiberCard (fun z => mmF (toV7Map H) z + L z) α : ℤ)
        = (2 : ℤ) ^ (2 * 7 - 7) - (2 : ℤ) ^ 7 + (2 : ℤ) ^ (7 - 7) := hα
      _ = 1 := by norm_num
  have hβ' : ∀ β : V7, β ≠ α → (fiberCard (fun z => mmF (toV7Map H) z + L z) β : ℤ) = 129 := by
    intro β hne
    calc
      (fiberCard (fun z => mmF (toV7Map H) z + L z) β : ℤ)
        = (2 : ℤ) ^ (2 * 7 - 7) + (2 : ℤ) ^ (7 - 7) := hβ β hne
      _ = 129 := by norm_num
  refine ⟨α, ?_⟩
  rw [mem_goodHs_iff]
  intro bk hbk_mem
  have hbk0 : bk ≠ 0 := (Finset.mem_erase.mp hbk_mem).1
  let b : V7 := gfEquiv.symm bk
  have hb : b ≠ 0 := fun h0 => hbk0 (by simpa [b] using congrArg gfEquiv h0)
  have hw1 := walsh_of_isAlmostBalancedMinus (fun z => mmF (toV7Map H) z + L z) b hb α hα' hβ'
  have hw_eq : walsh (fun z => dot b (mmF (toV7Map H) z + L z)) 0 =
      walsh (fun z => dot b (mmF (toV7Map H) z)) (join14 (adjA L b, adjB L b)) := by
    rw [walsh_eq_sum_chi, walsh_eq_sum_chi]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    congr 1
    have hz : z = join14 (fst7 z, snd7 z) := (splitEquiv.left_inv z).symm
    conv_lhs => rw [dot_zero_left, add_zero, dot_add_right, hz, dot_L_join14]
    conv_rhs => rw [hz, dot_join14]
  rw [hw_eq, walsh_mmF (toV7Map H) b (adjA L b) (adjB L b) hb] at hw1
  have hy_eq : gfMul (gfInv b) (adjA L b) = gfEquiv.symm (yOfK L bk) := by
    dsimp [gfMul, gfInv, yOfK, b]
    simp
  have hH_eq : toV7Map H (gfMul (gfInv b) (adjA L b)) = gfEquiv.symm (H (yOfK L bk)) := by
    rw [hy_eq]
    dsimp [toV7Map]
    simp
  rw [hH_eq, hy_eq] at hw1
  have hchi : chi (dot b (gfEquiv.symm (H (yOfK L bk))) + dot (adjB L b) (gfEquiv.symm (yOfK L bk))) =
      chi (1 + dot b α) := by
    linarith
  have heq := chi_inj hchi
  dsimp [rhsOfK, b]
  have := congrArg (fun t => t + dot (adjB L b) (gfEquiv.symm (yOfK L bk))) heq
  simpa [add_assoc, zmod2_add_self, b] using this

private lemma card_goodHs_le (L : U14 →ₗ[ZMod 2] V7) (α : V7) :
    (goodHs L α).card ≤ 2 ^ 769 := by
  classical
  by_cases hinj : Set.InjOn (yOfK L) (nzK7 : Set K7)
  · let T : Finset K7 := nzK7.image (yOfK L)
    have hTcard : T.card = 127 := by
      rw [Finset.card_image_of_injOn hinj, card_nzK7]
    let pickB : ∀ y : K7, y ∈ T → K7 := fun y hy => Classical.choose (Finset.mem_image.mp hy)
    have hpick_mem : ∀ (y : K7) (hy : y ∈ T), pickB y hy ∈ nzK7 :=
      fun y hy => (Classical.choose_spec (Finset.mem_image.mp hy)).1
    have hpick_eq : ∀ (y : K7) (hy : y ∈ T), yOfK L (pickB y hy) = y :=
      fun y hy => (Classical.choose_spec (Finset.mem_image.mp hy)).2
    let slots : K7 → Finset K7 := fun y =>
      if hy : y ∈ T then
        Finset.univ.filter (fun w : K7 =>
          dot (gfEquiv.symm (pickB y hy)) (gfEquiv.symm w) = rhsOfK L α (pickB y hy))
      else Finset.univ
    have hsub : goodHs L α ⊆ Fintype.piFinset slots := by
      intro H hH
      rw [mem_goodHs_iff] at hH
      rw [Fintype.mem_piFinset]
      intro y
      dsimp [slots]
      split_ifs with hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hEq := hH (pickB y hy) (hpick_mem y hy)
        rwa [hpick_eq y hy] at hEq
      · exact Finset.mem_univ _
    have hcard_le : (goodHs L α).card ≤ (Fintype.piFinset slots).card := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hcard_le
    have hunionT : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
    have hsplit_prod :
        Finset.univ.prod (fun y : K7 => (slots y).card) =
          (T.prod (fun y => (slots y).card)) * ((Finset.univ \ T).prod (fun y => (slots y).card)) := by
      conv_lhs => rw [← hunionT]
      exact Finset.prod_union Finset.disjoint_sdiff
    have hprodT : T.prod (fun y => (slots y).card) = 64 ^ 127 := by
      have hcongr : T.prod (fun y => (slots y).card) = T.prod (fun _ => 64) := by
        refine Finset.prod_congr rfl (fun y hy => ?_)
        dsimp [slots]
        split_ifs
        have hbk_ne : pickB y hy ≠ 0 := (Finset.mem_erase.mp (hpick_mem y hy)).1
        have hb_ne : gfEquiv.symm (pickB y hy) ≠ 0 :=
          fun h0 => hbk_ne (by simpa using congrArg gfEquiv h0)
        exact card_filter_dot_eq_K7 (gfEquiv.symm (pickB y hy)) hb_ne _
      rw [hcongr, Finset.prod_const, hTcard]
    have hcompl_card : (Finset.univ \ T).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, hTcard]
      change Fintype.card K7 - 127 = 1
      rw [card_K7]
    have hprodC : (Finset.univ \ T).prod (fun y => (slots y).card) = 128 ^ 1 := by
      have hcongr : (Finset.univ \ T).prod (fun y => (slots y).card) =
          (Finset.univ \ T).prod (fun _ => 128) := by
        refine Finset.prod_congr rfl (fun y hy => ?_)
        have hnot : y ∉ T := (Finset.mem_sdiff.mp hy).2
        dsimp [slots]
        split_ifs
        exact card_K7
      rw [hcongr, Finset.prod_const, hcompl_card]
    rw [hsplit_prod, hprodT, hprodC] at hcard_le
    have hpow : 64 ^ 127 * 128 ^ 1 = 2 ^ 769 := by
      have h64 : (64 : ℕ) = 2 ^ 6 := by norm_num
      have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
      rw [h64, h128, ← pow_mul, pow_one, ← pow_add]
    exact hpow ▸ hcard_le
  · have hemp : goodHs L α = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro H hH
      apply hinj
      intro bk₁ hbk₁ bk₂ hbk₂ hy_eq
      by_contra hne
      have hbk₁0 : bk₁ ≠ 0 := (Finset.mem_erase.mp hbk₁).1
      have hbk₂0 : bk₂ ≠ 0 := (Finset.mem_erase.mp hbk₂).1
      let yk : K7 := yOfK L bk₁
      let bk₃ : K7 := bk₁ + bk₂
      have hbk₃0 : bk₃ ≠ 0 := by
        intro h0
        apply hne
        apply gfEquiv.symm.injective
        exact (pi_add_eq_zero_iff (gfEquiv.symm bk₁) (gfEquiv.symm bk₂)).mp (by
          simpa [bk₃, map_add] using congrArg gfEquiv.symm h0)
      have hbk₃ : bk₃ ∈ nzK7 := Finset.mem_erase.mpr ⟨hbk₃0, Finset.mem_univ _⟩
      have hm₁ : bk₁ * yk = gfEquiv (adjA L (gfEquiv.symm bk₁)) := by
        dsimp [yk, yOfK]
        exact mul_inv_cancel_left₀ hbk₁0 _
      have hm₂ : bk₂ * yk = gfEquiv (adjA L (gfEquiv.symm bk₂)) := by
        change bk₂ * yOfK L bk₁ = _
        rw [hy_eq]
        dsimp [yOfK]
        exact mul_inv_cancel_left₀ hbk₂0 _
      have hm₃ : bk₃ * yk = gfEquiv (adjA L (gfEquiv.symm bk₃)) := by
        dsimp [bk₃]
        rw [add_mul, hm₁, hm₂, map_add, adjA_add, map_add]
      have hy₃ : yOfK L bk₃ = yk := by
        dsimp [yOfK]
        rw [← hm₃, inv_mul_cancel_left₀ hbk₃0]
      rw [mem_goodHs_iff] at hH
      have eq₁ := hH bk₁ hbk₁
      have eq₂ := hH bk₂ hbk₂
      have eq₃ := hH bk₃ hbk₃
      dsimp [rhsOfK] at eq₁ eq₂ eq₃
      rw [← hy_eq] at eq₂
      rw [hy₃] at eq₃
      let b₁ := gfEquiv.symm bk₁
      let b₂ := gfEquiv.symm bk₂
      let b₃ := gfEquiv.symm bk₃
      let w := gfEquiv.symm (H yk)
      let y := gfEquiv.symm yk
      change dot b₁ w = 1 + dot b₁ α + dot (adjB L b₁) y at eq₁
      change dot b₂ w = 1 + dot b₂ α + dot (adjB L b₂) y at eq₂
      change dot b₃ w = 1 + dot b₃ α + dot (adjB L b₃) y at eq₃
      have hb₃_def : b₃ = b₁ + b₂ := by
        dsimp [b₁, b₂, b₃, bk₃]
        exact map_add gfEquiv.symm bk₁ bk₂
      have hsum_b : b₁ + b₂ + b₃ = 0 := by
        rw [hb₃_def, pi_add_self]
      have hlhs : dot b₁ w + dot b₂ w + dot b₃ w = 0 := by
        rw [← dot_add_left, ← dot_add_left, hsum_b, dot_zero_left]
      have hrhs : (1 + dot b₁ α + dot (adjB L b₁) y) +
          (1 + dot b₂ α + dot (adjB L b₂) y) +
          (1 + dot b₃ α + dot (adjB L b₃) y) = 1 := by
        have hα_sum : dot b₁ α + dot b₂ α + dot b₃ α = 0 := by
          rw [← dot_add_left, ← dot_add_left, hsum_b, dot_zero_left]
        have hB_sum : dot (adjB L b₁) y + dot (adjB L b₂) y + dot (adjB L b₃) y = 0 := by
          rw [← dot_add_left, ← dot_add_left, ← adjB_add, ← adjB_add, hsum_b, adjB_zero, dot_zero_left]
        calc
          (1 + dot b₁ α + dot (adjB L b₁) y) +
              (1 + dot b₂ α + dot (adjB L b₂) y) +
              (1 + dot b₃ α + dot (adjB L b₃) y)
            = (1 + 1 + 1) + (dot b₁ α + dot b₂ α + dot b₃ α) +
                (dot (adjB L b₁) y + dot (adjB L b₂) y + dot (adjB L b₃) y) := by ring
          _ = (1 + 1 + 1) + 0 + 0 := by rw [hα_sum, hB_sum]
          _ = 1 := by decide
      rw [eq₁, eq₂, eq₃, hrhs] at hlhs
      exact absurd hlhs (by decide)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private noncomputable def paramEquiv : ((Fin 14 → K7) × K7) ≃ ((Fin 14 → V7) × V7) :=
  Equiv.prodCongr (Equiv.piCongrRight (fun _ => gfEquiv.symm.toEquiv)) gfEquiv.symm.toEquiv

private theorem not_extremalLinearShiftQuestion : ¬ ExtremalLinearShiftQuestion := by
  classical
  intro hQ
  let P := (Fin 14 → K7) × K7
  have hcover : (Finset.univ : Finset (K7 → K7)) ⊆
      (Finset.univ : Finset P).biUnion (fun p =>
        goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2) := by
    intro H _
    obtain ⟨L, hMinus⟩ := (hQ 14 7 (mmF (toV7Map H)) (by decide) (by decide)
      (isVectorialBent_mmF (toV7Map H))).2
    obtain ⟨α, hmem⟩ := mem_goodHs_of_minus H L hMinus
    let M : Fin 14 → V7 := fun k => L (Pi.single k 1)
    rw [eq_linOfMat L] at hmem
    let p : P := paramEquiv.symm (M, α)
    have hp : paramEquiv p = (M, α) := paramEquiv.apply_symm_apply (M, α)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by simpa [hp] using hmem⟩
  have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
  have hcard_univ : (Finset.univ : Finset (K7 → K7)).card = 2 ^ 896 := by
    change Fintype.card (K7 → K7) = 2 ^ 896
    rw [Fintype.card_fun, card_K7]
    conv_lhs => arg 1; rw [h128]
    rw [← pow_mul]
  have hle₁ : 2 ^ 896 ≤ ((Finset.univ : Finset P).biUnion
      (fun p => goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2)).card := by
    rw [← hcard_univ]
    exact Finset.card_le_card hcover
  have hle₂ : ((Finset.univ : Finset P).biUnion
      (fun p => goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2)).card ≤
      (Finset.univ : Finset P).sum (fun p => (goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2).card) :=
    Finset.card_biUnion_le
  have hle₃ : (Finset.univ : Finset P).sum
      (fun p => (goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2).card) ≤
      (Finset.univ : Finset P).card * 2 ^ 769 := by
    calc
      (Finset.univ : Finset P).sum
          (fun p => (goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2).card)
        ≤ (Finset.univ : Finset P).sum (fun _ => 2 ^ 769) :=
          Finset.sum_le_sum (fun p _ => card_goodHs_le _ _)
      _ = (Finset.univ : Finset P).card * 2 ^ 769 := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcardP : (Finset.univ : Finset P).card = 2 ^ 105 := by
    change Fintype.card ((Fin 14 → K7) × K7) = 2 ^ 105
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_K7, h128, ← pow_mul, ← pow_add]
  have hle₄ : (Finset.univ : Finset P).card * 2 ^ 769 = 2 ^ 874 := by
    rw [hcardP, ← pow_add]
  have hbad : (2 : ℕ) ^ 896 ≤ 2 ^ 874 := by
    calc
      (2 : ℕ) ^ 896 ≤ ((Finset.univ : Finset P).biUnion
          (fun p => goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2)).card := hle₁
      _ ≤ (Finset.univ : Finset P).sum
          (fun p => (goodHs (linOfMat (paramEquiv p).1) (paramEquiv p).2).card) := hle₂
      _ ≤ (Finset.univ : Finset P).card * 2 ^ 769 := hle₃
      _ = 2 ^ 874 := hle₄
  have hlt874 : 874 < 896 := by decide
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right Nat.one_lt_two hlt874) hbad

end Lane1Proof

theorem Lane1_not_extremalLinearShiftQuestion : ¬ ExtremalLinearShiftQuestion :=
  not_extremalLinearShiftQuestion

end KolschPolujan2302

end
