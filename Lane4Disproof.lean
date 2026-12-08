module

public import Defs
public import Lane4GF7
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

namespace KolschPolujan2302

/-! ### Step 1: Walsh transform at `0` of any `(14, 7)` Type `(-)` function -/

lemma walsh_zero_of_almostBalancedMinus_14_7 (H : W14 → V7) (hH : IsAlmostBalancedMinus H) :
    ∃ α : V7, ∀ b : V7, b ≠ 0 →
      walsh (fun z => dot b (H z)) 0 = -(128 : ℤ) * chi (dot b α) := by
  rcases hH with ⟨k, hk14, _, α, hα, hβ⟩
  have hk : k = 7 := by omega
  subst hk
  norm_num at hα hβ
  refine ⟨α, fun b hb => ?_⟩
  have h0 : walsh (fun z => dot b (H z)) 0 = Finset.univ.sum (fun z : W14 => chi (dot b (H z))) := by
    unfold walsh
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [dot_zero_left, sub_zero]
    rfl
  rw [h0]
  have hfib : Finset.univ.sum (fun z : W14 => chi (dot b (H z))) =
      Finset.univ.sum (fun β : V7 => (fiberCard H β : ℤ) * chi (dot b β)) := by
    calc
      Finset.univ.sum (fun z : W14 => chi (dot b (H z)))
        = Finset.univ.sum (fun z : W14 => Finset.univ.sum (fun β : V7 => if H z = β then chi (dot b β) else 0)) := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          simp
      _ = Finset.univ.sum (fun β : V7 => Finset.univ.sum (fun z : W14 => if H z = β then chi (dot b β) else 0)) := by
          rw [Finset.sum_comm]
      _ = Finset.univ.sum (fun β : V7 => (fiberCard H β : ℤ) * chi (dot b β)) := by
          refine Finset.sum_congr rfl (fun β _ => ?_)
          rw [← Finset.sum_filter]
          simp [fiberCard]
  rw [hfib]
  have hterm : ∀ β : V7,
      (fiberCard H β : ℤ) * chi (dot b β) =
        (129 : ℤ) * chi (dot b β) - (if β = α then (128 : ℤ) * chi (dot b α) else 0) := by
    intro β
    by_cases hβα : β = α
    · subst hβα
      rw [hα]
      simp
      ring
    · rw [hβ β hβα]
      simp [hβα]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_chi_dot_V7]
  simp [hb]

/-! ### Step 2: Transpose matrices `(matA L, matB L)` and dual equation on `mm7 G + L` -/

def evalMat (M : Fin 7 → V7) (b : V7) : V7 :=
  fun i => dot b (M i)

lemma evalMat_add (M : Fin 7 → V7) (b₁ b₂ : V7) :
    evalMat M (b₁ + b₂) = evalMat M b₁ + evalMat M b₂ := by
  funext i
  exact dot_add_left b₁ b₂ (M i)

def matA (L : W14 →ₗ[ZMod 2] V7) : Fin 7 → V7 :=
  fun i => L (pair7 (Pi.single i 1) 0)

def matB (L : W14 →ₗ[ZMod 2] V7) : Fin 7 → V7 :=
  fun i => L (pair7 0 (Pi.single i 1))

lemma pair7_eq_sum_basis (x y : V7) :
    pair7 x y =
      Finset.univ.sum (fun i : Fin 7 => x i • pair7 (Pi.single i 1) 0) +
      Finset.univ.sum (fun i : Fin 7 => y i • pair7 0 (Pi.single i 1)) := by
  have hx : pair7 x 0 = Finset.univ.sum (fun i : Fin 7 => x i • pair7 (Pi.single i 1) 0) := by
    conv_lhs => rw [pi_eq_sum_univ x]
    funext k
    by_cases hk : k.val < 7 <;> simp [pair7, hk]
  have hy : pair7 0 y = Finset.univ.sum (fun i : Fin 7 => y i • pair7 0 (Pi.single i 1)) := by
    conv_lhs => rw [pi_eq_sum_univ y]
    funext k
    by_cases hk : k.val < 7 <;> simp [pair7, hk]
  calc
    pair7 x y = pair7 (x + 0) (0 + y) := by simp
    _ = pair7 x 0 + pair7 0 y := pair7_add x 0 0 y
    _ = _ := by rw [hx, hy]

lemma dot_linear_eq_evalMat (L : W14 →ₗ[ZMod 2] V7) (b : V7) (z : W14) :
    dot b (L z) = dot (pair7 (evalMat (matA L) b) (evalMat (matB L) b)) z := by
  conv_lhs => rw [← pair7_fst7_snd7 z, pair7_eq_sum_basis (fst7 z) (snd7 z)]
  rw [map_add, map_sum, map_sum]
  have hL1 : dot b (Finset.univ.sum (fun i : Fin 7 => L (fst7 z i • pair7 (Pi.single i 1) 0))) =
      dot (evalMat (matA L) b) (fst7 z) := by
    unfold dot evalMat matA
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      Finset.univ.sum (fun j : Fin 7 => b j * Finset.univ.sum (fun i : Fin 7 => fst7 z i * L (pair7 (Pi.single i 1) 0) j))
        = Finset.univ.sum (fun j : Fin 7 => Finset.univ.sum (fun i : Fin 7 => b j * (fst7 z i * L (pair7 (Pi.single i 1) 0) j))) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
      _ = Finset.univ.sum (fun i : Fin 7 => Finset.univ.sum (fun j : Fin 7 => (b j * L (pair7 (Pi.single i 1) 0) j) * fst7 z i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = Finset.univ.sum (fun i : Fin 7 => (Finset.univ.sum (fun j : Fin 7 => b j * L (pair7 (Pi.single i 1) 0) j)) * fst7 z i) := by
          refine Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
  have hL2 : dot b (Finset.univ.sum (fun i : Fin 7 => L (snd7 z i • pair7 0 (Pi.single i 1)))) =
      dot (evalMat (matB L) b) (snd7 z) := by
    unfold dot evalMat matB
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      Finset.univ.sum (fun j : Fin 7 => b j * Finset.univ.sum (fun i : Fin 7 => snd7 z i * L (pair7 0 (Pi.single i 1)) j))
        = Finset.univ.sum (fun j : Fin 7 => Finset.univ.sum (fun i : Fin 7 => b j * (snd7 z i * L (pair7 0 (Pi.single i 1)) j))) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
      _ = Finset.univ.sum (fun i : Fin 7 => Finset.univ.sum (fun j : Fin 7 => (b j * L (pair7 0 (Pi.single i 1)) j) * snd7 z i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = Finset.univ.sum (fun i : Fin 7 => (Finset.univ.sum (fun j : Fin 7 => b j * L (pair7 0 (Pi.single i 1)) j)) * snd7 z i) := by
          refine Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
  rw [dot_add_right, hL1, hL2]
  conv_rhs => rw [← pair7_fst7_snd7 z]
  rw [dot_pair7]

noncomputable def phi7 (M_A : Fin 7 → V7) (b : V7) : V7 :=
  div7 b (evalMat M_A b)

def SatisfiesIdx (M_A M_B : Fin 7 → V7) (α : V7) (G : V7 → V7) : Prop :=
  ∀ b : V7, b ≠ 0 →
    dot b (G (phi7 M_A b)) = 1 + dot b α + dot (evalMat M_B b) (phi7 M_A b)

lemma satisfiesIdx_of_minus (G : V7 → V7) (L : W14 →ₗ[ZMod 2] V7)
    (hMinus : IsAlmostBalancedMinus (fun z => mm7 G z + L z)) :
    ∃ α : V7, SatisfiesIdx (matA L) (matB L) α G := by
  rcases walsh_zero_of_almostBalancedMinus_14_7 (fun z => mm7 G z + L z) hMinus with ⟨α, hα⟩
  refine ⟨α, fun b hb => ?_⟩
  have hw1 := hα b hb
  have hw2 : walsh (fun z => dot b (mm7 G z + L z)) 0 =
      walsh (fun z => dot b (mm7 G z)) (pair7 (evalMat (matA L) b) (evalMat (matB L) b)) := by
    unfold walsh
    refine Finset.sum_congr rfl (fun z _ => ?_)
    dsimp only []
    rw [dot_zero_left, sub_zero, dot_add_right, dot_linear_eq_evalMat, ← zmod2_sub_eq_add]
  rw [hw2, walsh_mm7 G hb] at hw1
  have hchi : chi (dot b (G (phi7 (matA L) b)) + dot (evalMat (matB L) b) (phi7 (matA L) b)) =
      - chi (dot b α) := by
    dsimp [phi7]
    linarith
  have heq := (chi_eq_neg_iff _ _).mp hchi
  have hadd :
      (dot b (G (phi7 (matA L) b)) + dot (evalMat (matB L) b) (phi7 (matA L) b)) +
        dot (evalMat (matB L) b) (phi7 (matA L) b) =
      (dot b α + 1) + dot (evalMat (matB L) b) (phi7 (matA L) b) :=
    congrArg (· + dot (evalMat (matB L) b) (phi7 (matA L) b)) heq
  rw [add_assoc, zmod2_add_self, add_zero] at hadd
  rw [hadd]
  ring

/-! ### Step 3: Non-collision (`InjOn`) and `2^769` fiber-product box per `(M_A, M_B, α)` -/

lemma phi7_injOn_of_satisfiesIdx {M_A M_B : Fin 7 → V7} {α : V7} {G : V7 → V7}
    (hG : SatisfiesIdx M_A M_B α G) :
    Set.InjOn (phi7 M_A) (Finset.univ.erase (0 : V7) : Set V7) := by
  intro b₁ hb₁s b₂ hb₂s hphi
  have hb₁ : b₁ ≠ 0 := (Finset.mem_erase.mp hb₁s).1
  have hb₂ : b₂ ≠ 0 := (Finset.mem_erase.mp hb₂s).1
  by_contra hne
  have hb₁₂ : b₁ + b₂ ≠ 0 := by
    intro hsum
    apply hne
    have h2 : (b₁ + b₂) + b₂ = 0 + b₂ := congrArg (· + b₂) hsum
    rw [add_assoc, vec_add_self b₂, add_zero, zero_add] at h2
    exact h2
  let y : V7 := phi7 M_A b₁
  have hy₁ : mul7 b₁ y = evalMat M_A b₁ := (eq_div7_iff hb₁).mp rfl
  have hy₂ : mul7 b₂ y = evalMat M_A b₂ := (eq_div7_iff hb₂).mp hphi
  have hy₁₂_mul : mul7 (b₁ + b₂) y = evalMat M_A (b₁ + b₂) := by
    rw [add_mul7, evalMat_add, hy₁, hy₂]
  have hy₁₂ : y = phi7 M_A (b₁ + b₂) := (eq_div7_iff hb₁₂).mpr hy₁₂_mul
  have e₁ := hG b₁ hb₁
  have e₂ := hG b₂ hb₂
  have e₃ := hG (b₁ + b₂) hb₁₂
  change dot b₁ (G y) = 1 + dot b₁ α + dot (evalMat M_B b₁) y at e₁
  rw [← hphi] at e₂
  change dot b₂ (G y) = 1 + dot b₂ α + dot (evalMat M_B b₂) y at e₂
  rw [← hy₁₂] at e₃
  rw [dot_add_left, dot_add_left, evalMat_add, dot_add_left, e₁, e₂] at e₃
  have hcancel :
      ((1 : ZMod 2) + dot b₁ α + dot (evalMat M_B b₁) y) +
        (1 + dot b₂ α + dot (evalMat M_B b₂) y) =
      (1 + (dot b₁ α + dot b₂ α) + (dot (evalMat M_B b₁) y + dot (evalMat M_B b₂) y)) + 1 := by
    ring
  rw [hcancel] at e₃
  have h10 : (1 : ZMod 2) = 0 := add_left_cancel (e₃.trans (add_zero _).symm)
  exact absurd h10 (by decide)

private lemma zmod2_ne_iff_add_one : ∀ x r : ZMod 2, x ≠ r ↔ x = r + 1 := by
  decide

lemma card_hyperplane_V7 {b : V7} (hb : b ≠ 0) (r : ZMod 2) :
    (Finset.univ.filter (fun z : V7 => dot b z = r)).card = 64 := by
  have hex : ∃ i : Fin 7, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  rcases hex with ⟨i, hi⟩
  have hbi : b i = 1 := by
    rcases zmod2_eq_zero_or_one (b i) with h0 | h1
    · exact absurd h0 hi
    · exact h1
  let S₀ := Finset.univ.filter (fun z : V7 => dot b z = r)
  let S₁ := Finset.univ.filter (fun z : V7 => ¬ dot b z = r)
  have hsum : S₀.card + S₁.card = 128 := by
    rw [Finset.card_filter_add_card_filter_not]
    exact card_V7
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun z _ => z + Pi.single i 1) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hd : dot b (z + Pi.single i 1) = r + 1 := by
        rw [dot_add_right, dot_comm_v b (Pi.single i 1), dot_single_left, hbi, hz.2]
      exact (zmod2_ne_iff_add_one _ _).mpr hd
    · intro z₁ _ z₂ _ heq
      have h2 : (z₁ + Pi.single i 1) + Pi.single i 1 = (z₂ + Pi.single i 1) + Pi.single i 1 :=
        congrArg (· + Pi.single i 1) heq
      simpa [add_assoc, vec_add_self] using h2
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hwr : dot b w = r + 1 := (zmod2_ne_iff_add_one _ _).mp hw.2
      refine ⟨w + Pi.single i 1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [dot_add_right, dot_comm_v b (Pi.single i 1), dot_single_left, hbi, hwr,
          add_assoc, zmod2_add_self, add_zero]
      · simp [add_assoc, vec_add_self]
  change S₀.card = 64
  omega

noncomputable def boxSlice (M_A M_B : Fin 7 → V7) (α : V7) (y : V7) : Finset V7 :=
  let U : Finset V7 := Finset.univ.erase (0 : V7)
  if hy : @Exists V7 (fun b => b ∈ U ∧ phi7 M_A b = y) then
    let b := Classical.choose hy
    Finset.univ.filter (fun z : V7 => dot b z = 1 + dot b α + dot (evalMat M_B b) y)
  else
    Finset.univ

noncomputable def boxSet (M_A M_B : Fin 7 → V7) (α : V7) : Finset (V7 → V7) :=
  if _hinj : Set.InjOn (phi7 M_A) (Finset.univ.erase (0 : V7) : Set V7) then
    Fintype.piFinset (boxSlice M_A M_B α)
  else
    ∅

lemma mem_boxSet_of_satisfiesIdx {M_A M_B : Fin 7 → V7} {α : V7} {G : V7 → V7}
    (hsat : SatisfiesIdx M_A M_B α G) :
    G ∈ boxSet M_A M_B α := by
  have hinj : Set.InjOn (phi7 M_A) (Finset.univ.erase (0 : V7) : Set V7) :=
    phi7_injOn_of_satisfiesIdx hsat
  unfold boxSet
  rw [dite_eq_left_of_eq_true (eq_true hinj), Fintype.mem_piFinset]
  intro y
  unfold boxSlice
  dsimp only []
  by_cases hy : ∃ b ∈ Finset.univ.erase (0 : V7), phi7 M_A b = y
  · rw [dite_eq_left_of_eq_true (eq_true hy)]
    let b := Classical.choose hy
    have hb_spec := Classical.choose_spec hy
    have hb_ne : b ≠ 0 := (Finset.mem_erase.mp hb_spec.1).1
    have hb_phi : phi7 M_A b = y := hb_spec.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq := hsat b hb_ne
    rwa [hb_phi] at heq
  · rw [dite_eq_right_of_eq_false (eq_false hy)]
    exact Finset.mem_univ _

lemma card_boxSet_le (M_A M_B : Fin 7 → V7) (α : V7) :
    (boxSet M_A M_B α).card ≤ 2 ^ 769 := by
  unfold boxSet
  by_cases hinj : Set.InjOn (phi7 M_A) (Finset.univ.erase (0 : V7) : Set V7)
  · rw [dite_eq_left_of_eq_true (eq_true hinj)]
    let U : Finset V7 := Finset.univ.erase (0 : V7)
    let Img : Finset V7 := U.image (phi7 M_A)
    have hU_card : U.card = 127 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V7]
    have hImg_card : Img.card = 127 := by
      rw [Finset.card_image_of_injOn hinj, hU_card]
    have hbox_in : ∀ y ∈ Img, (boxSlice M_A M_B α y).card = 2 ^ 6 := by
      intro y hyImg
      have hy : ∃ b ∈ U, phi7 M_A b = y := Finset.mem_image.mp hyImg
      unfold boxSlice
      dsimp only []
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      have hb_ne : (Classical.choose hy) ≠ 0 :=
        (Finset.mem_erase.mp (Classical.choose_spec hy).1).1
      exact card_hyperplane_V7 hb_ne _
    have hbox_out : ∀ y ∈ Finset.univ \ Img, (boxSlice M_A M_B α y).card = 2 ^ 7 := by
      intro y hyOut
      have hyNot : y ∉ Img := (Finset.mem_sdiff.mp hyOut).2
      have hy : ¬ (∃ b ∈ U, phi7 M_A b = y) := fun h => hyNot (Finset.mem_image.mpr h)
      unfold boxSlice
      dsimp only []
      rw [dite_eq_right_of_eq_false (eq_false hy), Finset.card_univ, card_V7]
      norm_num
    have hsdiff_card : (Finset.univ \ Img).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_V7, hImg_card]
    have hpi_card : (Fintype.piFinset (boxSlice M_A M_B α)).card = 2 ^ 769 := by
      rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ Img)]
      have hp1 : (Finset.univ \ Img).prod (fun y => (boxSlice M_A M_B α y).card) =
          (2 ^ 7) ^ (Finset.univ \ Img).card := by
        rw [Finset.prod_congr rfl hbox_out, Finset.prod_const]
      have hp2 : Img.prod (fun y => (boxSlice M_A M_B α y).card) = (2 ^ 6) ^ Img.card := by
        rw [Finset.prod_congr rfl hbox_in, Finset.prod_const]
      rw [hp1, hp2, hsdiff_card, hImg_card, pow_one, ← pow_mul, ← pow_add]
    exact le_of_eq hpi_card
  · rw [dite_eq_right_of_eq_false (eq_false hinj), Finset.card_empty]
    exact Nat.zero_le _

end KolschPolujan2302

end
