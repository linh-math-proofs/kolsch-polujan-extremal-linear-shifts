module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace KolschPolujan2302

/-- Standard inner product `⟨x, y⟩ = ∑ i, x_i * y_i` over `𝔽₂ⁿ = Fin n → ZMod 2`
(`arXiv:2302.03121v2`, Section 1, p. 3). -/
def dot {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 :=
  Finset.univ.sum (fun i : Fin n => x i * y i)

/-- Boolean Walsh transform `W_f(a) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{f(x) - ⟨a, x⟩}` valued in `ℤ`
(`arXiv:2302.03121v2`, Section 1, p. 3). -/
def walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) : ℤ :=
  Finset.univ.sum (fun x : Fin n → ZMod 2 => if f x - dot a x = 0 then (1 : ℤ) else -1)

/-- A Boolean function `f : 𝔽₂ⁿ → 𝔽₂` (`n ≥ 1`) is bent if `|W_f(a)| = 2^{n/2}`, i.e., `W_f(a)² = 2ⁿ`,
for every `a ∈ 𝔽₂ⁿ` (`arXiv:2302.03121v2`, Definition 1.1, p. 3). -/
def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  1 ≤ n ∧ ∀ a : Fin n → ZMod 2, (walsh f a) ^ 2 = (2 : ℤ) ^ n

/-- A function `F : 𝔽₂ⁿ → 𝔽₂ᵐ` (`n, m ≥ 1`) is a vectorial Boolean bent function if for every nonzero
`b ∈ 𝔽₂ᵐ \ {0}`, the component function `x ↦ ⟨b, F(x)⟩` is bent
(`arXiv:2302.03121v2`, Definition 1.2, p. 4). -/
def IsVectorialBent {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ ∀ b : Fin m → ZMod 2, b ≠ 0 → IsBent (fun x => dot b (F x))

/-- Cardinality `|F⁻¹(y)|` of the preimage fiber of `y ∈ 𝔽₂ᵐ` under `F : 𝔽₂ⁿ → 𝔽₂ᵐ`. -/
def fiberCard {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (y : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → ZMod 2 => F x = y)).card

/-- `F : 𝔽₂ⁿ → 𝔽₂ᵐ` has extremal (almost balanced) value distribution of type `(-)` if `n = 2k`
with `m ≤ k` and there exists `α ∈ 𝔽₂ᵐ` with `|F⁻¹(α)| = 2^{2k-m} - 2^k + 2^{k-m}` while
`|F⁻¹(β)| = 2^{2k-m} + 2^{k-m}` for every `β ≠ α`
(`arXiv:2302.03121v2`, Theorem 2.5 & Definition 3.1, pp. 6–8). -/
def IsAlmostBalancedMinus {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∃ k : ℕ, n = 2 * k ∧ m ≤ k ∧
    ∃ α : Fin m → ZMod 2,
      (fiberCard F α : ℤ) = (2 : ℤ) ^ (2 * k - m) - (2 : ℤ) ^ k + (2 : ℤ) ^ (k - m) ∧
      ∀ β : Fin m → ZMod 2, β ≠ α →
        (fiberCard F β : ℤ) = (2 : ℤ) ^ (2 * k - m) + (2 : ℤ) ^ (k - m)

/-- `F : 𝔽₂ⁿ → 𝔽₂ᵐ` has extremal (almost balanced) value distribution of type `(+)` if `n = 2k`
with `m ≤ k` and there exists `α ∈ 𝔽₂ᵐ` with `|F⁻¹(α)| = 2^{2k-m} + 2^k - 2^{k-m}` while
`|F⁻¹(β)| = 2^{2k-m} - 2^{k-m}` for every `β ≠ α`
(`arXiv:2302.03121v2`, Theorem 2.5 & Definition 3.1, pp. 6–8). -/
def IsAlmostBalancedPlus {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∃ k : ℕ, n = 2 * k ∧ m ≤ k ∧
    ∃ α : Fin m → ZMod 2,
      (fiberCard F α : ℤ) = (2 : ℤ) ^ (2 * k - m) + (2 : ℤ) ^ k - (2 : ℤ) ^ (k - m) ∧
      ∀ β : Fin m → ZMod 2, β ≠ α →
        (fiberCard F β : ℤ) = (2 : ℤ) ^ (2 * k - m) - (2 : ℤ) ^ (k - m)

/-- Concrete `(4, 2)` Maiorana–McFarland multiplication map `F(x, y) = x · y` on `𝔽₄ × 𝔽₄ → 𝔽₄`
in basis `{1, ω}` (`ω² = ω + 1`), used for non-vacuity sanity checks. -/
def toyMM42 (x : Fin 4 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun j =>
    if j.val = 0 then x 0 * x 2 + x 1 * x 3
    else x 0 * x 3 + x 1 * (x 2 + x 3)

/-- Open problem of Kölsch and Polujan (*Combinatorica* 44(2), 231–268, 2024;
`arXiv:2302.03121v2`, Section 7, Item 5, p. 26): for every vectorial Boolean bent function
`F : 𝔽₂ⁿ → 𝔽₂ᵐ` (`n ≥ 1`, `m ≥ 2`), can one add suitable `𝔽₂`-linear functions
`L₊, L₋ : 𝔽₂ⁿ →ₗ[𝔽₂] 𝔽₂ᵐ` so that `F + L₊` has extremal value distribution of type `(+)` and
`F + L₋` has extremal value distribution of type `(-)`? -/
def ExtremalLinearShiftQuestion : Prop :=
  ∀ (n m : ℕ) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)),
    1 ≤ n →
    2 ≤ m →
    IsVectorialBent F →
    (∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
      IsAlmostBalancedPlus (fun x => F x + L x)) ∧
    (∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
      IsAlmostBalancedMinus (fun x => F x + L x))

/-- Sanity anchor 1 (Section 3.1 / Theorem 5.3, pp. 9, 18): the `(4, 2)` Maiorana–McFarland map
`toyMM42 : 𝔽₂⁴ → 𝔽₂²` is vectorial bent and has extremal value distribution of type `(+)`. -/
theorem sanity_toyMM42_bent_and_plus :
    IsVectorialBent toyMM42 ∧ IsAlmostBalancedPlus toyMM42 := by
  sorry

/-- Sanity anchor 2 (Theorem 5.3 & Section 7 Item 5 at `(n, m) = (4, 2)`, pp. 18, 26): adding an
explicit `𝔽₂`-linear map `L : 𝔽₂⁴ →ₗ[𝔽₂] 𝔽₂²` to `toyMM42` produces extremal value distribution
of type `(-)`. -/
theorem sanity_toyMM42_reaches_minus :
    ∃ L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2),
      IsAlmostBalancedMinus (fun x => toyMM42 x + L x) := by
  sorry

/-- Sanity anchor 3 (Definition 3.1 & Theorem 2.5, pp. 6–8): for every `m ≥ 2` and every `n`, the
type `(+)` and type `(-)` extremal value distributions are strictly disjoint, so no `F : 𝔽₂ⁿ → 𝔽₂ᵐ`
can simultaneously have both without a nonzero linear perturbation. -/
theorem sanity_plus_minus_disjoint (n m : ℕ) (hm : 2 ≤ m)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    ¬ (IsAlmostBalancedPlus F ∧ IsAlmostBalancedMinus F) := by
  sorry

/-- Sanity anchor 4 (Remark 2.6(1), p. 7): in the single-output Boolean case `m = 1`, for every
`k ≥ 1`, every bent function `F : 𝔽₂^{2k} → 𝔽₂¹` already satisfies both `IsAlmostBalancedPlus`
and `IsAlmostBalancedMinus` simultaneously (the two 2-element fiber multisets coincide). -/
theorem sanity_m1_all_bent_both (k : ℕ) (hk : 1 ≤ k)
    (F : (Fin (2 * k) → ZMod 2) → (Fin 1 → ZMod 2)) (hF : IsVectorialBent F) :
    IsAlmostBalancedPlus F ∧ IsAlmostBalancedMinus F := by
  sorry

/-- Sanity anchor 5 (Section 1.2 & Theorem 4.6, pp. 3, 15): no degenerate `n = 0` or odd-`n`
mapping can satisfy `IsVectorialBent`; every vectorial Boolean bent `F : 𝔽₂ⁿ → 𝔽₂ᵐ` satisfies
`2 ≤ n` and `Even n`. -/
theorem sanity_vectorial_bent_even_dim_ge_two (n m : ℕ)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (hF : IsVectorialBent F) :
    2 ≤ n ∧ Even n := by
  sorry

/-- Open truth value of `ExtremalLinearShiftQuestion`. -/
def answer : Bool := sorry

/-- Main target theorem: settles `ExtremalLinearShiftQuestion` affirmatively or negatively
according to `answer`. -/
theorem main_target :
    if answer then ExtremalLinearShiftQuestion
    else ¬ ExtremalLinearShiftQuestion := by
  sorry

end KolschPolujan2302

end
