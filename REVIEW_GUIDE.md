# Review guide: Linear shifts of vectorial bent functions cannot always reach the extremal value distribution of type (-)

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000248](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24963002](https://doi.org/10.5281/zenodo.24963002)
- **Source problem:** [arXiv:2302.03121](https://arxiv.org/abs/2302.03121)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 132 | `0afe308cb50a2e017f4bc3208f3344207c953c7718cc67cd93dc9bc7e8bf05a0` |
| [`Defs.lean`](Defs.lean) | 84 | `c89522363653781c6ba87b75fcb0ded5200fe1454e68833d1385cfb5c8db42b5` |
| [`comparator.json`](comparator.json) | 15 | `f18cd5a02062a408f99eff8da79c66fb0bb33b7705c3e5c42049854715ebbcfb` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `KolschPolujan2302.main_target`
- **Exported answer/definition(s):** `KolschPolujan2302.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `KolschPolujan2302.dot` | Standard inner product <x, y> = sum_i x_i y_i on F_2^n |
| `KolschPolujan2302.walsh` | Boolean Walsh transform W_f(a) = sum_{x in F_2^n} (-1)^{f(x) - <a, x>} |
| `KolschPolujan2302.IsBent` | Boolean bent function (n >= 1 and W_f(a)^2 = 2^n for all a) |
| `KolschPolujan2302.IsVectorialBent` | Vectorial Boolean bent function F : F_2^n -> F_2^m (every nonzero component <b, F> is bent) |
| `KolschPolujan2302.fiberCard` | Preimage fiber cardinality |F^{-1}(y)| |
| `KolschPolujan2302.IsAlmostBalancedMinus` | Extremal (almost balanced) value distribution of type (-) |
| `KolschPolujan2302.IsAlmostBalancedPlus` | Extremal (almost balanced) value distribution of type (+) |
| `KolschPolujan2302.ExtremalLinearShiftQuestion` | Kölsch-Polujan Section 7, item 5 open problem (n >= 1, m >= 2) |
| `KolschPolujan2302.Lane1_not_extremalLinearShiftQuestion` | Theorem 1: Maiorana-McFarland counting disproof at (n, m) = (14, 7) (2^105 * 2^769 = 2^874 < 2^896) |
| `KolschPolujan2302.main_target` | Main verified theorem settling ExtremalLinearShiftQuestion negatively (answer := false) |

- **Formalized scope:** Proves ¬ ExtremalLinearShiftQuestion (with answer := false), i.e., there exists a vectorial Boolean bent function F : F_2^14 -> F_2^7 such that F + L does not have extremal value distribution of type (-) for any F_2-linear map L : F_2^14 -> F_2^7. Checked using only standard Lean axioms (propext, Classical.choice, Quot.sound).
- **Mechanization boundary:** The entire proof in NOTE.pdf (Theorem 1 and Lemmas 1-3 at (n, m) = (14, 7)) is fully mechanized in Lean 4 using only standard axioms: Solution.lean exports answer := false and main_target from Lane1Disproof.lean over Defs.lean. Additional independent formalization modules (Lane2Disproof.lean, Lane3PositiveM2.lean, Lane4Disproof.lean, Lane4GF7.lean) are also included in the repository.
- **Statement divergences from source paper:** None; Challenge.lean formalizes verbatim Section 7, item 5 of Kölsch and Polujan (Combinatorica 44(2), 2024; arXiv:2302.03121v2).

## 3. Proof architecture and module map

Defs.lean defines the inner product, Walsh transform, bent and vectorial bent functions, fiber cardinalities, extremal value distributions of types (+) and (-), and ExtremalLinearShiftQuestion (matching Challenge.lean). Lane1Disproof.lean transports GF(2^7) field multiplication onto F_2^7, constructs the Maiorana-McFarland family F_G(x, y) = F_0(x, y) + G(y), proves every F_G is vectorial bent (Lemma 1), derives the dual affine hyperplane constraints from type (-) (Lemma 2), rules out collisions via the characteristic-2 three-term sum b_1 + b_2 + b_3 = 0 (Lemma 3), and concludes by counting 2^105 * 2^769 = 2^874 < 2^896. Solution.lean assembles answer := false and main_target.

Total Lean source: **4 modules** (**1,013 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 132 | `dot` (L15), `walsh` (L20), `IsBent` (L25), `IsVectorialBent` (L31), `fiberCard` (L35), `IsAlmostBalancedMinus` (L42), +10 more |
| [`Defs.lean`](Defs.lean) | 84 | `dot` (L15), `walsh` (L20), `IsBent` (L25), `IsVectorialBent` (L31), `fiberCard` (L35), `IsAlmostBalancedMinus` (L42), +3 more |
| [`Lane1Disproof.lean`](Lane1Disproof.lean) | 777 | `Lane1_not_extremalLinearShiftQuestion` (L772) |
| [`Solution.lean`](Solution.lean) | 20 | `answer` (L10), `main_target` (L12) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=4 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-19-000248`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms KolschPolujan2302.main_target'
```
