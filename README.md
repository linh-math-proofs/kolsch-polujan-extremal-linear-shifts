# Linear shifts of vectorial bent functions cannot always reach the extremal value distribution of type (-)

[![Palomar Verified (PALOMAR-2026-12-19-000248)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000248](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24963002](https://doi.org/10.5281/zenodo.24963002)  
**Source Problem:** [arXiv:2302.03121](https://arxiv.org/abs/2302.03121)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](proof-overview.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts/raw/main/proof-overview.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts/raw/main/NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24963002)

In Section 7 (item 5) of their paper Value Distributions of Perfect Nonlinear Functions (Combinatorica 44(2), 2024; arXiv:2302.03121), Kölsch and Polujan ask whether to every vectorial Boolean bent function F : F_2^n -> F_2^m (m >= 2) one can add suitable linear functions to get both extremal value distributions, of types (+) and (-). In this note we show that this is not always possible. Indeed, we prove the existence of a vectorial bent function F : F_2^14 -> F_2^7 such that F + L is not of type (-) for any F_2-linear map L : F_2^14 -> F_2^7. This is shown by a counting argument within the Maiorana-McFarland class. In addition to the self-contained proof, the main theorem is machine-checked in Lean 4 using only standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 4 Lean modules (1,013 lines total), including the 132-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (132 lines, SHA-256 `0afe308cb50a2e01…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `KolschPolujan2302.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `KolschPolujan2302.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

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

**Scope:** Proves ¬ ExtremalLinearShiftQuestion (with answer := false), i.e., there exists a vectorial Boolean bent function F : F_2^14 -> F_2^7 such that F + L does not have extremal value distribution of type (-) for any F_2-linear map L : F_2^14 -> F_2^7. Checked using only standard Lean axioms (propext, Classical.choice, Quot.sound).

**Mechanization boundary:** The entire proof in NOTE.pdf (Theorem 1 and Lemmas 1-3 at (n, m) = (14, 7)) is fully mechanized in Lean 4 using only standard axioms: Solution.lean exports answer := false and main_target from Lane1Disproof.lean over Defs.lean. Additional independent formalization modules (Lane2Disproof.lean, Lane3PositiveM2.lean, Lane4Disproof.lean, Lane4GF7.lean) are also included in the repository.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-19-000248`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=4 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `0afe308cb50a2e01…`, `Defs.lean` `c89522363653781c…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts
cd kolsch-polujan-extremal-linear-shifts
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms KolschPolujan2302.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) / [`SKETCH.tex`](SKETCH.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Lane1Disproof.lean`](Lane1Disproof.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_kolsch_polujan_extremal_linear_shifts,
  author       = {Linh V. H. Le},
  title        = {Linear shifts of vectorial bent functions cannot always reach the extremal value distribution of type (-)},
  year         = {2026},
  doi          = {10.5281/zenodo.24963002},
  url          = {https://doi.org/10.5281/zenodo.24963002}
}
```
