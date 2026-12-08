# Linear shifts of vectorial bent functions cannot always reach the extremal value distribution of type $(-)$

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

In Section 7 (item 5) of their paper Value distributions of perfect nonlinear functions (Combinatorica 44(2), 2024; arXiv:2302.03121), K"olsch and Polujan ask whether to every vectorial Boolean bent function $F\colon \F_2^n \to \F_2^m$ ($m \ge 2$) one can add suitable linear functions to get both extremal value distributions, of types $(+)$ and $(-)$. In this note we show that this is not always possible. Indeed, we prove the existence of a vectorial bent function $F\colon \F_2^{14} \to \F_2^7$ such that $F + L$ is not of type $(-)$ for any $\F_2$-linear map $L\colon \F_2^{14} \to \F_2^7$. This is shown by a counting argument within the Maiorana–McFarland class. In addition to the self-contained proof below, the main theorem is machine-checked in Lean 4 using only standard axioms (archived at https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts).

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
