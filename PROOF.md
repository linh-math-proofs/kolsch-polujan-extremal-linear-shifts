# Linear shifts of vectorial bent functions cannot always reach the extremal value distribution of type (-)

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts>
- **Source problem:** arXiv:2302.03121
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24963002>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000248](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

In Section~7 (item~5) of their paper *Value distributions of perfect nonlinear functions* (*Combinatorica* 44(2), 2024; `arXiv:2302.03121`), K\"olsch and Polujan ask whether to every vectorial Boolean bent function $F\colon \F_2^n \to \F_2^m$ ($m \ge 2$) one can add suitable linear functions to get both extremal value distributions, of types $(+)$ and $(-)$. In this note we show that this is not always possible. Indeed, we prove the existence of a vectorial bent function $F\colon \F_2^{14} \to \F_2^7$ such that $F + L$ is not of type $(-)$ for any $\F_2$-linear map $L\colon \F_2^{14} \to \F_2^7$. This is shown by a counting argument within the Maiorana--McFarland class. In addition to the self-contained proof below, the main theorem is machine-checked in Lean~4 using only standard axioms (archived at <https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts>).

## Statement

For $x, y \in \F_2^d$ let $\ip{x}{y} = \sum_{i=1}^d x_i y_i$, and write $\sgn(t) = (-1)^t$ for $t \in \F_2$. The Walsh transform of $f\colon \F_2^n \to \F_2$ is $W_f(a) = \sum_{x \in \F_2^n} \sgn\bigl(f(x) + \ip{a}{x}\bigr)$, and $f$ is *bent* if $W_f(a)^2 = 2^n$ for all $a$. A map $F\colon \F_2^n \to \F_2^m$ is *vectorial bent* if every component $F_b = \ip{b}{F(\cdot)}$, $b \ne 0$, is bent. For $n = 2k$ and $m \le k$, following~\cite{KP24}, $F$ has *type $(-)$* if for some $\alpha \in \F_2^m$
\[
  |F^{-1}(\alpha)| = 2^{2k-m} - 2^k + 2^{k-m}, \qquad |F^{-1}(\beta)| = 2^{2k-m} + 2^{k-m} \quad (\beta \neq \alpha),
\]
and *type $(+)$* if $|F^{-1}(\alpha)| = 2^{2k-m} + 2^k - 2^{k-m}$ and $|F^{-1}(\beta)| = 2^{2k-m} - 2^{k-m}$ for $\beta \ne \alpha$. K\"olsch and Polujan's question~\cite[Section~7, item~5]{KP24} asks whether for every vectorial bent $F\colon \F_2^n \to \F_2^m$, $m \ge 2$, there are linear maps $L_+, L_-\colon \F_2^n \to \F_2^m$ such that $F + L_+$ is of type $(+)$ and $F + L_-$ is of type $(-)$.

**Theorem.** 
There exists a vectorial bent function $F\colon \F_2^{14} \to \F_2^7$ such that $F + L$ does not have type $(-)$ for any $\F_2$-linear map $L\colon \F_2^{14} \to \F_2^7$. Hence the answer to the question of~\cite[Section~7, item~5]{KP24} is negative.

Let $n = 14$ and $m = 7$. Here $k = 7 = m$, so type $(-)$ means one of the fibers has size~$1$ and all other $2^7 - 1$ fibers have size $2^7 + 1$.

*Overview.* We work inside a Maiorana--McFarland family $F_G(x,y) = F_0(x,y) + G(y)$ of vectorial bent functions on $\F_2^7 \times \F_2^7$ defined via $\F_{2^7}$-multiplication for an arbitrary function $G$. For every $G$, $F_G$ is vectorial bent (Lemma~(lem:walsh)). For a linear map $L$, if $F_G + L$ is of type $(-)$ with singleton fiber value $\alpha \in \F_2^7$, then $G$ must satisfy one affine condition on $G(y_L(b))$ for each of the $2^7 - 1$ points $y_L(b)$ ($b \ne 0$) determined by $L$ (Lemma~(lem:dual)). If two of these points coincide, $F_G + L$ can never be of type $(-)$ (Lemma~(lem:collision)). This implies that for each pair $(L, \alpha)$ there are at most $2^{769}$ choices for $G$. Since there are only $2^{105}$ pairs $(L, \alpha)$, and $2^{105} \cdot 2^{769} = 2^{874} < 2^{896}$, there has to be some $G$ that does not work for any of the pairs.

## Proof

Let $m \ge 2$ and $V = \F_2^m$. Fix an isomorphism $V \to \F_{2^m}$ of $\F_2$-vector spaces and transfer the multiplication of $\F_{2^m}$ to $V$, obtaining an $\F_2$-bilinear product $\star$. Then $V$ with $+$ and $\star$ is a field, and every nonzero $b \in V$ has an inverse $b^{-1}$. Write $\F_2^{2m} = V \times V$. Given any map $G\colon V \to V$, put $F_G(x,y) = F_0(x,y) + G(y)$, where $F_0(x,y)_j = \ip{x}{e_j \star y}$ for $j=1,\dots,m$ with respect to the standard basis $e_1,\dots,e_m$ of $V$; by bilinearity,
\[
  \ip{b}{F_G(x,y)} = \ip{x}{b \star y} + \ip{b}{G(y)} \qquad (b, x, y \in V).
\]
We use that $\sum_{x \in V} \sgn(\ip{w}{x})$ equals $2^m$ if $w = 0$ and $0$ otherwise.

**Lemma.** 
For every $G$, every $b \in V\setminus\{0\}$ and every $(u,v) \in V \times V$, with $y_0 = b^{-1} \star u$,
\[
  W_{(F_G)_b}(u,v) = 2^m\, \sgn\bigl(\ip{b}{G(y_0)} + \ip{v}{y_0}\bigr).
\]
In particular $F_G$ is vectorial bent.

**Proof.** 
Summing first over $x$,
\[
  W_{(F_G)_b}(u,v) = \sum_{y \in V} \sgn\bigl(\ip{b}{G(y)} + \ip{v}{y}\bigr) \sum_{x \in V} \sgn\bigl(\ip{b \star y + u}{x}\bigr).
\]
The inner sum is $2^m$ if $b \star y = u$, i.e.\ $y = y_0$, and $0$ otherwise. This gives the formula, and $W_{(F_G)_b}(u,v)^2 = 2^{2m}$ for all $(u,v)$.

Let $L\colon V \times V \to V$ be $\F_2$-linear. There are unique linear maps $A, B\colon V \to V$ with $\ip{b}{L(x,y)} = \ip{A(b)}{x} + \ip{B(b)}{y}$ (the transposes of the two blocks of $L$). For $b \ne 0$ put
\[
  y_L(b) = b^{-1} \star A(b).
\]

**Lemma.** 
Let $n = 2m$. If $F_G + L$ has type $(-)$, with exceptional fiber over $\alpha \in V$, then
\begin{equation}
  \ip{b}{G(y_L(b))} = 1 + \ip{b}{\alpha} + \ip{B(b)}{y_L(b)} \qquad \text{for all } b \in V\setminus\{0\}.
\end{equation}

**Proof.** 
Put $H = F_G + L$. Here $k = m$, so $|H^{-1}(\alpha)| = 1$ and $|H^{-1}(\beta)| = 2^m + 1$ for $\beta \ne \alpha$. Grouping $(x,y)$ by the value $H(x,y)$ and using $\sum_{z \in V} \sgn(\ip{b}{z}) = 0$ for $b \ne 0$,
\[
  W_{H_b}(0,0) = \sum_{z \in V} |H^{-1}(z)|\, \sgn(\ip{b}{z}) = (2^m+1)\cdot 0 - 2^m \sgn(\ip{b}{\alpha}) = 2^m\, \sgn\bigl(1 + \ip{b}{\alpha}\bigr).
\]
On the other hand, $H_b(x,y) = (F_G)_b(x,y) + \ip{A(b)}{x} + \ip{B(b)}{y}$, hence $W_{H_b}(0,0) = W_{(F_G)_b}(A(b), B(b))$, and Lemma~(lem:walsh) (with $u = A(b)$, $v = B(b)$, $y_0 = y_L(b)$) gives $W_{H_b}(0,0) = 2^m \sgn\bigl(\ip{b}{G(y_L(b))} + \ip{B(b)}{y_L(b)}\bigr)$. Comparing the two expressions yields~(eq:dual).

For a linear map $L$ and $\alpha \in V$, let $\mathcal{G}(L,\alpha)$ be the set of all $G\colon V \to V$ satisfying~(eq:dual).

**Lemma.** 

- [(a)] If $y_L$ is not injective on $V\setminus\{0\}$, then $\mathcal{G}(L,\alpha) = \emptyset$.

- [(b)] If $y_L$ is injective on $V \setminus \{0\}$, then $|\mathcal{G}(L,\alpha)| = 2^m \cdot (2^{m-1})^{2^m-1}$.

In either case $|\mathcal{G}(L,\alpha)| \le 2^{m 2^m - (2^m - 1)}$.

**Proof.** 
(a) Let $b_1 \ne b_2$ in $V\setminus\{0\}$ with $y_L(b_1) = y_L(b_2) = y$, and put $b_3 = b_1 + b_2 \ne 0$, so that $b_1 + b_2 + b_3 = 0$. Since $b_i \star y = A(b_i)$ for $i = 1,2$, bilinearity gives $b_3 \star y = A(b_1) + A(b_2) = A(b_3)$, i.e.\ $y_L(b_3) = y$. If $G \in \mathcal{G}(L,\alpha)$, add~(eq:dual) for $b_1, b_2, b_3$. The left sides add to $\ip{b_1 + b_2 + b_3}{G(y)} = 0$; on the right the terms $\ip{b_i}{\alpha}$ and $\ip{B(b_i)}{y}$ add to $\ip{b_1+b_2+b_3}{\alpha} = 0$ and $\ip{B(b_1+b_2+b_3)}{y} = 0$, leaving $1 + 1 + 1 = 1$. This contradiction shows $\mathcal{G}(L,\alpha) = \emptyset$.

(b) Let $T = y_L(V \setminus\{0\})$, so $|T| = 2^m - 1$. For $y \in T$ let $b_y$ be the unique preimage; then~(eq:dual) says that $G(y)$ lies on an affine hyperplane $\{w : \ip{b_y}{w} = c_y\}$ of $V$ ($b_y \ne 0$), which has $2^{m-1}$ elements, and these are the only conditions on $G(y)$, $y \in T$. The single point of $V \setminus T$ is unconstrained ($2^m$ values). Hence $|\mathcal{G}(L,\alpha)| = 2^m (2^{m-1})^{2^m-1} = 2^{m2^m - (2^m-1)}$.

**Proof (Proof of Theorem~(thm:main)).** 
Take $m = 7$, so $n = 2m = 14$ and $V \times V = \F_2^{14}$. A linear map $L\colon \F_2^{14} \to \F_2^7$ is determined by its values on the $14$ standard basis vectors, so there are $2^{7\cdot 14} = 2^{98}$ such maps and $2^{105}$ pairs $(L,\alpha)$. By Lemma~(lem:dual), if $F_G + L$ has type $(-)$ for some linear $L$, then $G \in \mathcal{G}(L,\alpha)$ for some pair $(L,\alpha)$. By Lemma~(lem:collision), the union of all $\mathcal{G}(L,\alpha)$ has at most
\[
  2^{105} \cdot 2^{7\cdot 128 - 127} = 2^{105}\cdot 2^{769} = 2^{874} < 2^{896} = \bigl|\{G\colon \F_2^7 \to \F_2^7\}\bigr|
\]
elements. So some $G$ lies in no $\mathcal{G}(L,\alpha)$; for this $G$, the map $F = F_G\colon \F_2^{14} \to \F_2^7$ is vectorial bent by Lemma~(lem:walsh), and $F + L$ does not have type $(-)$ for any linear $L$.

**Remark.** 
The argument is non-constructive. It shows that all but at most a $2^{-22}$ fraction of the maps $F_G$ have the stated property.

## Verification and Acknowledgments

The large language models Google Gemini 4 (Carbon, Neon) and Anthropic Claude (Fable 5.2, Opus 5.5), computational search scripts, and the Lean 4 proof assistant were used in developing, formally verifying, and preparing this note. The main theorem is machine-checked in Lean 4 using only standard axioms; the formalization and verification scripts are publicly archived at <https://github.com/linh-math-proofs/kolsch-polujan-extremal-linear-shifts>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-19-000248`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000248&version=1>).

## References

- **[KP24]** L.~K\"olsch and A.~Polujan, *Value distributions of perfect nonlinear functions*, Combinatorica **44** (2024), no.~2, 231--268, `arXiv:2302.03121`.
