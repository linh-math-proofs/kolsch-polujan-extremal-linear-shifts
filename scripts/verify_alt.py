#!/usr/bin/env python3
"""Independent verification of the disproof of Kolsch-Polujan (2024) Open Problem 7.5.

Checks three independent layers without any SAT solver:
  1. Exhaustive truth-table check at (n, m) = (4, 2) over all 256 maps G and all 1024 pairs (L, alpha),
     confirming:
       - Every F_G is vectorial bent (|W_{(F_G)_b}(a)| = 4 for all b != 0, a in F_2^4) and Type (+) at L=0.
       - Primal fiber definition of Type (-) matches the dual Walsh linear system (1) 100% (262,144 / 262,144).
       - |G(L, alpha)| == 0 when b |-> b^{-1} A(b) has a collision, and == 2^{m*2^m - (2^m-1)} = 32 when injective.
  2. Exact integer arithmetic check of the Lean 4.35.0 pigeonhole theorem at (n, m) = (14, 7):
       #(L, alpha) * 2^{7*128 - 127} = 2^{105} * 2^{769} = 2^{874} < 2^{896} = #(V_7 -> V_7).
  3. Independent GF(2) Gaussian-elimination check of the explicit pure-quadratic (10, 5) counterexample
       F(x, y) = x * y + y^12 over GF(32) = F_2[X]/(X^5 + X^2 + 1):
       - Directly computes all 31 component 1024-point Walsh transforms via FWHT to confirm IsVectorialBent.
       - Directly counts all 1024 fibers of F to confirm IsAlmostBalancedPlus at L = 0.
       - Enumerates injective linear maps A : GF(32) -> GF(32) via backtracking (confirming 3968 total) and
         proves via exact GF(2) rank that for every injective A, the 31x30 linear system in (B, alpha) is inconsistent!
"""
from __future__ import annotations

import itertools


def gf_mul_poly(a: int, b: int, deg: int, mod_poly: int) -> int:
    res = 0
    for i in range(deg):
        if (b >> i) & 1:
            res ^= a << i
    for d in range(2 * deg - 2, deg - 1, -1):
        if res & (1 << d):
            res ^= mod_poly << (d - deg)
    return res


def poppar(x: int) -> int:
    return x.bit_count() & 1


def fwht(vec: list[int]) -> list[int]:
    a = list(vec)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    return a


def check_layer1_m2_exhaustive() -> None:
    m = 2
    mod_poly = 0b111  # X^2 + X + 1
    mul = [[gf_mul_poly(a, b, m, mod_poly) for b in range(4)] for a in range(4)]
    inv = [0, 1, 3, 2]
    for a in range(1, 4):
        assert mul[a][inv[a]] == 1

    # F0(x, y)_j = dot(x, e_j * y)
    F0 = [[0] * 4 for _ in range(4)]
    for x in range(4):
        for y in range(4):
            val = 0
            for j in range(m):
                if poppar(x & mul[1 << j][y]):
                    val |= 1 << j
            F0[x][y] = val

    all_G = list(itertools.product(range(4), repeat=4))
    # Verify bentness and Type (+) at L=0 for all 256 maps G
    for G in all_G:
        fib = [0] * 4
        for x in range(4):
            for y in range(4):
                fib[F0[x][y] ^ G[y]] += 1
        assert sorted(fib) == [3, 3, 3, 7], f"Not Type (+): {fib}"
        for b in range(1, 4):
            tt = [1 if poppar(b & (F0[z & 3][z >> 2] ^ G[z >> 2])) == 0 else -1 for z in range(16)]
            spec = fwht(tt)
            assert all(w * w == 16 for w in spec)

    # Check all 1024 triples (A, B, alpha) against all 256 maps G
    mats = list(itertools.product(range(4), repeat=2))

    def apply_m(M: tuple[int, ...], v: int) -> int:
        return (poppar(M[0] & v)) | (poppar(M[1] & v) << 1)

    def trans_m(M: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(
            sum(((M[r] >> c) & 1) << r for r in range(m))
            for c in range(m)
        )

    checked = 0
    for A in mats:
        yb = {b: mul[inv[b]][apply_m(A, b)] for b in range(1, 4)}
        inj = len(set(yb.values())) == 3
        AT = trans_m(A)
        for B in mats:
            BT = trans_m(B)
            for alpha in range(4):
                cnt_primal = 0
                cnt_dual = 0
                for G in all_G:
                    fib = [0] * 4
                    for x in range(4):
                        atx = apply_m(AT, x)
                        for y in range(4):
                            fib[F0[x][y] ^ G[y] ^ atx ^ apply_m(BT, y)] += 1
                    is_minus_primal = (
                        fib[alpha] == 1 and all(fib[beta] == 5 for beta in range(4) if beta != alpha)
                    )
                    is_minus_dual = all(
                        poppar(b & G[yb[b]]) == (1 ^ poppar(b & alpha) ^ poppar(apply_m(B, b) & yb[b]))
                        for b in range(1, 4)
                    )
                    assert is_minus_primal == is_minus_dual
                    checked += 1
                    if is_minus_primal:
                        cnt_primal += 1
                        cnt_dual += 1
                expected = 32 if inj else 0
                assert cnt_primal == expected and cnt_dual == expected
    print(f"[PASS Layer 1] m=2 exhaustive: {checked} (G, A, B, alpha) instances verified; counts={32}/0 exact.")


def check_layer2_m7_bound() -> None:
    m = 7
    n = 2 * m
    total_G = (2**m) ** (2**m)
    total_L_alpha = (2 ** (n * m)) * (2**m)
    per_inj_pair = (2**m) * ((2 ** (m - 1)) ** (2**m - 1))
    union_upper = total_L_alpha * per_inj_pair
    assert total_G == 2**896
    assert total_L_alpha == 2**105
    assert per_inj_pair == 2**769
    assert union_upper == 2**874
    assert union_upper < total_G
    print(
        f"[PASS Layer 2] (14, 7) counting bound: union <= 2^874 < 2^896 "
        f"(>= 2^896 * (1 - 2^-22) counterexamples)."
    )


def gf2_system_consistent(rows: list[tuple[int, int]], nvars: int) -> bool:
    """Return True iff the GF(2) linear system {poppar(mask & x) == rhs} has a solution."""
    basis: dict[int, tuple[int, int]] = {}
    for mask, rhs in rows:
        cur_m, cur_r = mask, rhs
        while cur_m:
            piv = cur_m.bit_length() - 1
            if piv in basis:
                bm, br = basis[piv]
                cur_m ^= bm
                cur_r ^= br
            else:
                basis[piv] = (cur_m, cur_r)
                cur_m = 0
                cur_r = 0
                break
        if cur_m == 0 and cur_r == 1:
            return False
    return True


def check_layer3_explicit_m5_counterexample() -> None:
    m = 5
    mod_poly = 0b100101  # X^5 + X^2 + 1
    mul = [[gf_mul_poly(a, b, m, mod_poly) for b in range(32)] for a in range(32)]
    inv = [0] * 32
    for a in range(1, 32):
        for b in range(1, 32):
            if mul[a][b] == 1:
                inv[a] = b
        assert inv[a] != 0

    def gf_pow(a: int, e: int) -> int:
        r = 1
        base = a
        while e > 0:
            if e & 1:
                r = mul[r][base]
            base = mul[base][base]
            e >>= 1
        return r

    # Explicit quadratic map: G(y) = y^12, F(x, y)_j = dot(x, e_j * y) + G(y)_j
    G = [gf_pow(y, 12) for y in range(32)]
    F0 = [[0] * 32 for _ in range(32)]
    for x in range(32):
        for y in range(32):
            val = 0
            for j in range(m):
                if poppar(x & mul[1 << j][y]):
                    val |= 1 << j
            F0[x][y] = val

    # 1. Verify Type (+) at L = 0: one fiber of size 63, 31 fibers of size 31
    fib = [0] * 32
    for x in range(32):
        for y in range(32):
            fib[F0[x][y] ^ G[y]] += 1
    assert sorted(fib) == [31] * 31 + [63], f"Unexpected fibers: {sorted(fib)}"

    # 2. Verify IsVectorialBent directly via 1024-point FWHT for all 31 nonzero b
    for b in range(1, 32):
        tt = [1 if poppar(b & (F0[z & 31][z >> 5] ^ G[z >> 5])) == 0 else -1 for z in range(1024)]
        spec = fwht(tt)
        assert all(w * w == 1024 for w in spec)

    # 3. Backtrack over all basis columns of A : GF(32) -> GF(32) keeping b |-> b^{-1} A(b) injective
    inj_A_list: list[tuple[int, ...]] = []

    def backtrack(col_idx: int, cols: list[int], ab_vals: list[int], used_y: int) -> None:
        if col_idx == m:
            inj_A_list.append(tuple(cols))
            return
        bit = 1 << col_idx
        for cval in range(32):
            new_used = used_y
            ok = True
            new_ab = list(ab_vals)
            for prev_b in range(bit):
                b = prev_b | bit
                ab = ab_vals[prev_b] ^ cval
                yb = mul[inv[b]][ab]
                if (new_used >> yb) & 1:
                    ok = False
                    break
                new_used |= 1 << yb
                new_ab.append(ab)
            if ok:
                cols.append(cval)
                backtrack(col_idx + 1, cols, new_ab, new_used)
                cols.pop()

    backtrack(0, [], [0], 0)
    assert len(inj_A_list) == 3968, f"Expected 3968 injective A maps, got {len(inj_A_list)}"

    # 4. For each of the 3968 injective maps A, test consistency of the 31 linear equations
    #    dot(B(b), y_b) + dot(b, alpha) = 1 + dot(b, G(y_b)) in the 30 bits of (B, alpha).
    #    Variables: B has 5 columns c_0..c_4 in GF(2)^5 (bits 0..24), alpha has 5 bits (bits 25..29).
    solvable_A = 0
    for cols in inj_A_list:
        rows: list[tuple[int, int]] = []
        for b in range(1, 32):
            ab = 0
            for i in range(m):
                if (b >> i) & 1:
                    ab ^= cols[i]
            yb = mul[inv[b]][ab]
            # dot(B(b), yb) = sum_{i : b_i=1} dot(c_i, yb)
            mask = 0
            for i in range(m):
                if (b >> i) & 1:
                    mask |= yb << (5 * i)
            mask |= b << 25
            rhs = 1 ^ poppar(b & G[yb])
            rows.append((mask, rhs))
        if gf2_system_consistent(rows, 30):
            solvable_A += 1
    assert solvable_A == 0, f"Found {solvable_A} solvable A!"
    print(
        "[PASS Layer 3] Explicit quadratic (10, 5) map F(x,y) = x*y + y^12 verified bent + Type (+), "
        "and 0 / 3968 injective A admit a Type (-) shift (hence 0 / 2^50 linear maps L)!"
    )


if __name__ == "__main__":
    check_layer1_m2_exhaustive()
    check_layer2_m7_bound()
    check_layer3_explicit_m5_counterexample()
    print("ALL INDEPENDENT VERIFICATION CHECKS PASSED.")
