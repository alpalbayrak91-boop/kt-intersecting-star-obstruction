#!/usr/bin/env python3
"""
Standalone exact-rational verifier for the General-t Star Obstruction
to Proposition A.5 in K_t-intersecting graph family linear programs
(Ellis-Filmus-Friedgut 2012, Berger-Zhao 2021, Mani-Zhang 2025).

Uses only the Python 3 standard library (fractions, math).
"""

from fractions import Fraction
import math


def c_star_closed_form(t: int, k: int) -> Fraction:
    """Exact forced star coefficient c_{K_{1,k}} = (-1)^k (2^{C(t,2)} - t^k) / (t - 2)^k."""
    assert t >= 3 and 0 <= k <= t - 1
    e_kt = t * (t - 1) // 2
    return Fraction((-1) ** k * ((1 << e_kt) - (t ** k)), (t - 2) ** k)


def verify_closed_form_by_direct_coloring(t_max: int = 7) -> None:
    """
    Independently verify c_star_closed_form(t, k) for 3 <= t <= t_max and
    0 <= k <= t - 1 by exact q-coloring enumeration on the star K_{1,k}
    (without assuming block-equivalence).
    """
    for t in range(3, t_max + 1):
        q = t - 1
        c = {0: Fraction((1 << (t * (t - 1) // 2)) - 1)}
        assert c[0] == c_star_closed_form(t, 0)
        for k in range(1, t):
            # In a random q-coloring of K_{1,k}, each of the k leaves independently
            # differs from the center with probability (q - 1) / q.
            # Hence the surviving non-monochromatic subgraph is K_{1,j} with exact
            # probability C(k, j) * (q - 1)^j / q^k.
            p_self = Fraction((q - 1) ** k, q ** k)
            known = sum(
                c[j] * Fraction(math.comb(k, j) * ((q - 1) ** j), q ** k)
                for j in range(k)
            )
            c[k] = (Fraction((-1) ** (k + 1)) - known) / p_self
            assert c[k] == c_star_closed_form(t, k), f"Mismatch at t={t}, k={k}"


def dc_exact(q: int, n0: int, n1: int, x: int) -> tuple[Fraction, int]:
    """Exact DC_{q, n0, n1}(x) = max_{l > n1} C(l, n0) / (q^(l - n0) * C(l - x, n0 - x))."""
    assert 0 <= x <= n0 <= n1
    best_val = Fraction(0)
    best_l = n1 + 1
    l = n1 + 1
    while True:
        val = Fraction(math.comb(l, n0), (q ** (l - n0)) * math.comb(l - x, n0 - x))
        if val > best_val:
            best_val = val
            best_l = l
        if l + 1 > (q * x) / (q - 1) and val <= best_val:
            next_val = Fraction(
                math.comb(l + 1, n0),
                (q ** (l + 1 - n0)) * math.comb(l + 1 - x, n0 - x),
            )
            if next_val <= val:
                break
        l += 1
    return best_val, best_l


def star_tail_bounds(t: int, n0: int, n1: int) -> tuple[Fraction, Fraction]:
    """
    Exact Fraction lower bounds (T_pos, T_neg) on G' = K_{1, n0 - 1} using ONLY
    the uniquely forced star coefficients k = 0..t - 1.
    """
    assert t <= n0 <= n1
    q = t - 1
    m = n0 - 1
    tp, tn = Fraction(0), Fraction(0)
    for k in range(t):
        ck = c_star_closed_form(t, k)
        if ck == 0:
            continue
        prob = Fraction(math.comb(m, k) * ((q - 1) ** k), q ** m)
        vh = 0 if k == 0 else (k + 1)
        dc_v, _ = dc_exact(q, n0, n1, vh)
        term = abs(ck) * prob * dc_v
        if ck > 0:
            tp += term
        else:
            tn += term
    return tp, tn


def find_min_feasible_n1(t: int, max_n1: int = 120):
    for n1 in range(t, max_n1 + 1):
        for n0 in range(t, n1 + 1):
            tp, tn = star_tail_bounds(t, n0, n1)
            if max(tp, tn) < 1:
                return n0, n1, tp, tn
    raise RuntimeError(f"No feasible n1 <= {max_n1} for t={t}")


def main() -> None:
    verify_closed_form_by_direct_coloring(t_max=7)
    print("Direct q-coloring cross-check for t = 3..7: PASS")
    print()
    print("Exact forced star coefficients for t = 7 (q = 6, c_empty = 2^21 - 1):")
    for k in range(7):
        ck = c_star_closed_form(7, k)
        print(f"  k={k}: {ck} ({float(ck):.6f})")
    print()
    print("Exact Proposition A.5 star-obstruction thresholds (all t <= n0 <= n1):")
    print(f"{'t':>3} | {'q':>2} | {'n1*':>3} | {'min T at n1*-1':>14} | {'T at (n0,n1*)':>13} | {'C(t,2)/log2(t-1)':>16}")
    print("-" * 66)
    for t in [5, 6, 7, 8, 9, 10, 12, 15, 20]:
        n0_a, n1_a, tp_a, tn_a = find_min_feasible_n1(t)
        min_prev = min(
            max(star_tail_bounds(t, n0, n1_a - 1)) for n0 in range(t, n1_a)
        )
        assert min_prev > 1
        asym = t * (t - 1) / (2 * math.log2(t - 1))
        print(
            f"{t:3d} | {t-1:2d} | {n1_a:3d} | {float(min_prev):14.4f} | "
            f"{float(max(tp_a, tn_a)):13.4f} | {asym:16.2f}"
        )


if __name__ == "__main__":
    main()
