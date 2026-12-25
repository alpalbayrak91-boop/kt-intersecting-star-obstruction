# Star Obstruction to Proposition A.5 in $K_t$-Intersecting Graph Family Linear Programs

**Author:** Alp Albayrak (Istanbul, Turkey)  
**Status:** Working note (not peer-reviewed). Proof derivation, Lean 4 formalization, and exact-rational verification code were produced with AI assistance and machine-checked in Lean 4 and Python.  
**License:** MIT (code and formalization), CC-BY-4.0 (text).

## 1. Summary

Ellis, Filmus, and Friedgut (2012) proved the Simonovits–Sós conjecture for triangle-intersecting families ($t = 3$) via a Fourier-analytic linear program (LP) combined with a finite graph check, and Berger and Zhao (2021) extended the method to $K_4$-intersecting families ($t = 4$) using an analytic tail bound (Proposition A.5) that reduces infinite eigenvalue verification to all non-isomorphic graphs on at most $n_1$ vertices. Mani and Zhang (2025) extended the LP to $t = 5$ at $n_1 = 10$.

This note proves that the existing Proposition A.5 tail bound is structurally exhausted for all $t \ge 6$:

1. **Closed-form forced star coefficients (all $t \ge 3$, without assuming block-equivalence):** For $q = t - 1$ and $c_\emptyset = 2^{\binom{t}{2}} - 1$, the uniquely forced coefficients on stars $K_{1,k}$ ($k \in \{0, 1, \dots, t - 1\}$) satisfy
   $$c_{K_{1,k}} = (-1)^k \frac{2^{\binom{t}{2}} - t^k}{(t - 2)^k}.$$
2. **Universal analytic lower bound on Proposition A.5 (all $t \ge 5$):** Because $K_{1, t-1} \subsetneq K_t$ has $t$ vertices and $c_{K_{1,t-1}} \neq 0$, applying Proposition A.5 requires $n_0 \ge t$. Evaluating only the single star $G' = K_{1, n_0 - 1}$ ($\kappa = 1$, $e(G') = n_0 - 1 < \binom{t}{2}$, so edge-cap splits do not exclude it), the factor $(t - 2)^k$ cancels identically, and the $k = 0$ term alone eliminates $n_0$ to yield
   $$T_{\mathrm{pos}}(K_{1, n_0 - 1}) \ge \frac{2^{\binom{t}{2}} - 1}{(t - 1)^{n_1}} \implies n_1 > \frac{\binom{t}{2}}{\log_2(t - 1)} = \Omega\!\left(\frac{t^2}{\log t}\right).$$
   Direct graph verification therefore requires at least $\,2^{\Omega(t^4 / (\log t)^2)}$ non-isomorphic graphs, independent of LP support size, free variables, or block-equivalence.
3. **Exact thresholds $n_1^*(t)$ (full forced star sum, all $t \le n_0 \le n_1$):**
   - $t = 5$ ($q = 4$): $n_1 \ge 9$ required ($n_1 = 8 \implies \min T \ge 1.0042 > 1$).
   - $t = 6$ ($q = 5$): $n_1 \ge 11$ required ($n_1 = 10 \implies \min T \ge 1.1863 > 1$; at least $\,1.019 \times 10^9$ non-isomorphic graphs on 11 vertices, OEIS A000088).
   - $t = 7$ ($q = 6$): $n_1 \ge 13$ required ($n_1 = 12 \implies \min T \ge 1.4962 > 1$; at least $\,5.050 \times 10^{13}$ non-isomorphic graphs on 13 vertices, OEIS A000088).
   - $t = 8$ ($q = 7$): $n_1 \ge 15$ required ($n_1 = 14 \implies \min T \ge 2.4532 > 1$).

Reaching $t \ge 6$ therefore requires replacing Proposition A.5 with a sharper analytic tail bound rather than enlarging the LP support.

## 2. Proof Sketch

In a uniform $q$-coloring of $V(K_{1,k})$ with $q = t - 1$, each of the $k$ leaf edges independently remains non-monochromatic with probability $(q - 1)/q = (t - 2)/(t - 1)$. The surviving non-monochromatic subgraph is $K_{1,j}$ with probability $\binom{k}{j} (t - 2)^j / (t - 1)^k$. For $k \in \{1, \dots, t - 1\}$, the LP equality constraint on $K_{1,k} \subsetneq K_t$ reads
$$\sum_{j=0}^{k} \binom{k}{j} (t - 2)^j c_{K_{1,j}} = (-1)^{k + 1} (t - 1)^k, \qquad c_\emptyset = 2^{\binom{t}{2}} - 1.$$
Setting $x_j = (t - 2)^j c_{K_{1,j}} = (-1)^j (2^{\binom{t}{2}} - t^j)$ gives
$$\sum_{j=0}^{k} \binom{k}{j} x_j = 2^{\binom{t}{2}}(1 - 1)^k - (1 - t)^k = -(1 - t)^k = (-1)^{k + 1} (t - 1)^k,$$
and triangularity ($\binom{k}{k} = 1$) proves uniqueness. On $G' = K_{1, n_0 - 1}$ ($m = n_0 - 1$), the $k = 0$ contribution to $T_{\mathrm{pos}}(G')$ is
$$c_\emptyset \cdot q^{-(n_0 - 1)} \cdot \mathrm{DC}_{q, n_0, n_1}(0) = (2^{\binom{t}{2}} - 1) \cdot q^{-(n_0 - 1)} \cdot q^{-(n_1 + 1 - n_0)} = \frac{2^{\binom{t}{2}} - 1}{(t - 1)^{n_1}}.$$

## 3. Exact Threshold Table

| $t$ | $q = t-1$ | Required $n_1^*$ | $\min_{t \le n_0 \le n_1^*-1} \max(T_{\mathrm{pos}}, T_{\mathrm{neg}})$ | First $< 1$ at $n_1^*$ | $\binom{t}{2}/\log_2(t-1)$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 9 | 1.0042 | 0.6618 | 5.00 |
| 6 | 5 | 11 | 1.1863 | 0.7077 | 6.46 |
| 7 | 6 | 13 | 1.4962 | 0.7747 | 8.12 |
| 8 | 7 | 15 | 2.4532 | 0.9908 | 9.97 |
| 9 | 8 | 18 | 1.2663 | 0.5276 | 12.00 |
| 10 | 9 | 20 | 4.2600 | 0.9957 | 14.20 |
| 12 | 11 | 26 | 4.9837 | 0.9676 | 19.08 |
| 15 | 14 | 37 | 1.2205 | 0.3363 | 27.58 |
| 20 | 19 | 57 | 2.1200 | 0.4709 | 44.73 |

## 4. Machine-Checked Verification

- **`KtStarObstruction.lean`** (pure Lean 4 core, zero external dependencies, zero `sorry`, standard axioms only):
  - `star_forced_coeff_satisfies` and `star_forced_coeff_unique`: existence and uniqueness of $c_{K_{1,k}}$ for all $t, k$.
  - `prop_a5_k0_exponent_cancel` and `prop_a5_k0_obstruction`: universal $k = 0$ exponent cancellation and lower bound.
  - `obstruction_t5_n1_8`, `obstruction_t6_n1_10`, `obstruction_t7_n1_12`, `obstruction_t8_n1_14`: exact-integer verification (zero axioms) that every $t \le n_0 \le n_1$ yields $\max(T_{\mathrm{pos}}, T_{\mathrm{neg}}) > 1$.
- **`verify_star_obstruction.py`** (pure Python 3 standard library): cross-checks the closed form against direct $q$-coloring enumeration for $t = 3..7$ and reproduces the exact rational table above.

Run locally:
```bash
lean KtStarObstruction.lean
python3 verify_star_obstruction.py
sha256sum -c SHA256SUMS.txt
```

## 5. Scope and Limitations

This note analyzes only the Berger–Zhao / Mani–Zhang Proposition A.5 tail bound under the standard $q = t - 1$, $c_\emptyset = 2^{\binom{t}{2}} - 1$ setup. It does not solve $K_6$-intersecting families and does not rule out alternative analytic tail bounds or non-LP proofs.

## 6. References

1. D. Ellis, Y. Filmus, and E. Friedgut, *Triangle-intersecting families of graphs*, J. Eur. Math. Soc. **14** (2012), no. 3, 841–885, https://doi.org/10.4171/JEMS/320.
2. A. Berger and Y. Zhao, *$K_4$-intersecting families of graphs*, arXiv:2103.12671 (2021), https://arxiv.org/abs/2103.12671.
3. N. Mani and O. Zhang, *Tetrahedron-intersecting families* (code repository, 2025), https://github.com/owenjzhang/tetrahedronintersectingfamilies.
4. OEIS Foundation Inc., *Number of graphs on $n$ unlabeled nodes*, Sequence A000088, https://oeis.org/A000088.
