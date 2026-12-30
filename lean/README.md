# Lean proof of Theorems 1.1 and 1.2, Corollary 1.3 and Proposition 1.7

Lean 4.37.1, Mathlib v4.37.1. Build: `lake exe cache get`, then `lake build`; `lake env lean Check.lean` prints the axioms.
No `sorry`; the theorems use only `propext`, `Classical.choice`, `Quot.sound`.
Full build passed on 2026-12-30 (one machine, Mathlib from its official cache).

## Definitions (`Split/Defs.lean`)
- `lam1 F ≥ lam2 F`: explicit formulas. `charpoly_transpose_mul`: `lam1²`, `lam2²` are the eigenvalues of `FᵀF`; for `det F > 0` they are positive, so they are the singular values.
- `RankOneConvex W`: convex on every segment between two matrices of positive determinant whose difference has determinant 0.
- `Polyconvex W`: `W F = G (F, det F)` for `det F > 0`, with `G` real-valued and convex on (2×2 matrices) × (0,∞).
- `cvol f`: `c_f`, the supremum of the `c ≥ 0` for which `f + c log` is convex.

## What is proved
| Paper | Lean |
|---|---|
| Theorem 1.1 (`h` continuous only, `f` convex) | `rankOneConvex_imp_polyconvex` (`Crit.lean`) |
| Theorem 1.2 (three equivalent statements) | `criterion` (`Crit.lean`) |
| Corollary 1.3 | `Wsmooth_polyconvex`, `W3b_polyconvex` (formula (5.28)), `W3b_hat_polyconvex` (formula (5.27)) (`Energies.lean`) |
| Proposition 1.7 (i), (ii), with polyconvexity | `one_i`, `one_ii` (`One.lean`); continuity of `f` is not needed |
| Shield transformation, rank-one and polyconvex versions | `RankOneConvex.shield`, `Polyconvex.shield` (`One.lean`) |

## What is not covered
Theorems 1.4 and 1.6, Corollary 1.5, everything about quasiconvexity (integrals, maps, collapsing Jacobians), the examples and "Limits", the formula `c_f = inf z² f''` for smooth `f`, and the literature.

## Relation to the paper's proof
Section 3 of the paper follows the route of this Lean proof (no smoothing; `(T_c)` = `Visc c`, `M_κ` = `mF κ`, `R_c` = `rhs c`). Small differences: in Theorem 1.2, Lean derives (b) from (c) through all `c > c_f` instead of `c = c_f` directly.

| Paper, Section 3 | Lean |
|---|---|
| `h` nondecreasing | `mono_of_rankOne` |
| `C²` function touching `f` | `exists_touch` |
| rank-one convexity gives `(T_c)` | `test_of_touch`, `visc_of_rankOne` |
| equality for `M_κ` | `mF_eq` |
| polyconvex support | `mF_support` |
| comparison | `no_double_fail`, `exists_kappa` |
| `h - c log det` polyconvex | `poly_clog` |

Written by Claude. Another Claude session compared the definitions and statements with the paper, rebuilt the package in a clean container and found no discrepancy (2026-12-30); it did not read every proof line. The author has not checked the formal statements, the definitions or the code.
