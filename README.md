# Rank-one convex planar energies with a volumetric–isochoric split: polyconvexity and quasiconvexity

[![Verify](https://github.com/ssong26/Planar_Split_Energy/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ssong26/Planar_Split_Energy/actions/workflows/verify.yml?query=branch%3Amain)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25809010-blue)](https://doi.org/10.5281/zenodo.25809010)

Siyuan Song. Paper: [`paper/split_paper.pdf`](paper/split_paper.pdf), source [`paper/split_paper.tex`](paper/split_paper.tex). Version 1.0.1. Version 1.0.0 is archived at Zenodo: [doi:10.5281/zenodo.25809010](https://doi.org/10.5281/zenodo.25809010).

## Results

Let λ₁ ≥ λ₂ > 0 be the singular values of a real 2×2 matrix F with det F > 0.

- **Theorem 1.1.** Let W(F) = h(λ₁/λ₂) + f(det F) with h continuous and f convex. If W is rank-one convex, then W is polyconvex.
- **Theorem 1.2.** If h is also C² for λ₁/λ₂ > 1, both properties are equivalent to h' ≥ 0 and one explicit second-order inequality for h.
- **Corollary 1.3.** Three energies considered by Voss, Martin, Ghiba and Neff are polyconvex.
- **Theorem 1.4.** Every rank-one convex energy (det F)^a h(λ₁/λ₂) + f(det F), with h and f continuous and a real, is quasiconvex on matrices with positive determinant.
- **Theorem 1.6.** The same holds for energies that are affine in one of the two singular values.

The results do not decide Morrey's question whether rank-one convexity implies quasiconvexity for 2×2 matrices.

## Versions

- **1.0.1** (2026-12-31): all theorems are unchanged. Missing hypotheses and reasons were added in the proofs: polyconvex functions on GL⁺(2) are bounded from below on bounded sets (Lemma 2.1(e)); the smoothed energies are smooth also at conformal matrices (Section 2.4); polyconvexity on all of ℝ²ˣ² is defined (Section 2.7); and shorter additions of the same kind. The descriptions of the numerical experiments in Section 13 are more precise. Lean code and programs are unchanged.
- **1.0.0** (2026-12-30): first version.

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `lean/` | Lean 4 proof of Theorems 1.1 and 1.2, Corollary 1.3 and Proposition 1.7; see [`lean/README.md`](lean/README.md) for the exact scope. Theorems 1.4 and 1.6, Corollary 1.5 and all statements on quasiconvexity are not formalised |
| `checks/`, `outputs/` | exact checks of identities, and floating-point experiments that are not part of the proof |

## Reproduce

With [elan](https://github.com/leanprover/elan) installed:

    cd lean
    lake exe cache get
    lake build
    lake env lean Check.lean

The checks (Python; about two minutes):

    pip install -r requirements.txt
    ./run_checks.sh

## AI use and review status

This work continues two earlier studies by the author ([doi:10.5281/zenodo.25591723](https://doi.org/10.5281/zenodo.25591723), [doi:10.5281/zenodo.25773131](https://doi.org/10.5281/zenodo.25773131)).
The author set the direction of the work. The mathematics was found by AI systems, mainly Claude Opus 5.6, with contributions by GPT-6.3 Astra Light
and Gemini Neon. The Lean proof was written by Claude Opus 5.6. The author read the whole paper with the assistance of GPT-6.2 Sol Instant,
checked its logic and its statements, and questioned the AI systems about parts of the argument, but did not rederive the details and did not
check the formal statements or the Lean code. The paper has a full statement. It has not been peer reviewed.

## Licence

Code (`lean/`, `checks/`): Apache-2.0, see [`LICENSE`](LICENSE). Paper and `outputs/`: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
