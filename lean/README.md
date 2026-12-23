# Lean 4 formalization: Only Negative Spatial Curvature Unlocks Cosmic Acceleration Without Dark Energy

This folder proves Theorems 1 to 7 and Corollary 1 of the paper. The paper's link is on the front page of this repository.

- **What is proved.** All theorems on closed Riemannian 3-manifolds, on compact domains with boundary, on dust spacetimes and on 3-tori, with every printed constant of the explicit example in Theorem 5. The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **What is assumed.** One published theorem, for one sentence: Obata's theorem of 1962 (`Obata1962`) in `theorem_1_1_obata`. It is a visible hypothesis there and is not declared as an axiom. No other compared theorem has a cited input.
- **Facts that the paper cites and Lean proves:** the potential φ exists and is unique up to a constant, the York decomposition exists and is unique, the integrated Bochner identity, Reilly's formula for the Neumann problem, the divergence theorem on a domain with boundary, Buchert's averaged equations, and the positive eigenvalues ℓ(ℓ+2) of the unit 3-sphere.
- **The objects are the real ones.** A closed Riemannian 3-manifold is a compact connected manifold of Mathlib with Mathlib's smooth Riemannian metrics. Curvature, Hessian and divergence are the usual formulas in charts. The volume is the measure with the density √det g in the chart at every point, and it is proved that it exists and is unique.
- **The hypotheses can be met.** `theorem_1_2_hypotheses` gives data for Theorem 1 (2) on every closed Riemannian 3-manifold, `dustSpacetime_friedmann` is a dust spacetime with closed slices, and Theorem 5 (2) is an explicit example of initial data on a torus.
- **Not formalized:** Proposition 1, whose terms ("varies on the scale ℓ", "≲") have no fixed formal meaning, the three remarks (after Theorem 4 on the theorem of Schoen and Yau, after Theorem 6 on rectangular boxes, after Theorem 7 on tilted frames), and the numerical sections.

**The library behind the proofs.** The folder `OAI/` holds files of the library [openai/math](https://github.com/openai/math) (Apache License 2.0, commit `25d68c0`). They supply the Riemannian geometry that Mathlib does not have yet: connections and curvature on manifolds, integration by parts, and the theory of elliptic operators on closed manifolds. See `NOTICE` in the main folder and `REPAIRS.diff`. The definitions and the statements of the theorems use Mathlib only.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the results with their Lean theorems. The one file with open proofs is `RegistryChallenge.lean`. It states the theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
