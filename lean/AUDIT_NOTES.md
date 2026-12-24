# Notes on the audit

- `AUDIT.md` is written by `python3 scripts/audit.py --markdown` from Lean's own axiom reports. Every theorem of `CLAIM_MAP.tsv` depends on `propext`, `Classical.choice` and `Quot.sound` only.
- **No cited inputs.** No theorem of `CLAIM_MAP.tsv` assumes an outside theorem as a hypothesis. Obata's sphere rigidity theorem of 1962 for closed 3-manifolds is proved in `CosmicBackreaction/Geometry/ObataProof.lean`.
- **Values that Lean fills in.** In Lean a division by zero is 0, and so are the integral of a function that is not integrable and the derivative of a function that has none. The table says for the main places why this does not change a meaning.

| Value | Where | Why it is a real value |
|---|---|---|
| `vol` | all averages | The volume exists and is unique: `volume_exists_unique`, and `volume_exists_unique'` without compactness. On a closed manifold it is finite and positive. |
| Averages | all theorems | The functions are continuous on a compact set. |
| `alignment` | `K` | The theorems that use `K` have or conclude `Var(θ) > 0`. |
| `gap`, `ceiling` | Theorem 1 | `d > 0` is proved in `theorem_1_2`. |
| `hubble`, `deceleration` | Theorems 2 and 5 | The scale factor is positive and smooth in time. Statements on `q` have the hypothesis `H ≠ 0`. |
| `firstEigenvalue` | Theorem 3 (2) | It is the infimum of a set of numbers that are not negative. The set is not empty, because every closed 3-manifold has a smooth function that is not constant. The theorem has no condition `λ₁ > 0`. |
| `TorusData.deceleration`, `omegaCurvature` | Theorem 4, Theorem 5 (2) | Both divide by `H²`. `theorem_4_omega` has the hypothesis `H ≠ 0`. In Theorem 5 (2) `H = 37/3`. |
| `boundaryIntegral` | Theorem 6 | The limit exists for every function that is continuous near the boundary: `boundaryIntegral_tendsto`. |
| `normal`, `secondForm` | Theorem 6 | They divide by `Df`, which is not zero near the boundary. |

- **Not formalized:** Proposition 1, the three remarks (after Theorems 4, 6 and 7), and the numerical sections.
