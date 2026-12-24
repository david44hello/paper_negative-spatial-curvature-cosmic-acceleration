# What to read

The proofs are checked by Lean. What a reader has to judge is whether the definitions and the statements say what the paper says. `RegistryChallenge.lean` holds both in one file that imports Mathlib only, with open proofs. `lake comparator` checks that the library proves exactly these statements.

## The definitions

They are in `CosmicBackreaction/Defs.lean`, in this order. Lean gives a value also where mathematics has none, for instance 0 for a quotient by zero. The table in `AUDIT_NOTES.md` says for the main places why this does not change a meaning.

1. **Tensor calculus in coordinates.** Christoffel symbols, Ricci tensor (positive on round spheres), covariant derivatives, as functions on ℝ³ with matrix values.
2. **Metrics, tensors and vector fields on a 3-manifold.** `Metric3 X` is Mathlib's smooth Riemannian metric. For a tensor field `T`, `T x y` is the matrix of its components in the chart at `x`, at the point with the coordinates `y`, and `here x` are the coordinates of `x` itself. So a formula at `x` is read in the chart at `x`.
3. **Hessian, Laplacian, scalar curvature, gradient, divergence, conformal Killing operator, and `S = 2(D²φ - ⅓ g Δφ)`.**
4. **Volume and averages.** `IsVolume` says that a measure has the density √det g in the chart at every point. `vol` is the measure with this property (`volume_exists_unique`). `mean`, `variance`, `backreaction` (the paper's `Q`), `alignment` (`K`), `gap` (`d`) and `ceiling` (`B`) are the numbers of the paper.
5. **Constraint and York decomposition**, `MomentumConstraint` and `IsYork`.
6. **Dust spacetimes.** `DustSpacetime` is a smooth family of metrics on an open time interval with the evolution of the metric, both constraints and Raychaudhuri's equation. The scale factor `a` is the cube root of the volume `V`, and acceleration means `ä > 0`, as in the paper. This asks for more than `V̈ > 0`. `dustSpacetime_friedmann` gives an example, the closed Friedmann universe with dust on a short time interval.
7. **The 3-torus.** `ℝ³ / Λ` for any lattice `Λ`, with periodic fields on ℝ³ and integrals over one period cell. `cube` is the torus `[0, 2π)³` of the paper.
8. **Compact domains with boundary.** `{f ≤ 0}` in a manifold without boundary, with `df ≠ 0` on `{f = 0}`. The area integral over the boundary is defined by the coarea formula, as the limit of `(1/ε) ∫_{-ε < f < 0} u |Df| dV`. `boundaryIntegral_gauss` proves the divergence theorem for it, and this determines it.

## The theorems

| Paper | Lean, in `CosmicBackreaction/` |
|---|---|
| Theorem 1 | `Theorem1.lean`: `theorem_1_potential`, `theorem_1_1`, `theorem_1_1_obata`, `theorem_1_1_warped`, `theorem_1_1_nonround`, `theorem_1_2_strict`, `theorem_1_2`, `theorem_1_2_shear`, `theorem_1_3`, `york_decomposition` |
| "Only negative curvature": Q > 0 needs K < 0 | `Theorem2.lean`: `negative_alignment_of_pos` |
| Theorem 2 | `Theorem2.lean`: `theorem_2`, `theorem_2_flat` |
| Theorem 3 | `Theorem2.lean`: `theorem_3_1`, `theorem_3_1_hyperbolic`, `theorem_3_1_sphere`, `theorem_3_2` |
| Theorem 4 | `Theorem4.lean`: `theorem_4`; `Corollary1.lean`: `theorem_4_omega` |
| Theorem 5 | `Theorem2.lean`: `theorem_5_1`, `theorem_5_1_threshold`; `Theorem5Torus.lean`: `theorem_5_2` |
| Theorem 6 | `Theorem6.lean`: `theorem_6`, `theorem_6_sources`, `theorem_6_flat`, `theorem_6_acceleration`; `Theorem6Ball.lean`: `theorem_6_ball`; `Theorem6Radial.lean`: `theorem_6_radial` |
| Theorem 7 | `Theorem2.lean`: `theorem_7` |
| Corollary 1 | `Corollary1.lean`: `corollary_1` |
| Section 2, the averaged equations | `Buchert.lean`: `buchert_slice`, `buchert_domain`; `Theorem2.lean`: `deceleration_eq` |
| Facts about the objects | `Theorem1.lean`: `volume_exists_unique`, `variance_pos_iff`, `theorem_1_2_hypotheses`; `Theorem6.lean`: `volume_exists_unique'`, `boundaryIntegral_tendsto`, `boundaryIntegral_gauss`; `SphereModes.lean`: `sphere_spectrum`; `Friedmann.lean`: `dustSpacetime_friedmann` |

## How the proofs go

- **From Mathlib to the library in `OAI/`.** `transfer` (`Geometry/Setup.lean`) gives every Mathlib metric a partner in that library. The bridge files show that both have the same curvature, Hessian, divergence and volume. The proofs then work with the partner.
- **Existence.** The potential `φ` and the York decomposition come from the Fredholm theory of the library, for the operators `d` and `L` (the conformal Killing operator). Both have an injective symbol.
- **Theorem 1.** In every theorem on a closed manifold with `θ` and `φ` the function `φ` is a smooth expansion potential of `θ`, `Δφ = θ - ⟨θ⟩`, and `S`, `K`, `d`, `B` are formed with it. Theorem 6 is about a compact domain, there `φ` solves the Neumann problem. The integrated Bochner identity gives `⟨|S|²⟩ = (8/3) d Var(θ)`, so `d ≥ 0`. For the eigenfunction case at equality, `Geometry/ObataProof.lean` proves Obata's sphere rigidity theorem for closed 3-manifolds from the Riemannian geometry modules in `External/`. The momentum constraint and integration by parts give `⟨σL, S⟩ = (4/3) Var(θ)` and `⟨σL, σT⟩ = 0`. To complete the square with `S/(2d)` is the exact identity for `Q`.
- **Theorems 2, 3 and 5 (1)** put bounds or exact values of `K` into this identity. The averaged equations turn bounds of `Q` into bounds of `ä`. **Theorem 7** repeats the argument with the momentum density in the constraint.
- **Theorem 4 and Corollary 1.** The integral of a derivative over a period cell is zero, which gives `∫ R √γ = 8 ∫ |∇ψ|²`. With the averaged Hamiltonian constraint, `16πG⟨ρ⟩ = ⟨R⟩ + ⅔⟨θ⟩² + Q`, this is the upper bound 4. For the lower bound a family of data with a parameter `n ≥ 6` has a quotient of at least `4 - 24/n`. The expansion of these data varies only where `ψ = 1`.
- **Theorem 5 (2).** All fields depend on `z` only. The averages follow from periodic primitives, the signs from polynomial inequalities in `cos z`.
- **Theorem 6.** The divergence theorem is proved on thin layers `{-ε < f < 0}` with `ε → 0`. It gives Reilly's formula for the Neumann potential, and the bound follows by the inequality of Cauchy and Schwarz.

## Points where Lean says it differently

- **The conditions are written out.** Every theorem names all of its hypotheses: `σ` is trace-free, `Var(θ) > 0` where `K` is used, `d > 0` in `theorem_1_2_shear`, and `K < 2/3` in Theorem 7.
- **Theorem 5 (1)** also concludes `Var(θ) > 0`.
- **Theorem 5 (2)** is about initial data. That a dust spacetime develops from these data is not proved in Lean. The number `q` is the one that the averaged equations give for them, `q = ½ Ω_m + 2 Ω_Q`. For dust spacetimes with `H ≠ 0`, `deceleration_eq` proves this formula for `q = -ä a/ȧ²`. The rounded minimum 33.74 of `16πGρ` stands as two bounds, 33.735 and 33.745, and the rounded 97.98 % as the exact fraction.
- **Theorem 6** does not ask that the domain is connected. The solution `φ` of the Neumann problem is given, as in the paper.
- **Theorem 6, balls in flat space.** `theorem_6_flat` is about any flat domain and has `∇^∂ φ = 0` as a hypothesis. `theorem_6_ball` proves this for radial `θ` on a ball of ℝ³. It and `theorem_6_radial` use the usual derivatives and integrals of ℝ³.
- **Theorem 3 (2):** `λ₁` is the infimum of the Rayleigh quotient. The paper's condition `λ₁ > 0` is not needed.
