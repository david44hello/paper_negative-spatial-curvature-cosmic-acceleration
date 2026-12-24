/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Scaling
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.LieBracket
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.IsLocalHomeomorph.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# The round sphere of radius `r`

The round `n`-sphere `Sⁿ(r)` of radius `r > 0` is the unit sphere `Sⁿ` of a real inner product
space `E` of dimension `n + 1`, carrying `r²` times its round metric. This is the metric induced by
the embedding `p ↦ r • p` of the unit sphere into `E`, whose image is the sphere of radius `r`.

Since the unit sphere has scalar curvature `n (n - 1)` and multiplying a metric by `c > 0`
multiplies its scalar curvature by `c⁻¹`, the scalar curvature of `Sⁿ(r)` is `n (n - 1) / r²`.
Hence `Sⁿ(r)` has positive scalar curvature exactly when `n ≥ 2`: the two-point sphere `S⁰` and
the circle `S¹` are flat.

Likewise the unit sphere has constant sectional curvature `1`, and multiplying a metric by `c > 0`
multiplies its sectional curvature by `c⁻¹`, so `Sⁿ(r)` has constant sectional curvature `1 / r²`.

## Main definitions

* `TauCeti.sphereRoundMetricOfRadius`: the round metric of radius `r` on the unit sphere.

## Main statements

* `TauCeti.sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul`: the round metric of radius `r`
  is induced by the embedding `p ↦ r • p`.
* `TauCeti.isConstantCurvatureTensor_sphereRoundMetricOfRadius` and
  `TauCeti.hasConstantSectionalCurvature_sphereRoundMetricOfRadius`: the round sphere of radius
  `r` has constant sectional curvature `1 / r²`.
* `TauCeti.scalarCurvature_sphereRoundMetricOfRadius`: the round `n`-sphere of radius `r` has
  scalar curvature `n (n - 1) / r²`.
* `TauCeti.ricciTensor_sphereRoundMetricOfRadius`: it is Einstein with constant `(n - 1) / r²`.
* `TauCeti.hasPositiveScalarCurvature_sphereRoundMetricOfRadius_iff`: the round `n`-sphere of
  radius `r` has positive scalar curvature if and only if `2 ≤ n`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 3 (the round sphere of radius `R`) and Chapter 8 (its curvature).
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {r : ℝ}

/-- The round metric of radius `r > 0` on the unit `n`-sphere: `r²` times the round metric. It is
the metric induced by the embedding `p ↦ r • p` onto the sphere of radius `r`; see
`sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul`. -/
def sphereRoundMetricOfRadius (r : ℝ) (hr : 0 < r) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
  ((sphereRoundMetric (E := E)).ofLE le_top).rescale (fun _ ↦ r ^ 2) contMDiff_const
    fun _ ↦ pow_pos hr 2

/-- The round metric of radius `r` is `r²` times the round inner product. -/
@[simp]
theorem sphereRoundMetricOfRadius_inner (hr : 0 < r) (p : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) p) :
    (sphereRoundMetricOfRadius r hr).inner p v w = r ^ 2 * inner ℝ v w := by
  rw [sphereRoundMetricOfRadius, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]

/-- The round sphere of radius `r` has the constant-curvature tensor with parameter `1 / r²`:
`R(w, u) v = r⁻² (⟪u, v⟫ w - ⟪w, v⟫ u)` for its metric `⟪·, ·⟫`. -/
theorem isConstantCurvatureTensor_sphereRoundMetricOfRadius (hr : 0 < r) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).IsConstantCurvatureTensor (r ^ 2)⁻¹ := by
  rw [sphereRoundMetricOfRadius,
    ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff _ (pow_pos hr 2),
    mul_inv_cancel₀ (pow_pos hr 2).ne']
  exact isConstantCurvatureTensor_sphereRoundMetric_ofLE

/-- **Sectional curvature of the round sphere.** The round sphere of radius `r` has constant
sectional curvature `1 / r²`. -/
theorem hasConstantSectionalCurvature_sphereRoundMetricOfRadius (hr : 0 < r) :
    letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
    CovariantDerivative.HasConstantSectionalCurvature
      (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)) (r ^ 2)⁻¹ :=
  letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
  CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub _ _ _
    (ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _
      (isConstantCurvatureTensor_sphereRoundMetricOfRadius hr))

end TauCeti
