/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Scaling
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# Curvature of a metric restricted to an open submanifold

Let `g` be a smooth Riemannian metric on `M` and `U ⊆ M` an open set. The inclusion
`U → M` is a local Riemannian isometry from the restricted metric `g|_U`
(`Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace`) to `g`, so every curvature quantity
of `g|_U` at `x ∈ U` is that of `g` at `x`. In particular `Scal(g|_U) = Scal(g)` on `U`.

Consequently scalar curvature and the full curvature norm are local in the metric. Two metrics
that agree near a point have the same scalar curvature and curvature norm there. Constructions
that alter a metric away from an open set can use these comparisons to keep their curvature
estimates on that set.

Likewise, the restriction of a metric on `M × ℝ` to the manifold with boundary `M × [a, b]`
(`Bundle.ContMDiffRiemannianMetric.restrictIcc`) is a pullback along a map with invertible
differential, so its scalar curvature at `(x, t)` is that of the metric at `(x, t)`.

## Main results

* `TauCeti.IsLocalRiemannianIsometry.subtype_val` and
  `TauCeti.IsLocalRiemannianIsometry.inclusion`: the inclusions of open submanifolds equipped
  with `TauCeti.Manifold.instRiemannianBundleOpen` are local Riemannian isometries.
* `TauCeti.RiemannianIsometry.inner_mfderiv_liftOpens`: reading a smooth Riemannian isometry
  between open submanifolds as an ambient partial diffeomorphism preserves tangent-space inner
  products on the domain open set.
* `TauCeti.exists_riemannianIsometry_ball_of_inner_mfderiv_eq`: a smooth map into an inner-product
  space `F` whose differential is a linear isometry near an interior point restricts to a smooth
  `RiemannianIsometry` from an open submanifold onto an open ball around `0 : F`.
* `Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_restrictOpenTangentSpace`: the
  inclusion of an open submanifold is a local Riemannian isometry from the restricted metric.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_restrictOpenTangentSpace`: the scalar
  curvature of the restricted metric is the scalar curvature of the metric.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_of_eventually_inner_eq`: metrics that agree
  near a point have the same scalar curvature at `x`.
* `Bundle.ContMDiffRiemannianMetric.eqOn_scalarCurvature`: metrics that agree on an open set have
  the same scalar curvature on it.
* `Bundle.ContMDiffRiemannianMetric.riemannCurvatureNorm_restrictOpenTangentSpace` and
  `Bundle.ContMDiffRiemannianMetric.eqOn_riemannCurvatureNorm`: open restriction preserves the
  full curvature norm and gives equality of the norms wherever two metrics agree on an open set.
* `curvatureTensor_leviCivitaConnection_restrictOpenTangentSpace_eq_zero_iff` (in
  `Bundle.ContMDiffRiemannianMetric`): vanishing of the curvature tensor is preserved and reflected
  on an open submanifold.
* `curvatureTensor_leviCivitaConnection_eq_of_eventually_inner_eq` (in
  `Bundle.ContMDiffRiemannianMetric`): metrics that agree near a point have the same Levi-Civita
  curvature tensor there.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_restrictIcc`: restriction to `M × [a, b]`
  preserves scalar curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (local isometries) and Proposition 7.6 (naturality of the curvature tensor).
-/

public section

open Bundle Manifold Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

open scoped TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion `Opens.inclusion h : U → V` between nested open submanifolds, each equipped with
the restricted Riemannian bundle `TauCeti.Manifold.instRiemannianBundleOpen`, is a local
Riemannian isometry. -/
theorem IsLocalRiemannianIsometry.inclusion
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {U V : Opens M} (h : U ≤ V) :
    IsLocalRiemannianIsometry I I (Opens.inclusion h) where
  contMDiff := contMDiff_inclusion h
  isInvertible_mfderiv x :=
    ⟨(Manifold.tangentSpaceOpenEquiv (I := I) x).trans
      (Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion h x)).symm, by
      ext v
      apply (Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion h x)).injective
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply] using
        (Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply h x v).symm⟩
  inner_mfderiv x v w := by
    rw [Manifold.inner_tangentSpace_open V, Manifold.inner_tangentSpace_open U,
      Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply,
      Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply]

end TauCeti

