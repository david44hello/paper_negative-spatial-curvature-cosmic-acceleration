/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness. Shortened: declarations that are not needed here are left out.
module

public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IntegralCurve.Interval
import CosmicBackreaction.External.TauCeti.Topology.FiberBundle.Separation

/-!
# Uniqueness of geodesic segments from initial data

Two geodesics on a preconnected parameter set agree if their position and velocity agree
at any one parameter, including an endpoint. The comparison takes place on the native
velocity lifts, so it also identifies their velocities without transporting tangent vectors
by hand. Only a C² metric on a C³ manifold is required for uniqueness, and the manifold may
have boundary.
When both curves are differentiable at the initial parameter, equality of their actual
velocity lifts also suffices, including at the left endpoint of a closed interval.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 4 and 10.
* The comparison uses `isMIntegralCurveOn_curveVelocityLiftWithin_iff` and the one-sided
  integral-curve uniqueness theorem `IsMIntegralCurveOn.eqOn_of_isPreconnected`.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section FiniteRegularity

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {γ δ : ℝ → M} {s : Set ℝ} {a : ℝ}

/-- The position and velocity of a geodesic on a preconnected parameter set are determined
by its position and velocity at any one parameter, even an endpoint. -/
theorem IsGeodesicCurveOn.curveVelocityLiftWithin_eqOn
    (hγ : IsGeodesicCurveOn I γ s) (hδ : IsGeodesicCurveOn I δ s)
    (hs : IsPreconnected s) (ha : a ∈ s)
    (heq : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) :
    EqOn (curveVelocityLiftWithin I γ s) (curveVelocityLiftWithin I δ s) s := by
  have hγlift := (isMIntegralCurveOn_curveVelocityLiftWithin_iff
    hγ.uniqueDiffOn hγ.contMDiffOn).2 hγ
  have hδlift := (isMIntegralCurveOn_curveVelocityLiftWithin_iff
    hδ.uniqueDiffOn hδ.contMDiffOn).2 hδ
  exact hγlift.eqOn_of_isPreconnected hδlift hs ha
    (fun _ _ ↦ contMDiff_one_geodesicSpray.contMDiffAt) heq

end FiniteRegularity

end TauCeti.Manifold
