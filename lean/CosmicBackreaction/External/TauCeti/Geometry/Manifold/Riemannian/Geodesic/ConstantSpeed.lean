/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Constant speed of geodesics

A geodesic has constant speed on every preconnected parameter set, and hence on each connected
component of an arbitrary parameter set. We first prove that the inner product of its within-set
velocity with itself is constant, by differentiating it with the within-set metric-product rule
and using the geodesic equation. Taking square roots gives the usual
constant-speed statement. On an open set this velocity agrees with the unrestricted
`curveVelocity` by `curveVelocityWithin_of_mem_nhds`; the all-time specializations below are stated
directly with `curveVelocity`.

## Main results

* `TauCeti.Manifold.IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq`: squared speed is constant
  on a preconnected parameter set.
* `TauCeti.Manifold.IsGeodesicCurveOn.norm_curveVelocityWithin_eq`: speed is constant there.
* `TauCeti.Manifold.IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq_of_mem_connectedComponentIn`
  and `TauCeti.Manifold.IsGeodesicCurveOn.norm_curveVelocityWithin_eq_of_mem_connectedComponentIn`:
  on an arbitrary parameter set, squared speed and speed are constant on each connected
  component.
* `TauCeti.Manifold.IsGeodesicCurveOn.energy_eq`: the energy of a geodesic segment is
  `(b - a) ‖curveVelocityWithin I γ s a‖² / 2`, on any parameter set `s` containing the segment.
* `TauCeti.Manifold.IsGeodesicCurve.inner_curveVelocity_self_eq`: an all-time geodesic has the
  same squared speed at any two parameters.
* `TauCeti.Manifold.IsGeodesicCurve.norm_curveVelocity_eq`: an all-time geodesic has the same
  speed at any two parameters.
* `TauCeti.Manifold.IsGeodesicCurve.energy_eq`: the energy of an all-time geodesic between `a`
  and `b` is `(b - a) ‖curveVelocity I γ a‖² / 2`.
* `TauCeti.Manifold.inner_curveVelocity_maximalGeodesic_self`: on its maximal interval, the
  squared speed of a maximal geodesic is that of its initial velocity.
* `TauCeti.Manifold.norm_curveVelocity_maximalGeodesic`: on its maximal interval, its speed
  is the norm of the initial velocity.
* `TauCeti.Manifold.curveVelocity_maximalGeodesic_eq_zero`: on its maximal interval, velocity
  vanishes exactly when the initial velocity vanishes.
* `TauCeti.Manifold.curveVelocity_maximalGeodesic_ne_zero`: its velocity vanishes nowhere on
  its maximal interval when its initial velocity is nonzero.
* `TauCeti.Manifold.energy_maximalGeodesic`: hence its energy between two parameters of its
  maximal interval is `(b - a) ‖v‖² / 2`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 3, §2.
* The proof follows the organization of
  `DoCarmoLib/Riemannian/Geodesic/HopfRinow/ConstantSpeed.lean` in the Apache-2.0
  [frenzymath/Poincare-Conjecture](https://github.com/frenzymath/Poincare-Conjecture)
  repository, revision 24f32e4d600878bfaac6bc2f2f9324175571c321, using Tau Ceti's
  set-aware geodesic predicate and Mathlib's Riemannian norm.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ}

/-- Squared speed is constant along a geodesic. On a preconnected parameter set, the inner product
of the within-set velocity with itself has the same value at every two parameters. On an open set
this velocity agrees with the unrestricted `curveVelocity` by
`curveVelocityWithin_of_mem_nhds`. -/
theorem IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq
    (h : IsGeodesicCurveOn I γ s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    inner ℝ (curveVelocityWithin I γ s a) (curveVelocityWithin I γ s a) =
      inner ℝ (curveVelocityWithin I γ s b) (curveVelocityWithin I γ s b) := by
  have hmetric := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  apply hconn.ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ)
    (f := fun t : ℝ ↦
      inner ℝ (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t))
  · intro t ht
    have hcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn
      h.contMDiffOn ht (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    exact hmetric.differentiableWithinAt_inner (h.mdifferentiableOn t ht) hcoord hcoord
  · intro t ht
    have hcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn
      h.contMDiffOn ht (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hprod := hmetric.hasDerivWithinAt_inner_alongCurveWithin
      (h.mdifferentiableOn t ht) hcoord hcoord
    have hderiv : HasDerivWithinAt (fun r ↦
        inner ℝ (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r)) 0 s t :=
      hprod.congr_deriv (by
        rw [← accelerationWithin_def, h.accelerationWithin_eq_zero t ht]
        simp)
    simpa using hderiv.hasFDerivWithinAt.fderivWithin (h.uniqueDiffOn t ht)
  · exact ha
  · exact hb

/-- A geodesic has constant speed. On a preconnected parameter set, the norm of its within-set
velocity has the same value at every two parameters. On an open set this velocity agrees with the
unrestricted `curveVelocity` by `curveVelocityWithin_of_mem_nhds`. -/
theorem IsGeodesicCurveOn.norm_curveVelocityWithin_eq
    (h : IsGeodesicCurveOn I γ s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖curveVelocityWithin I γ s a‖ = ‖curveVelocityWithin I γ s b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    h.inner_curveVelocityWithin_self_eq hconn ha hb]

/-- An all-time geodesic has the same speed, expressed using the unrestricted `curveVelocity`, at
every two parameters. -/
theorem IsGeodesicCurve.norm_curveVelocity_eq
    (h : IsGeodesicCurve I γ) (a b : ℝ) :
    ‖curveVelocity I γ a‖ = ‖curveVelocity I γ b‖ := by
  simpa only [curveVelocityWithin_univ] using
    IsGeodesicCurveOn.norm_curveVelocityWithin_eq
      ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr h) isPreconnected_univ
      (Set.mem_univ a) (Set.mem_univ b)

end TauCeti.Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The squared speed of a maximal geodesic equals the squared norm of its initial velocity at
every point of its maximal interval. -/
theorem inner_curveVelocity_maximalGeodesic_self [T2Space M]
    {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    inner ℝ (curveVelocity I (maximalGeodesic I M p v) t)
        (curveVelocity I (maximalGeodesic I M p v) t) = inner ℝ v v := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v
  have hsquared := hgeo.isGeodesicCurveOn.inner_curveVelocityWithin_self_eq
    isPreconnected_geodesicInterval ht zero_mem_geodesicInterval
  have ht_nhds := isOpen_geodesicInterval.mem_nhds ht
  have hzero_nhds := isOpen_geodesicInterval.mem_nhds
    (zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := v))
  rw [curveVelocityWithin_of_mem_nhds ht_nhds,
    curveVelocityWithin_of_mem_nhds hzero_nhds] at hsquared
  have hinitial := congrArg (fun z : TangentBundle I M ↦ inner ℝ z.snd z.snd) hgeo.initial_eq
  rw [curveVelocityWithin_of_mem_nhds hzero_nhds] at hinitial
  exact hsquared.trans hinitial

end TauCeti.Manifold

end
