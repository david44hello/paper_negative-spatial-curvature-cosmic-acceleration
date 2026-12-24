/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.MeanValue
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Tangential and normal Jacobi fields

Along a geodesic `γ` the velocity field `γ'` is parallel and `R(γ', γ')γ' = 0`, so every field
`(α + β t) γ'(t)` is a Jacobi field. These are the *tangential* Jacobi fields. Conversely, the
component of an arbitrary Jacobi field `J` along the geodesic is affine in the parameter: from
`D²J = -R(J, γ')γ'` and the skew-symmetry of `⟨R(J, γ')·, ·⟩` the function `⟨DJ, γ'⟩` is
constant, hence

`⟨J(t), γ'(t)⟩ = ⟨J(a), γ'(a)⟩ + (t - a) ⟨DJ(a), γ'(a)⟩`

on every preconnected parameter set. Since a geodesic has constant speed, the orthogonal
projection of `J` onto the line spanned by `γ'` is therefore a tangential Jacobi field, and the
remaining component `J - proj J` is a Jacobi field orthogonal to `γ'`. This splits the Jacobi
fields along a geodesic into tangential fields, which only reparametrize the geodesic, and normal
fields, which carry its geometry.

For a constant geodesic the velocity vanishes, every tangential field is zero and the splitting
is trivial; the statements below need no nonconstancy hypothesis. A Jacobi field is normal
everywhere exactly when it and its covariant derivative are orthogonal to `γ'` at one parameter.

## Main results

* `TauCeti.Manifold.IsGeodesicCurveOn.isJacobiFieldOn_affine_smul_curveVelocityWithin`: the fields
  `(α + β t) γ'(t)` are Jacobi fields.
* `TauCeti.Manifold.IsJacobiFieldOn.inner_alongCurveWithin_curveVelocityWithin_eq`: `⟨DJ, γ'⟩` is
  constant along the geodesic.
* `TauCeti.Manifold.IsJacobiFieldOn.inner_curveVelocityWithin_eq`: `⟨J, γ'⟩` is affine in the
  parameter.
* `TauCeti.Manifold.IsJacobiFieldOn.forall_inner_curveVelocityWithin_eq_zero_iff`: a Jacobi field is
  normal everywhere if and only if `J` and `DJ` are normal at one parameter.
* `TauCeti.Manifold.IsJacobiFieldOn.starProjection_singleton_eq`: the orthogonal projection of a
  Jacobi field onto the velocity line is `(α + β t) γ'(t)` with explicit coefficients.
* `TauCeti.Manifold.IsGeodesicCurveOn.alongCurveWithin_starProjection_singleton` and
  `TauCeti.Manifold.IsGeodesicCurveOn.alongCurveWithin_sub_starProjection_singleton`: covariant
  differentiation preserves the tangential and normal splitting.
* `TauCeti.Manifold.IsJacobiFieldOn.isJacobiFieldOn_starProjection_singleton` and
  `TauCeti.Manifold.IsJacobiFieldOn.isJacobiFieldOn_sub_starProjection_singleton`: the tangential
  and normal components of a Jacobi field are Jacobi fields.
* `TauCeti.Manifold.IsJacobiFieldOn.exists_eq_affine_smul_add`: every Jacobi field is a tangential
  Jacobi field `(α + β t) γ'(t)` plus a Jacobi field orthogonal to `γ'`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 10 (tangential and normal Jacobi fields, Proposition 10.7 and Corollary 10.8).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Chapter 5, Proposition 3.6.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {J : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a t : ℝ}

/-- The derivative of `⟨DJ, γ'⟩` vanishes: `D²J = -R(J, γ')γ'` is orthogonal to `γ'` and `γ'` is
parallel. -/
private theorem IsJacobiFieldOn.hasDerivWithinAt_inner_alongCurveWithin_curveVelocityWithin
    (hJ : IsJacobiFieldOn I γ J s) (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s r)
      (curveVelocityWithin I γ s r)) 0 s t := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ := hJ.isGeodesicCurveOn
  have hprod := hm.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn t ht)
    (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin ht)
    (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn hγ.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  refine hprod.congr_deriv ?_
  rw [hJ.alongCurveWithin_alongCurveWithin_eq ht, ← accelerationWithin_def,
    hγ.accelerationWithin_eq_zero t ht, inner_neg_left, inner_zero_right,
    hm.inner_curvatureTensor_self_eq_zero (γ t) (J t) (curveVelocityWithin I γ s t)
      (curveVelocityWithin I γ s t), neg_zero, add_zero]

/-- The derivative of `⟨J, γ'⟩` is `⟨DJ, γ'⟩`, since `γ'` is parallel. -/
private theorem IsJacobiFieldOn.hasDerivWithinAt_inner_curveVelocityWithin
    (hJ : IsJacobiFieldOn I γ J s) (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ inner ℝ (J r) (curveVelocityWithin I γ s r))
      (inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s t)
        (curveVelocityWithin I γ s t)) s t := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ := hJ.isGeodesicCurveOn
  have hprod := hm.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn t ht)
    (hJ.differentiableWithinAt_sectionCoord ht)
    (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn hγ.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  refine hprod.congr_deriv ?_
  rw [← accelerationWithin_def, hγ.accelerationWithin_eq_zero t ht, inner_zero_right, add_zero]

/-- The inner product of the covariant derivative of a Jacobi field with the velocity of its
geodesic is constant on a preconnected parameter set. -/
theorem IsJacobiFieldOn.inner_alongCurveWithin_curveVelocityWithin_eq
    (hJ : IsJacobiFieldOn I γ J s) (hs : IsPreconnected s) {b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s a) (curveVelocityWithin I γ s a) =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s b)
        (curveVelocityWithin I γ s b) := by
  exact (IsPreconnected.eq_of_hasDerivWithinAt_zero hs
    (fun r hr ↦ hJ.hasDerivWithinAt_inner_alongCurveWithin_curveVelocityWithin hr) hb ha).symm

/-- **The tangential component of a Jacobi field is affine.** On a preconnected parameter set,
`⟨J(t), γ'(t)⟩ = ⟨J(a), γ'(a)⟩ + (t - a) ⟨DJ(a), γ'(a)⟩`. -/
theorem IsJacobiFieldOn.inner_curveVelocityWithin_eq
    (hJ : IsJacobiFieldOn I γ J s) (hs : IsPreconnected s) (ha : a ∈ s) (ht : t ∈ s) :
    inner ℝ (J t) (curveVelocityWithin I γ s t) =
      inner ℝ (J a) (curveVelocityWithin I γ s a) +
        (t - a) * inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s a)
          (curveVelocityWithin I γ s a) := by
  set c := inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s a)
    (curveVelocityWithin I γ s a)
  have hderiv : ∀ r ∈ s, HasDerivWithinAt
      (fun r ↦ inner ℝ (J r) (curveVelocityWithin I γ s r) - (r - a) * c) 0 s r := by
    intro r hr
    have h₁ := hJ.hasDerivWithinAt_inner_curveVelocityWithin hr
    rw [hJ.inner_alongCurveWithin_curveVelocityWithin_eq hs hr ha] at h₁
    exact (h₁.sub (((hasDerivAt_id' r).sub_const a).mul_const c).hasDerivWithinAt).congr_deriv
      (by simp [c])
  have h := IsPreconnected.eq_of_hasDerivWithinAt_zero hs hderiv ha ht
  simp only [sub_self, zero_mul, sub_zero] at h
  linarith

/-- **Normal Jacobi fields.** A Jacobi field on a preconnected parameter set is orthogonal to the
velocity of its geodesic everywhere if and only if the field and its covariant derivative are
orthogonal to the velocity at one parameter. -/
theorem IsJacobiFieldOn.forall_inner_curveVelocityWithin_eq_zero_iff
    (hJ : IsJacobiFieldOn I γ J s) (hs : IsPreconnected s) (ha : a ∈ s) :
    (∀ t ∈ s, inner ℝ (J t) (curveVelocityWithin I γ s t) = 0) ↔
      inner ℝ (J a) (curveVelocityWithin I γ s a) = 0 ∧
        inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ J s a)
          (curveVelocityWithin I γ s a) = 0 := by
  refine ⟨fun h ↦ ⟨h a ha, ?_⟩, fun ⟨h₀, h₁⟩ t ht ↦ by
    rw [hJ.inner_curveVelocityWithin_eq hs ha ht, h₀, h₁, mul_zero, add_zero]⟩
  have hzero : HasDerivWithinAt (fun r ↦ inner ℝ (J r) (curveVelocityWithin I γ s r)) 0 s a :=
    (hasDerivWithinAt_const a s (0 : ℝ)).congr_of_mem (fun r hr ↦ h r hr) ha
  exact (hJ.uniqueDiffOn a ha).eq_deriv _ (hJ.hasDerivWithinAt_inner_curveVelocityWithin ha) hzero

end TauCeti.Manifold
