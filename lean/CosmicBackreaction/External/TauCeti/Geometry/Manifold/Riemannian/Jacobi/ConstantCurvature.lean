/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Jacobi.ConstantCurvature. Shortened: declarations that are not needed here are left out.
module

import Mathlib.Analysis.SpecialFunctions.Sqrt
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import CosmicBackreaction.External.TauCeti.Analysis.ODE.Wronskian
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Jacobi fields in constant curvature

Along a geodesic `γ` whose points all have sectional curvature `κ`, the curvature term of the
Jacobi equation acts on fields orthogonal to the velocity as multiplication by `κ |γ'|²`, so a
normal Jacobi field satisfies `D²J = -λ J` with the constant `λ = κ |γ'|²`. This file solves that
equation explicitly, without assuming parallel frames along `γ`.

If `φ` solves the scalar equation `φ'' = -λ φ`, then `φ' J - φ DJ` is parallel along `γ`. Taking
the fundamental pair `φ, ψ` of solutions with `φ(a) = 0, φ'(a) = 1` and `ψ(a) = 1, ψ'(a) = 0`, the
scalar Wronskian `ψ φ' - φ ψ'` is identically one, so every normal Jacobi field is

`J(t) = ψ(t) P(t) + φ(t) Q(t)`

with `P` and `Q` parallel, `P(a) = J(a)` and `Q(a) = DJ(a)`. For `λ > 0`, `λ = 0` and `λ < 0` the
pair is `(sin, cos)`, `(t, 1)` and `(sinh, cosh)` after rescaling. Since parallel fields keep their
inner products, this determines `|J|` from the initial data.

For `κ > 0` and a geodesic of speed `c > 0`, a normal Jacobi field vanishing at `a` has
`|J(t)| = |sin(√κ c (t - a))| / (√κ c) · |DJ(a)|`. It vanishes again at `a + π / (√κ c)`, and a
nonzero one does not vanish strictly in between. Absence of two zeros in nonpositive curvature,
without constancy or normality assumptions, is proved in `Jacobi.Convexity`.

## Main results

* `TauCeti.Manifold.IsJacobiFieldOn.alongCurveWithin_alongCurveWithin_eq_neg_smul`: the Jacobi
  equation of a normal field at a point of sectional curvature `κ`.
* `TauCeti.Manifold.IsJacobiFieldOn.alongCurveWithin_smul_sub_smul_eq_zero`: the parallel field
  `φ' J - φ DJ`.
* `TauCeti.Manifold.IsJacobiFieldOn.exists_eq_smul_add_smul`: the decomposition
  `J = ψ P + φ Q` with parallel `P`, `Q`.
* `TauCeti.Manifold.IsJacobiFieldOn.norm_sq_eq` and
  `TauCeti.Manifold.IsJacobiFieldOn.norm_eq_abs_mul_norm`: the resulting formulas for `|J(t)|`.
* `TauCeti.Manifold.IsJacobiFieldOn.norm_eq_abs_sin_mul_norm`,
  `TauCeti.Manifold.IsJacobiFieldOn.apply_add_pi_div_eq_zero` and
  `TauCeti.Manifold.IsJacobiFieldOn.apply_eq_zero_iff_of_abs_sub_lt`: conjugate points in positive
  curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 10 (Jacobi fields and conjugate points in constant curvature).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), Chapter 5, Section 2 (Jacobi fields
  on manifolds of constant curvature).
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold InnerProductSpace Real

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a t κ : ℝ}

/-- At a point of sectional curvature `κ`, the Jacobi equation for a field orthogonal to the
velocity reads `D²J = -κ |γ'|² J`. -/
theorem IsJacobiFieldOn.alongCurveWithin_alongCurveWithin_eq_neg_smul
    (h : IsJacobiFieldOn I γ V s) (ht : t ∈ s)
    (hκ : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (γ t) κ)
    (hV : ⟪V t, curveVelocityWithin I γ s t⟫_ℝ = 0) :
    alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ V s) s t =
      -((κ * ‖curveVelocityWithin I γ s t‖ ^ 2) • V t) := by
  rw [h.alongCurveWithin_alongCurveWithin_eq ht,
    hκ.curvatureTensor_apply_self_of_inner_eq_zero (torsion_leviCivitaConnection_eq_zero I) hV]

/-- The combination `f J - g DJ` of a Jacobi field and its covariant derivative, with
differentiable coefficients, has differentiable coordinate readings. -/
private theorem IsJacobiFieldOn.differentiableWithinAt_sectionCoord_smul_sub_smul
    (h : IsJacobiFieldOn I γ V s) (ht : t ∈ s) {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ
      (fun r ↦ f r • V r - g r • alongCurveWithin (leviCivitaConnection I M) γ V s r)
        (γ t)) s t := by
  have hcoord : sectionCoord ℝ (F := E) γ
      (fun r ↦ f r • V r - g r • alongCurveWithin (leviCivitaConnection I M) γ V s r) (γ t) =
      fun r ↦ f r • sectionCoord ℝ (F := E) γ V (γ t) r - g r • sectionCoord ℝ (F := E) γ
        (alongCurveWithin (leviCivitaConnection I M) γ V s) (γ t) r := by
    funext r
    simp only [sectionCoord_apply, map_sub, map_smul]
  rw [hcoord]
  exact (hf.differentiableWithinAt.smul (h.differentiableWithinAt_sectionCoord ht)).sub
    (hg.differentiableWithinAt.smul (h.differentiableWithinAt_sectionCoord_alongCurveWithin ht))

/-- **Parallel combinations of a normal Jacobi field.** On a preconnected parameter set along
which the sectional curvature is `κ`, let `J` be a Jacobi field orthogonal to the velocity and let
`φ` solve `φ'' = -κ |γ'|² φ`, the speed being constant. Then `φ' J - φ DJ` is parallel. -/
theorem IsJacobiFieldOn.alongCurveWithin_smul_sub_smul_eq_zero
    (h : IsJacobiFieldOn I γ V s) (hs : IsPreconnected s) (ha : a ∈ s)
    (hκ : ∀ t ∈ s, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (γ t) κ)
    (hV : ∀ t ∈ s, ⟪V t, curveVelocityWithin I γ s t⟫_ℝ = 0) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (-(κ * ‖curveVelocityWithin I γ s a‖ ^ 2) * φ t) t)
    (ht : t ∈ s) :
    alongCurveWithin (leviCivitaConnection I M) γ
      (fun r ↦ φ' r • V r - φ r • alongCurveWithin (leviCivitaConnection I M) γ V s r) s t =
        0 := by
  set c := κ * ‖curveVelocityWithin I γ s a‖ ^ 2
  have hc : κ * ‖curveVelocityWithin I γ s t‖ ^ 2 = c := by
    rw [h.isGeodesicCurveOn.norm_curveVelocityWithin_eq hs ht ha]
  have hu := h.uniqueDiffOn t ht
  have hneg : derivWithin (fun r ↦ -φ r) s t = -φ' t := (hφ t).neg.hasDerivWithinAt.derivWithin hu
  have hfun : (fun r ↦ φ' r • V r - φ r • alongCurveWithin (leviCivitaConnection I M) γ V s r) =
      fun r ↦ φ' r • V r +
        (fun r ↦ -φ r) r • alongCurveWithin (leviCivitaConnection I M) γ V s r := by
    funext r
    rw [neg_smul, sub_eq_add_neg]
  have h₁ : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ φ' r • V r) (γ t)) s t := by
    rw [sectionCoord_fun_smul]
    exact (hφ' t).differentiableAt.differentiableWithinAt.smul
      (h.differentiableWithinAt_sectionCoord ht)
  have h₂ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ (fun r ↦ -φ r) r •
      alongCurveWithin (leviCivitaConnection I M) γ V s r) (γ t)) s t := by
    rw [sectionCoord_fun_smul]
    exact (hφ t).differentiableAt.neg.differentiableWithinAt.smul
      (h.differentiableWithinAt_sectionCoord_alongCurveWithin ht)
  rw [hfun, alongCurveWithin_add _ γ _ _ s h₁ h₂,
    alongCurveWithin_smul _ γ _ _ s (hφ' t).differentiableAt.differentiableWithinAt
      (h.differentiableWithinAt_sectionCoord ht),
    alongCurveWithin_smul _ γ _ (fun r ↦ -φ r) s (hφ t).differentiableAt.neg.differentiableWithinAt
      (h.differentiableWithinAt_sectionCoord_alongCurveWithin ht),
    (hφ' t).hasDerivWithinAt.derivWithin hu, hneg,
    h.alongCurveWithin_alongCurveWithin_eq_neg_smul ht (hκ t ht) (hV t ht), hc]
  module

/-- **The length of a normal Jacobi field in constant curvature.** Under the hypotheses of
`IsJacobiFieldOn.exists_eq_smul_add_smul`,
`|J(t)|² = ψ(t)² |J(a)|² + 2 ψ(t) φ(t) ⟨J(a), DJ(a)⟩ + φ(t)² |DJ(a)|²`. -/
theorem IsJacobiFieldOn.norm_sq_eq
    (h : IsJacobiFieldOn I γ V s) (hs : IsPreconnected s) (ha : a ∈ s)
    (hκ : ∀ t ∈ s, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (γ t) κ)
    (hV : ∀ t ∈ s, ⟪V t, curveVelocityWithin I γ s t⟫_ℝ = 0) {φ φ' ψ ψ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (-(κ * ‖curveVelocityWithin I γ s a‖ ^ 2) * φ t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hψ' : ∀ t, HasDerivAt ψ' (-(κ * ‖curveVelocityWithin I γ s a‖ ^ 2) * ψ t) t)
    (hφa : φ a = 0) (hφ'a : φ' a = 1) (hψa : ψ a = 1) (hψ'a : ψ' a = 0) (ht : t ∈ s) :
    ‖V t‖ ^ 2 = ψ t ^ 2 * ‖V a‖ ^ 2 +
      2 * (ψ t * φ t) * ⟪V a, alongCurveWithin (leviCivitaConnection I M) γ V s a⟫_ℝ +
        φ t ^ 2 * ‖alongCurveWithin (leviCivitaConnection I M) γ V s a‖ ^ 2 := by
  have hP := fun t (ht : t ∈ s) ↦ h.alongCurveWithin_smul_sub_smul_eq_zero hs ha hκ hV hφ hφ' ht
  have hQ := fun t (ht : t ∈ s) ↦ h.alongCurveWithin_smul_sub_smul_eq_zero hs ha hκ hV hψ hψ' ht
  have hPd := fun t (ht : t ∈ s) ↦ h.differentiableWithinAt_sectionCoord_smul_sub_smul ht
    (hφ' t).differentiableAt (hφ t).differentiableAt
  have hQd := fun t (ht : t ∈ s) ↦ h.differentiableWithinAt_sectionCoord_smul_sub_smul ht
    (hψ' t).differentiableAt (hψ t).differentiableAt
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ := h.isGeodesicCurveOn.mdifferentiableOn
  -- The parallel fields `P = φ' J - φ DJ` and `Q = ψ' J - ψ DJ` keep their inner products.
  have hPP := hm.inner_eq_of_alongCurveWithin_eq_zero hs hγ hPd hPd hP hP ht ha
  have hPQ := hm.inner_eq_of_alongCurveWithin_eq_zero hs hγ hPd hQd hP hQ ht ha
  have hQQ := hm.inner_eq_of_alongCurveWithin_eq_zero hs hγ hQd hQd hQ hQ ht ha
  simp only [hφa, hφ'a, hψa, hψ'a, zero_smul, one_smul, sub_zero, zero_sub] at hPP hPQ hQQ
  have hw := wronskian_eq_one_of_hasDerivAt hφ hφ' hψ hψ' hφa hφ'a hψa t
  have hVt : V t = ψ t • (φ' t • V t - φ t • alongCurveWithin (leviCivitaConnection I M) γ V s t) -
      φ t • (ψ' t • V t - ψ t • alongCurveWithin (leviCivitaConnection I M) γ V s t) := by
    calc V t = (ψ t * φ' t - φ t * ψ' t) • V t := by rw [hw, one_smul]
      _ = _ := by module
  set p := φ' t • V t - φ t • alongCurveWithin (leviCivitaConnection I M) γ V s t
  set q := ψ' t • V t - ψ t • alongCurveWithin (leviCivitaConnection I M) γ V s t
  rw [hVt, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hPP, real_inner_comm p q, hPQ, hQQ, inner_neg_left, inner_neg_right, neg_neg]
  ring

end TauCeti.Manifold
