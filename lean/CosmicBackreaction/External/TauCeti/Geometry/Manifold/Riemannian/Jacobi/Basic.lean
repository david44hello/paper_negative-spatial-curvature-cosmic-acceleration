/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic. Shortened: declarations that are not needed here are left out.
module

import Mathlib.Analysis.Calculus.MeanValue
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Jacobi fields and their conserved Wronskian

A Jacobi field is a `C²` tangent field along a geodesic satisfying
`D²J + R(J, γ')γ' = 0`. Both derivatives are the native covariant derivatives within
the stated parameter set, so closed nondegenerate intervals are allowed. The section
retains its original tangent-space fibres and is not required to extend to an ambient field.

The Jacobi equation is linear, is unchanged by restriction to sets with unique derivatives,
and depends only on the curve and tangent-bundle lift on its parameter set. For two solutions,
the Wronskian `⟨DJ, K⟩ - ⟨J, DK⟩` is constant on every preconnected parameter set. This
conservation law is the bilinear identity underlying the symmetry of the geodesic index form.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 10 (Jacobi fields and the Wronskian identity).
-/

public section

open Bundle CovariantDerivative Filter Set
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
  {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s u : Set ℝ} {t : ℝ}

variable (I γ V s) in
/-- A `C²` Jacobi field along a geodesic on `s`, for the Levi-Civita connection.
The geodesic supplies the unique-derivative hypothesis on the parameter set. -/
structure IsJacobiFieldOn : Prop where
  /-- The base curve is a geodesic on the parameter set. -/
  isGeodesicCurveOn : IsGeodesicCurveOn I γ s
  /-- The section is `C²` as a map to the tangent bundle. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
    (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s
  /-- The Jacobi equation, with the convention `R(X,Y)Z = [∇_X,∇_Y]Z - ∇_[X,Y]Z`. -/
  equation : ∀ r ∈ s,
    alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ V s) s r +
      (leviCivitaConnection I M).curvatureTensor (γ r) (V r)
        (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r) = 0

/-- The parameter set of a Jacobi field has unique derivatives. -/
theorem IsJacobiFieldOn.uniqueDiffOn (h : IsJacobiFieldOn I γ V s) : UniqueDiffOn ℝ s :=
  h.isGeodesicCurveOn.uniqueDiffOn

/-- The coordinate reading of a Jacobi field is differentiable within its parameter set. -/
theorem IsJacobiFieldOn.differentiableWithinAt_sectionCoord
    (h : IsJacobiFieldOn I γ V s) (ht : t ∈ s) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord γ V
    ((h.contMDiffOn t ht).mdifferentiableWithinAt (by norm_num))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

/-- The covariant derivative has differentiable coordinate readings within the parameter set. -/
theorem IsJacobiFieldOn.differentiableWithinAt_sectionCoord_alongCurveWithin
    (h : IsJacobiFieldOn I γ V s) (ht : t ∈ s) :
    DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (alongCurveWithin (leviCivitaConnection I M) γ V s) (γ t)) s t :=
  differentiableWithinAt_sectionCoord_alongCurveWithin_leviCivitaConnection
    h.uniqueDiffOn (h.contMDiffOn t ht) ht

/-- The Jacobi equation solved for the second covariant derivative. -/
theorem IsJacobiFieldOn.alongCurveWithin_alongCurveWithin_eq
    (h : IsJacobiFieldOn I γ V s) (ht : t ∈ s) :
    alongCurveWithin (leviCivitaConnection I M) γ
        (alongCurveWithin (leviCivitaConnection I M) γ V s) s t =
      -(leviCivitaConnection I M).curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) :=
  eq_neg_of_add_eq_zero_left (h.equation t ht)

/-- Being a Jacobi field on `s` depends only on the curve and the tangent-bundle lift of the field
on `s`. This transports Jacobi fields across curves that agree on `s`, such as a geodesic and its
reparametrized maximal geodesic. -/
theorem IsJacobiFieldOn.congr_totalSpace
    {δ : ℝ → M} {W : ∀ t, TangentSpace I (δ t)}
    (h : IsJacobiFieldOn I γ V s)
    (hEq : ∀ r ∈ s, TotalSpace.mk' E (δ r) (W r) = TotalSpace.mk' E (γ r) (V r)) :
    IsJacobiFieldOn I δ W s := by
  let cov := leviCivitaConnection I M
  have hcurve : EqOn δ γ s := fun r hr ↦ congrArg TotalSpace.proj (hEq r hr)
  have hheq : ∀ r ∈ s, HEq (W r) (V r) := fun r hr ↦ (TotalSpace.ext_iff.mp (hEq r hr)).2
  have hfirst : ∀ r ∈ s,
      HEq (alongCurveWithin cov δ W s r) (alongCurveWithin cov γ V s r) := fun r hr ↦
    alongCurveWithin_congr_heq cov W (hcurve.eventuallyEq_of_mem self_mem_nhdsWithin)
      (hcurve hr) (mem_of_superset self_mem_nhdsWithin hheq) (hheq r hr)
  refine ⟨h.isGeodesicCurveOn.congr hcurve, h.contMDiffOn.congr hEq, fun r hr ↦ ?_⟩
  have hsecond : HEq (alongCurveWithin cov δ (alongCurveWithin cov δ W s) s r)
      (alongCurveWithin cov γ (alongCurveWithin cov γ V s) s r) :=
    alongCurveWithin_congr_heq cov (alongCurveWithin cov δ W s)
      (hcurve.eventuallyEq_of_mem self_mem_nhdsWithin) (hcurve hr)
      (mem_of_superset self_mem_nhdsWithin hfirst) (hfirst r hr)
  have hvel : HEq (curveVelocityWithin I δ s r) (curveVelocityWithin I γ s r) := by
    have hlift := (hcurve.eventuallyEq_of_mem self_mem_nhdsWithin).curveVelocityLiftWithin_eq
      (I := I) (hcurve hr)
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift
    exact (TotalSpace.ext_iff.mp hlift).2
  have hpt : δ r = γ r := hcurve hr
  have hwv : HEq (W r) (V r) := hheq r hr
  have heq_r := h.equation r hr
  generalize alongCurveWithin cov δ (alongCurveWithin cov δ W s) s r = d₂W at hsecond ⊢
  generalize alongCurveWithin cov γ (alongCurveWithin cov γ V s) s r = d₂V at hsecond heq_r
  generalize curveVelocityWithin I δ s r = uδ at hvel ⊢
  generalize curveVelocityWithin I γ s r = uγ at hvel heq_r
  generalize W r = wr at hwv ⊢
  generalize V r = vr at hwv heq_r
  generalize δ r = x at hpt d₂W uδ wr ⊢
  generalize γ r = y at hpt d₂V uγ vr hsecond hvel hwv heq_r
  subst hpt
  cases eq_of_heq hsecond
  cases eq_of_heq hvel
  cases eq_of_heq hwv
  exact heq_r

/-- A field agreeing with a Jacobi field on its parameter set is again a Jacobi field there. -/
theorem IsJacobiFieldOn.congr (h : IsJacobiFieldOn I γ V s)
    (hWV : ∀ r ∈ s, W r = V r) : IsJacobiFieldOn I γ W s :=
  h.congr_totalSpace fun r hr ↦ congrArg (TotalSpace.mk' E (γ r)) (hWV r hr)

/-- The covariant derivative of a Jacobi field within a smaller parameter set agrees with the one
within the original set, at points where the smaller set has unique derivatives. -/
theorem IsJacobiFieldOn.alongCurveWithin_subset (h : IsJacobiFieldOn I γ V s)
    (hu : UniqueDiffWithinAt ℝ u t) (hus : u ⊆ s) (ht : t ∈ u) :
    alongCurveWithin (leviCivitaConnection I M) γ V u t =
      alongCurveWithin (leviCivitaConnection I M) γ V s t :=
  CovariantDerivative.alongCurveWithin_subset _ γ V hus hu
    (h.differentiableWithinAt_sectionCoord (hus ht))
    (by simpa [writtenInExtChartAt] using
      (h.isGeodesicCurveOn.mdifferentiableOn t (hus ht)).differentiableWithinAt_writtenInExtChartAt)

/-- Restricting the parameter set preserves a Jacobi field, provided derivatives on the
smaller set are unique. Values outside the parameter set play no role. -/
theorem IsJacobiFieldOn.mono (h : IsJacobiFieldOn I γ V s)
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) : IsJacobiFieldOn I γ V u := by
  have hcurve (r : ℝ) (hr : r ∈ s) :
      DifferentiableWithinAt ℝ (extChartAt I (γ r) ∘ γ) s r :=
    by simpa [writtenInExtChartAt] using
      (h.isGeodesicCurveOn.mdifferentiableOn r hr).differentiableWithinAt_writtenInExtChartAt
  have hfirst : ∀ r ∈ u, alongCurveWithin (leviCivitaConnection I M) γ V u r =
      alongCurveWithin (leviCivitaConnection I M) γ V s r :=
    fun r hr ↦ h.alongCurveWithin_subset (hu r hr) hus hr
  refine ⟨h.isGeodesicCurveOn.mono hu hus, h.contMDiffOn.mono hus, fun r hr ↦ ?_⟩
  rw [alongCurveWithin_congr _ γ _
    (Filter.mem_of_superset self_mem_nhdsWithin (hfirst ·)) (hfirst r hr),
    CovariantDerivative.alongCurveWithin_subset _ γ _ hus (hu r hr)
      (h.differentiableWithinAt_sectionCoord_alongCurveWithin (hus hr)) (hcurve r (hus hr))]
  have hvel : curveVelocityWithin I γ u r = curveVelocityWithin I γ s r :=
    curveVelocityWithin_subset hus (hu r hr)
      (h.isGeodesicCurveOn.mdifferentiableOn r (hus hr))
  rw [hvel]
  exact h.equation r (hus hr)

end TauCeti.Manifold
