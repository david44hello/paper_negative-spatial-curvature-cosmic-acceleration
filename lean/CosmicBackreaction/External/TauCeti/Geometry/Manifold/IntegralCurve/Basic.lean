/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.IntegralCurve.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Integral curves in coordinates

This file records the correspondence between an integral curve and the solution of the
coordinate equation it becomes when read in one fixed extended chart, in both directions, and the
uniqueness statement that comes with it: two integral curves on an open interval which agree once
agree throughout, as soon as one of them stays in a fixed chart over which the coordinate field is
continuously differentiable. It also identifies the constant integral curves with the zeros of
the field.

## Main results

* `IsMIntegralCurveOn.map_of_mfderiv_eq`: a map differentiable along an integral curve whose
  derivative intertwines the vector fields there sends it to an integral curve of the second field.
* `IsMIntegralCurveAt.map_of_mfderiv_eq`: the corresponding result for local integral curves.
* `IsMIntegralCurveAt.of_comp_of_injective_mfderiv`: a differentiable curve whose image under a
  map with injective differential is a local integral curve of a related field is itself a local
  integral curve; `IsMIntegralCurve.of_comp_of_injective_mfderiv` is its global form.
* `IsMIntegralCurveOn.congr`: being an integral curve on a set only depends on the values of the
  curve on that set, and `IsMIntegralCurveOn.of_forall_mem_nhdsWithin`: it is a local property of
  the set.
* `IsMIntegralCurveOn.union_of_isClosed`: integral curves on two closed sets of times glue to an
  integral curve on their union.
* `IsMIntegralCurveOn.comp_neg`: running an integral curve of `v` on `s` backwards gives an
  integral curve of `-v` on `-s`.
* `isMIntegralCurve_const_iff`: a constant curve is an integral curve exactly at a zero of the
  field.
* `IsMIntegralCurve.comp_neg`: running an integral curve of `v` backwards gives an integral curve
  of `-v`.
* `TauCeti.isMIntegralCurve_congr_vectorField`: being an integral curve only depends on the values
  of the vector field along the curve.
* `TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn`: in a vector space, integral curves of a
  vector field are the solutions of the autonomous differential equation it defines;
  `TauCeti.isMIntegralCurve_iff_isIntegralCurve` is its global form.
* `IsIntegralCurve.eq_of_contDiff`: two solutions of the autonomous differential equation of a
  continuously differentiable vector field on a vector space which agree at one time are equal.
* `IsIntegralCurve.exists_ne_zero`: a solution of the autonomous differential equation of a vector
  field which tends to distinct limits at `-∞` and `+∞` passes through a point where the field
  does not vanish.
* `IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt`: a coordinate solution on an
  arbitrary set of times, which may meet the boundary of the model, gives a manifold integral
  curve. `IsMIntegralCurveAt.of_extChartAt_symm` is its form on a neighbourhood of a time.
  Conversely, `HasMFDerivAt.hasDerivAt_extChartAt_comp` shows that a curve read in a fixed
  extended chart has the coordinate expression of its velocity as velocity, so an integral curve
  solves the coordinate equation there.
* `IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt`: uniqueness of integral curves on an open
  interval, with the field regular in one fixed chart only.

## References

* Mathlib's proof of `exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`, whose extended-chart
  calculation is adapted by `IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt` in the
  reverse direction.
* Mathlib's `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`, whose connectedness argument is followed by
  `IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt`.
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace IsMIntegralCurveOn

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- **Being an integral curve on a set is a property of the values on that set.** The values of a
curve outside its parameter set are junk, so a curve agreeing with an integral curve on the set is
again an integral curve there. -/
theorem congr {V : (x : M) → TangentSpace I x} {γ γ' : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V s) (h : Set.EqOn γ' γ s) : IsMIntegralCurveOn γ' V s := by
  intro t ht
  apply ((hγ t ht).congr_mono h (h ht) Set.Subset.rfl).congr_mfderiv
  -- Normalize the common base point so the dependent tangent spaces and their cast coincide.
  rw [h ht]
  rfl

end IsMIntegralCurveOn

/-- A curve in the extended chart at `x₀` that stays in the chart target on a set `s` of times and
whose derivative within `s` is the coordinate expression of a vector field is an integral curve of
the field on `s` once pulled back through the inverse chart. The curve may meet the boundary of the
model and `s` is an arbitrary set of times, such as a half-open interval starting at an initial
time. -/
theorem IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x₀ : M} {f : ℝ → E} {s : Set ℝ} {v : (x : M) → TangentSpace I x}
    (hderiv : ∀ t ∈ s, HasDerivWithinAt f ((tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
      ((extChartAt I x₀).symm (f t))) (v ((extChartAt I x₀).symm (f t)))) s t)
    (htarget : ∀ t ∈ s, f t ∈ (extChartAt I x₀).target) :
    IsMIntegralCurveOn ((extChartAt I x₀).symm ∘ f) v s := by
  intro t ht
  have hft := htarget t ht
  have hft1 : (extChartAt I x₀).symm (f t) ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hft
  have hft2 := mem_extChartAt_source (I := I) ((extChartAt I x₀).symm (f t))
  refine ⟨(continuousOn_extChartAt_symm x₀ _ hft).comp (hderiv t ht).continuousWithinAt
    fun r hr ↦ htarget r hr, ?_⟩
  -- The chart change from `x₀` to the chart at the current point is differentiable within the
  -- range of the model, which contains the whole curve.
  have hchange := hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hft1, hft2⟩
  rw [(extChartAt I x₀).right_inv hft] at hchange
  have hcomp := (hchange.comp_hasDerivWithinAt t (hderiv t ht) fun r hr ↦
    extChartAt_target_subset_range x₀ (htarget r hr)).congr_deriv
    ((tangentCoordChange_comp ⟨⟨hft2, hft1⟩, hft2⟩).trans (tangentCoordChange_self hft2))
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, modelWithCornersSelf_coe, Function.comp_def, id_eq, range_id,
    preimage_id, inter_univ]
  -- The manifold derivative is read between the model spaces through `tangentSpaceCastModel` on
  -- both sides, which identifies `TangentSpace 𝓘(ℝ, ℝ) t` with `ℝ` and `TangentSpace I _` with `E`
  -- by the identity map; Mathlib has no rewrite lemma for this cast, so it is unfolded
  -- definitionally here, leaving the Fréchet form `smulRight 1 _` of the coordinate derivative.
  change HasFDerivWithinAt _ ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x₀).symm (f t)))) s t
  exact hcomp.hasFDerivWithinAt

/-- A coordinate curve whose values stay in an extended-chart target and whose derivative is the
coordinate expression of a vector field gives a manifold integral curve after applying the inverse
chart. -/
theorem IsMIntegralCurveAt.of_extChartAt_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x₀ : M} {f : ℝ → E} {t₀ : ℝ} {v : (x : M) → TangentSpace I x}
    (htarget : ∀ᶠ t in nhds t₀, f t ∈ interior (extChartAt I x₀).target)
    (hderiv : ∀ᶠ t in nhds t₀,
      HasDerivAt f
        (tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
          ((extChartAt I x₀).symm (f t)) (v ((extChartAt I x₀).symm (f t)))) t) :
    IsMIntegralCurveAt ((extChartAt I x₀).symm ∘ f) v t₀ := by
  obtain ⟨s, hs, haux⟩ := (hderiv.and htarget).exists_mem
  exact isMIntegralCurveAt_iff.mpr ⟨s, hs,
    IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt
      (fun t ht ↦ (haux t ht).1.hasDerivWithinAt) fun t ht ↦ interior_subset (haux t ht).2⟩

/-- **Local step of fixed-chart uniqueness.** Near a time of `Ioo a b` where two integral curves
agree, they agree, provided one of them stays in a fixed extended chart, over an open set on which
the coordinate expression of the field is continuously differentiable: both are then solutions of
the same locally Lipschitz coordinate equation with the same initial value. -/
private theorem IsMIntegralCurveOn.eventuallyEq_of_contDiffOn_extChartAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {a b t : ℝ} {γ δ : ℝ → M} {u : Set E}
    (hu : IsOpen u)
    (hv : ContDiffOn ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) u)
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hδ : IsMIntegralCurveOn δ v (Ioo a b))
    (hγsrc : ∀ t ∈ Ioo a b, γ t ∈ (extChartAt I x₀).source)
    (hγu : ∀ t ∈ Ioo a b, extChartAt I x₀ (γ t) ∈ u)
    (htmem : t ∈ Ioo a b) (hteq : γ t = δ t) : ∀ᶠ r in 𝓝 t, γ r = δ r := by
  let φ := extChartAt I x₀
  let w : E → E := fun z ↦
    tangentCoordChange I (φ.symm z) x₀ (φ.symm z) (v (φ.symm z))
  have hJ : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds htmem.1 htmem.2
  have hγat := hγ.isMIntegralCurveAt hJ
  have hδat := hδ.isMIntegralCurveAt hJ
  have hγst := hγsrc t htmem
  have hδst : δ t ∈ φ.source := hteq ▸ hγst
  have hγut := hγu t htmem
  have hvat : ContDiffAt ℝ 1 w (φ (γ t)) :=
    (hv (φ (γ t)) hγut).contDiffAt (hu.mem_nhds hγut)
  obtain ⟨K, z, hz, hlip⟩ : ∃ K, ∃ z ∈ 𝓝 (φ (γ t)), LipschitzOnWith K w z :=
    hvat.exists_lipschitzOnWith
  have hγz : ∀ᶠ r in 𝓝 t, φ (γ r) ∈ z :=
    ((continuousAt_extChartAt' hγst).comp hγat.continuousAt).eventually hz
  have hδz : ∀ᶠ r in 𝓝 t, φ (δ r) ∈ z :=
    ((continuousAt_extChartAt' hδst).comp hδat.continuousAt).eventually (by
      rw [Function.comp_apply]
      rw [← hteq]
      exact hz)
  have hδsrc : ∀ᶠ r in 𝓝 t, δ r ∈ φ.source :=
    hδat.continuousAt.eventually_mem ((isOpen_extChartAt_source x₀).mem_nhds hδst)
  have hγderiv : ∀ᶠ r in 𝓝 t, HasDerivAt (φ ∘ γ) (w ((φ ∘ γ) r)) r := by
    filter_upwards [hJ] with r hr
    have hd := ((hγ r hr).hasMFDerivAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt_extChartAt_comp
      (hγsrc r hr)
    convert hd using 1
    simp only [w, Function.comp_apply]
    rw [φ.left_inv (hγsrc r hr)]
  have hδderiv : ∀ᶠ r in 𝓝 t, HasDerivAt (φ ∘ δ) (w ((φ ∘ δ) r)) r := by
    filter_upwards [hJ, hδsrc] with r hr hrsrc
    have hd := ((hδ r hr).hasMFDerivAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt_extChartAt_comp hrsrc
    convert hd using 1
    simp only [w, Function.comp_apply]
    rw [φ.left_inv hrsrc]
  have hcoord : (φ ∘ γ) =ᶠ[𝓝 t] (φ ∘ δ) :=
    ODE_solution_unique_of_eventually (.of_forall fun _ ↦ hlip)
      (hγderiv.and hγz) (hδderiv.and hδz) (congrArg φ hteq)
  filter_upwards [hcoord, hJ, hδsrc] with r hr hrJ hrδsrc
  exact φ.injOn (hγsrc r hrJ) hrδsrc hr

/-- **Fixed-chart uniqueness of integral curves.** Two integral curves on an open interval which
take the same value at one time of that interval agree on it, as soon as one of them stays in a
fixed extended chart, over an open set on which the coordinate expression of the field is
continuously differentiable. Unlike `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff`, the field has to
be regular only in that one chart, not in the chart at each point of the curve. -/
theorem IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x} {x₀ : M} {a b t₀ : ℝ} {γ δ : ℝ → M} {u : Set E}
    (hu : IsOpen u)
    (hv : ContDiffOn ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) u)
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hδ : IsMIntegralCurveOn δ v (Ioo a b))
    (hγsrc : ∀ t ∈ Ioo a b, γ t ∈ (extChartAt I x₀).source)
    (hγu : ∀ t ∈ Ioo a b, extChartAt I x₀ (γ t) ∈ u)
    (ht₀ : t₀ ∈ Ioo a b) (heq : γ t₀ = δ t₀) : EqOn γ δ (Ioo a b) := by
  -- The times of `Ioo a b` where the curves agree form a nonempty subset which is both open and
  -- relatively closed there, so connectedness of the interval makes it everything.
  set q := {t | γ t = δ t} ∩ Ioo a b
  suffices hsub : Ioo a b ⊆ q from fun t ht ↦ mem_ofPred.mp ((subset_def ▸ hsub) t ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := q) _
    ⟨t₀, ⟨ht₀, ⟨heq, ht₀⟩⟩⟩
  · -- Relative closedness: both curves are continuous at a time of the interval, and one of them
    -- tends to the value of the other along the times where they agree.
    rintro t ⟨htc, htJ⟩
    have hJ : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds htJ.1 htJ.2
    have hγt : Filter.Tendsto γ (𝓝[q] t) (𝓝 (γ t)) :=
      ((hγ.continuousWithinAt htJ).continuousAt hJ).continuousWithinAt
    have hδt : Filter.Tendsto δ (𝓝[q] t) (𝓝 (δ t)) :=
      ((hδ.continuousWithinAt htJ).continuousAt hJ).continuousWithinAt
    have hδγ : δ =ᶠ[𝓝[q] t] γ := by
      filter_upwards [self_mem_nhdsWithin] with r hr using (mem_ofPred.mp hr.1).symm
    exact ⟨tendsto_nhds_unique' (mem_closure_iff_nhdsWithin_neBot.mp htc) hγt (hδt.congr' hδγ),
      htJ⟩
  · -- Openness: near a time where the curves agree, both are solutions of the same locally
    -- Lipschitz coordinate equation with the same value, so they agree there too.
    rw [isOpen_iff_mem_nhds]
    intro t ht
    exact ((eventuallyEq_of_contDiffOn_extChartAt hu hv hγ hδ hγsrc hγu ht.2 ht.1).and
      (Ioo_mem_nhds ht.2.1 ht.2.2)).mono fun _ hr ↦ ⟨hr.1, hr.2⟩
