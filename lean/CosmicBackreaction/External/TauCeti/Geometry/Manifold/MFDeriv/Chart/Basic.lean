/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# Manifold derivatives and regularity read in charts

A map `f : M → M'` with manifold derivative `f'` at `x'` becomes, in the extended charts centred at
any `x` and `y` whose sources contain `x'` and `f x'`, a map between model vector spaces. Its
Fréchet derivative within `range I` is `f'` conjugated by the derivatives of the two charts.
Mathlib's `mdifferentiableAt_iff_of_mem_source` records differentiability in such charts, but not
the value of the derivative. Change-of-variables arguments on a manifold need that value, because
they integrate the absolute Jacobian determinant of `f` read in fixed charts.

The preferred-chart identifications used here are in
`TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred`.

## Main results

* **Arbitrary charts on `C¹` and `C^n` manifolds**:
  - `TauCeti.hasFDerivWithinAt_extChartAt_coordChange`,
    `TauCeti.mfderivWithin_extChartAt_symm_of_subset`, and
    `TauCeti.tangentCoordChange_tangentCoordChange`: derivatives of coordinate changes, inverse
    charts on subsets, and inverse tangent coordinate changes.
  - `TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt`,
    `TauCeti.fderiv_comp_extChartAt_symm_injective`,
    `TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    `TauCeti.mvfderiv_eq_iff_fderiv_comp_extChartAt_symm_eq`,
    and `TauCeti.eventually_mfderiv_eq_zero_iff_extChartAt_symm`: compare differentials, zeros,
    injectivity, and critical points across arbitrary charts for maps into a normed space.
  - `TauCeti.fderivWithin_comp_extChartAt_symm`,
    `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source`,
    `ContMDiffOn.exists_forall_norm_mvfderiv_le_mul_norm`,
    `HasMFDerivAt.hasFDerivAt_extChartAt_comp`, `ContinuousAt.fderiv_extChartAt_comp_apply`, and
    `ContinuousAt.symmL_fderiv_extChartAt_comp_apply`: chart-coordinate derivatives and compact-set
    bounds for maps out of or into a manifold.
  - `TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`: convergence of
    `mfderiv` in the tangent bundle, at fixed or moving points, follows from convergence of the
    coordinate derivatives in one chart.
  - `HasMFDerivAt.hasFDerivWithinAt_of_mem_source`,
    `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`,
    `MDifferentiableAt.fderivWithin_extChartAt_target_apply`,
    `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff`, and
    `MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero`: coordinate
    derivatives within `range I` and zero-differential transfer for maps between `C¹` manifolds.
  - `ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm`,
    `ContMDiffOn.contDiffOn_extChartAt_comp`, `ContMDiff.contDiffOn_extChartAt_comp`,
    `TauCeti.contDiffAt_ext_coord_change`, `TauCeti.contDiffAt_ext_coord_change_extChartAt`, and
    `TauCeti.isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt`: `C^n` regularity of maps,
    coordinate changes, and open coordinate domains on `C^n` manifolds.
* **Self-model, composite, and `M × 𝕜` charts**:
  - `ContMDiffAt.contDiffAt_comp_chartAt_symm`, `MDifferentiableAt.differentiableAt_chartAt_comp`,
    `ContinuousAt.fderiv_chartAt_comp`, `TauCeti.mfderiv_chartAt_symm_self`,
    `TauCeti.fderiv_comp_chartAt_symm`, `TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm`,
    `TauCeti.ker_mvfderiv_eq_ker_fderiv_comp_chartAt_symm`,
    `TauCeti.eventually_differentiableAt_chart_comp_of_eventually_mdifferentiableAt`, and
    `TauCeti.eventually_mdifferentiableAt_chart_symm_comp_of_eventually_differentiableAt`:
    regularity, derivatives, kernels, and product-chart differentiability for manifolds modelled on
    their model space.
  - `TauCeti.writtenInExtChartAt_chartAt_comp_eventuallyEq`, `TauCeti.hasMFDerivAt_chartAt_comp`,
    and `TauCeti.contMDiffAt_chartAt_comp`: preferred charts of a composite charted space read as
    the identity near their centre within `range I`.
  - `TauCeti.fderiv_comp_extChartAt_symm_apply_zero_one`,
    `TauCeti.deriv_prodMk_eventuallyEq_fderiv`, `ContMDiff.contMDiff_deriv_prodMk`, and
    `ContMDiff.continuous_deriv_prodMk`: derivatives along the scalar factor of `M × 𝕜` in
    coordinates and their `C^n` / continuity regularity.
* **Strict differentiability over `ℝ` or `ℂ`**: `ContMDiffAt.hasStrictFDerivAt_extChartAt_conj`
  gives strict differentiability of the preferred coordinate expression of a `C¹` map on a
  boundaryless manifold over an `RCLike` field.
-/

public section

open Set
open scoped Manifold Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Derivatives in arbitrary charts of a `C¹` manifold -/

section C1Manifold

variable [IsManifold I 1 M]

namespace TauCeti

/-- Changing tangent coordinates from the chart at `x` to the chart at `y` and back is the
identity at every point of both chart sources. -/
theorem tangentCoordChange_tangentCoordChange {x y z : M} (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) (v : E) :
    tangentCoordChange I y x z (tangentCoordChange I x y z v) = v := by
  rw [tangentCoordChange_comp ⟨⟨hx, hy⟩, hx⟩, tangentCoordChange_self hx]

end TauCeti

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

/-- The derivative of a model-valued map in an arbitrary preferred chart is its actual
manifold derivative composed with the inverse tangent chart. Both sides vanish when the map is not
differentiable at the point. -/
theorem fderivWithin_comp_extChartAt_symm {f : M → F} {x : M} (α : M)
    (hx : x ∈ (extChartAt I α).source) :
    fderivWithin 𝕜 (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) =
      -- `TangentSpace I x` and `TangentSpace 𝓘(𝕜, F) (f x)` unfold to `E` and `F`.
      (mfderiv I 𝓘(𝕜, F) f x ∘L tangentCoordChange I α x x : E →L[𝕜] F) := by
  have hx' : x ∈ (chartAt H α).source := by simpa only [extChartAt_source] using hx
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · have ht := (extChartAt I α).map_source hx
    have h := mfderiv_comp_mfderivWithin (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
      (extChartAt I α x) (by simpa only [(extChartAt I α).left_inv hx] using hf)
      (mdifferentiableWithinAt_extChartAt_symm ht)
      (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range α ht)
        |>.uniqueMDiffWithinAt)
    -- The tangent spaces `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` / `F`.
    rwa [(extChartAt I α).left_inv hx, ← TangentBundle.symmL_trivializationAt hx',
      TangentBundle.symmL_trivializationAt_eq_core hx', mfderivWithin_eq_fderivWithin] at h
  · -- Off the differentiable locus both sides are `0`.
    have hiff : MDifferentiableAt I 𝓘(𝕜, F) f x ↔ DifferentiableWithinAt 𝕜
        (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) :=
      (mdifferentiableAt_iff_source_of_mem_source hx').trans
        mdifferentiableWithinAt_iff_differentiableWithinAt
    rw [fderivWithin_zero_of_not_differentiableWithinAt (mt hiff.mpr hf),
      mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (ContinuousLinearMap.zero_comp _).symm

end TauCeti

end NormedSpace

section BetweenManifolds

variable [IsManifold I' 1 M']

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at `β`
and `α` has, as its derivative within the model range, the manifold derivative composed with the
tangent coordinate changes of the two charts. Both sides are `0` when the map is not differentiable
at the point, so continuity at the point suffices. -/
theorem ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm {f : M → M'}
    {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x) =
      (tangentCoordChange I' (f x) α (f x) ∘L mfderiv I I' f x ∘L
        tangentCoordChange I β x x : E →L[𝕜] E') := by
  have hfx' : f x ∈ (chartAt H' α).source := by simpa only [extChartAt_source] using hfx
  by_cases hf : MDifferentiableAt I I' f x
  · have hα : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' α) (f x) :=
      mdifferentiableAt_extChartAt hfx'
    have h := TauCeti.fderivWithin_comp_extChartAt_symm (f := extChartAt I' α ∘ f) β hx
    rw [mfderiv_comp x hα hf, (hasMFDerivAt_extChartAt hfx').mfderiv,
      mfderiv_chartAt_eq_tangentCoordChange hfx'] at h
    exact h
  · have hx' : x ∈ (chartAt H β).source := by rwa [← extChartAt_source I]
    have hd : ¬ DifferentiableWithinAt 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I)
        (extChartAt I β x) :=
      fun hd ↦ hf ((mdifferentiableAt_iff_of_mem_source hx' hfx').2 ⟨hc, hd⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      fderivWithin_zero_of_not_differentiableWithinAt hd]
    ext _
    exact (map_zero (tangentCoordChange I' (f x) α (f x))).symm

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at `β` and
`α` has vanishing derivative within the model range at the chart image of `x` exactly when the
map has vanishing manifold derivative at `x`: the tangent coordinate changes are invertible. -/
theorem ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
    {f : M → M'} {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x) = 0 ↔
      mfderiv I I' f x = 0 := by
  rw [hc.fderivWithin_extChartAt_comp_extChartAt_symm hx hfx]
  refine ⟨fun h0 ↦ ContinuousLinearMap.ext fun (v : E) ↦ ?_,
    fun h0 ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · -- Evaluate at the preimage of `v` under the source coordinate change; the tangent spaces are
    -- the model spaces by definition, so the composite applies pointwise.
    have hv : tangentCoordChange I' (f x) α (f x) (mfderiv I I' f x
        (tangentCoordChange I β x x (tangentCoordChange I x β x v))) = 0 :=
      congr($h0 (tangentCoordChange I x β x v))
    rw [TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx] at hv
    -- Undo the target coordinate change.
    have hm := TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source (f x)) hfx
      (mfderiv I I' f x v)
    rw [hv, map_zero] at hm
    exact hm.symm
  · -- With `df = 0` the composite sends `w` to the image of `0` under the target coordinate change.
    rw [h0]
    exact map_zero (tangentCoordChange I' (f x) α (f x))

/-- The chain rule transfers a vanishing manifold differential to the coordinate expression
`extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm`, computed within the model range: at a point `u`
of the chart target whose image `(extChartAt I x).symm u` is a point of differentiability of `f`
with zero differential, mapped into the source of the target chart, the expression is
differentiable within the range with zero derivative. -/
theorem MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero
    {f : M → M'} {x : M} {u : E} (hu1 : u ∈ (extChartAt I x).target)
    (hfu : MDifferentiableAt I I' f ((extChartAt I x).symm u))
    (hzero : mfderiv I I' f ((extChartAt I x).symm u) = 0)
    (hu3 : f ((extChartAt I x).symm u) ∈ (extChartAt I' (f x)).source) :
    DifferentiableWithinAt 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) u ∧
      fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) u = 0 := by
  have hd : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' (f x)) (f ((extChartAt I x).symm u)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I'])
  refine ⟨((hd.comp _ hfu).comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm hu1)).differentiableWithinAt, ?_⟩
  simpa only [(extChartAt I x).right_inv hu1] using
    (hfu.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
      ((extChartAt I x).map_target hu1) hu3).2 hzero

end BetweenManifolds

end C1Manifold

/-! ### Higher regularity in arbitrary charts of a `C^n` manifold -/

/-! ### Manifolds modelled on their own model space -/

/-! ### Preferred charts of a composite charted space -/

/-! ### The derivative along the scalar factor of `M × 𝕜` -/

end NontriviallyNormedField

/-! ### Strict differentiability over `ℝ` or `ℂ` -/

