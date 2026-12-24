/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Differentiability in preferred charts and charts of the maximal atlas

For a map into a normed space on a boundaryless manifold, the coordinate expression in the
preferred extended chart at `x` is an honest function on the model space, `C^n` or differentiable
whenever `f` is, and its Fréchet derivative at the chart image of `x` is the vector-valued
manifold derivative `mvfderiv I f x`. This is how critical points defined through the preferred
chart, as in Morse theory, are identified with the zeros of `mvfderiv`.

## Main results

* **Preferred charts without atlas smoothness**:
  - `ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq` and
    `TauCeti.Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target`: infer `HasMFDerivAt`
    from local linearity or a Fréchet derivative on the chart target (including corners).
  - `ContDiffAt.contMDiffAt_extChartAt_symm_comp_extChartAt` and
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint`: transfer `C^n` regularity
    between model spaces and manifolds (into a boundaryless target, or at an interior point).
  - `TauCeti.Manifold.mdifferentiableAt_iff_of_chartAt_eq` and
    `TauCeti.Manifold.mfderiv_eq_of_chartAt_eq`: differentiability and `mfderiv` at a point depend
    only on its preferred chart.
  - `TauCeti.hasMFDerivAt_extChartAt_self`, `TauCeti.mfderiv_extChartAt_eq_id`, and
    `TauCeti.hasMFDerivAt_extChartAt_symm_self`: the preferred extended chart (and, without
    boundary, its inverse) has the identity as its derivative at its centre.
  - `TauCeti.mvfderiv_extChartAt_comp_apply_self`: hence a map read in the preferred chart at the
    image of `x` has derivative `mfderiv` at `x`.
  - `HasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq`: a map from a normed space, read in the
    extended chart centred at its value, has its manifold derivative as ordinary derivative.
  - `TauCeti.writtenInExtChartAt_self_eq` and `MDifferentiableAt.mfderiv_eq_fderivWithin_self`: a
    map of model spaces reads in charts as `I' ∘ g ∘ I.symm`, with `mfderiv` its derivative on
    `range I`.
  - `MDifferentiableAt.mfderiv_eq_mfderivWithin_comp_extChartAt_symm`: `mfderiv` at `x` is the
    derivative on `range I` of the map read through the inverse extended chart at `x`.
* **Charts of the maximal atlas**:
  - `TauCeti.mdifferentiable_of_mem_maximalAtlas` and `TauCeti.isInvertible_mvfderiv_extend`:
    differentiability and invertibility of the differential for charts of the `C¹` maximal atlas.
  - `ModelWithCorners.det_fderiv_extendCoordChange_ne_zero`,
    `OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior`,
    `OpenPartialHomeomorph.mfderivWithin_extend_symm_of_mem_interior`, and
    `OpenPartialHomeomorph.contDiffOn_extend_comp`: nonvanishing Jacobian determinant, interior
    differentiability, and `C^n` coordinate-expression regularity on chart overlaps.
  - `OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add`: composing the inverse chart
    with an affine map of derivative `dψ ∘ P` through the chart of `x` recovers derivative `P`.
* **Boundaryless manifolds**:
  - `ContMDiffAt.contDiffAt_writtenInExtChartAt`,
    `MDifferentiableAt.differentiableAt_writtenInExtChartAt`,
    `MDifferentiableAt.mfderiv_eq_fderiv_extChartAt_conj`,
    `MDifferentiableAt.fderiv_writtenInExtChartAt`, and
    `MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply`: regularity and derivative formulas
    for maps between manifolds in preferred extended charts, with product-chart forms
    `ContMDiffAt.contDiffAt_comp_prod_extChartAt_symm` and
    `MDifferentiableAt.differentiableAt_comp_prod_extChartAt_symm`.
  - `TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm`,
    `TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm`,
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm`,
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target`,
    `MDifferentiableAt.differentiableAt_comp_extChartAt_symm`, and
    `TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm`: `C^n` and
    differentiability equivalences for maps into a normed space in preferred or maximal-atlas
    charts.
  - `TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm`,
    `TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm`,
    `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`,
    `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    `TauCeti.mvfderiv_comp_tangentSpaceCastModel_symm`,
    `TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm`,
    `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, and
    `TauCeti.injective_fderiv_comp_extChartAt_symm_iff`: identify `mvfderiv` with the Fréchet
    derivative of the coordinate expression and transfer zeros, range, and injectivity.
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

/-! ### Preferred charts without atlas smoothness assumptions -/

namespace TauCeti

/-- The preferred extended chart at `x` has the identity as its manifold derivative at `x`. This
is `mfderiv_extChartAt_self` without any smoothness hypothesis on the atlas, in the form of a
`HasMFDerivAt` statement. -/
theorem hasMFDerivAt_extChartAt_self (x : M) :
    HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) x (ContinuousLinearMap.id 𝕜 E) :=
  ⟨continuousAt_extChartAt x,
    (hasFDerivWithinAt_id (extChartAt I x x) (range I)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin x)
        fun _ h ↦ writtenInExtChartAt_extChartAt h)
      (writtenInExtChartAt_extChartAt (mem_extChartAt_target x))⟩

/-- The manifold derivative of the preferred extended chart at its centre is the identity, with no
smoothness hypothesis on the atlas. -/
theorem mfderiv_extChartAt_eq_id (x : M) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_extChartAt_self x).mfderiv

/-- At the centre `x`, the coordinate expression `extChartAt I' (f x) ∘ f` of a map `f`
differentiable at `x` has derivative `mfderiv I I' f x`: the chart at `f x` has derivative `id`. -/
theorem mvfderiv_extChartAt_comp_apply_self {f : M → M'} {x : M}
    (hf : MDifferentiableAt I I' f x) (v : TangentSpace I x) :
    mvfderiv I (extChartAt I' (f x) ∘ f) x v = mfderiv I I' f x v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply,
    mfderiv_comp x (hasMFDerivAt_extChartAt_self (f x)).mdifferentiableAt hf,
    ContinuousLinearMap.comp_apply, mfderiv_extChartAt_eq_id]
  -- `NormedSpace.fromTangentSpace` and `ContinuousLinearMap.id` act as the identity on `E'`.
  rfl

/-! ### Charts of the maximal atlas -/

end TauCeti

/-! ### Maps on a boundaryless manifold -/

end NontriviallyNormedField
