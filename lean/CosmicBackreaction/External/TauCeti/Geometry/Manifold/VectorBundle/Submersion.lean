/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.Submersion. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The projection of a fibre bundle is a submersion

For a fibre bundle `V` with model fibre `F` over a manifold `B` modelled on `IB`, the total space
carries the charts `(trivializationAt F V b) ≫ (chartAt HB b × id)`, modelled on
`IB.prod 𝓘(𝕜, F)`. In such a chart and the chart `chartAt HB b` of the base, the bundle
projection is the first projection `(u, v) ↦ u`. Hence the projection is a submersion in the
sense of `Manifold.IsSubmersion`, with the model fibre `F` as a complement. Smoothness of the
projection, Mathlib's `Bundle.contMDiff_proj`, is recovered from this by
`Manifold.IsSubmersion.contMDiff`.

The preferred charts are computed explicitly over the base set of the trivialization at their
base point (`Bundle.mem_extChartAt_source_iff`, `Bundle.extChartAt_apply_of_mem_baseSet`,
`Bundle.extChartAt_symm_apply_of_mem_baseSet` and
`Bundle.extChartAt_symm_apply_extChartAt_of_mem_baseSet`). For a vector bundle, the preferred
chart at a zero vector sends the zero vectors over that base set to the zero fibre coordinate
(`Bundle.extChartAt_zeroSection_of_mem_baseSet`, `Bundle.extChartAt_zeroSection_self`).

The same chart computation identifies the derivative of the projection: composed with the
derivative of the inverse of a preferred chart of the total space, it is the derivative of the
inverse base chart applied to the first coordinate
(`Bundle.mfderiv_proj_comp_mfderivWithin_extChartAt_symm`). This is how forms built from the
derivative of the projection, such as the Liouville form of a cotangent bundle, are computed in
charts. In the preferred charts the derivative of the projection keeps the base coordinate
(`Bundle.mfderiv_proj`, `Bundle.mfderiv_proj_apply`), so it is surjective at every point
(`Bundle.mfderiv_proj_surjective`). A self-map of the total space covering the identity of the
base commutes with the derivative of the projection
(`Bundle.mfderiv_proj_comp_mfderiv_of_proj_eq`), and the derivative of a section is a right
inverse of the derivative of the projection, hence injective
(`Bundle.mfderiv_injective_of_proj_comp_eq_id`).

Apart from the zero-section computations, no linear structure on the fibres is used, and the
regularity order `n` is arbitrary.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology

namespace Bundle

variable {𝕜 B F EB HB : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F V]
  [IsManifold IB n B] [IsManifold (IB.prod 𝓘(𝕜, F)) n (TotalSpace F V)]

/-- A point of the target of a preferred chart of the total space has its first coordinate in the
target of the corresponding chart of the base. -/
theorem fst_mem_extChartAt_target (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) : y.1 ∈ (extChartAt IB p.proj).target := by
  rw [FiberBundle.extChartAt_target] at hy
  exact hy.1.1

/-- Read through the inverse of a preferred chart of the total space, the bundle projection is the
inverse of the base chart applied to the first coordinate. -/
theorem proj_extChartAt_symm (p : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) p).target) :
    ((extChartAt (IB.prod 𝓘(𝕜, F)) p).symm y).proj = (extChartAt IB p.proj).symm y.1 := by
  rw [FiberBundle.extChartAt_target] at hy
  simp only [FiberBundle.extChartAt, PartialEquiv.trans_symm_eq_symm_trans_symm,
    PartialEquiv.coe_trans, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
    PartialEquiv.prod_coe, PartialEquiv.refl_coe, Function.comp_apply, id]
  rw [OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    (trivializationAt F V p.proj).proj_symm_apply' hy.1.2]

/-- In the preferred chart at `p`, a point over the base set of the trivialization at `p.proj` has
coordinates its base point in the chart of the base and its fibre coordinate in that
trivialization. -/
theorem extChartAt_apply_of_mem_baseSet (p : TotalSpace F V) {x : TotalSpace F V}
    (hx : x.proj ∈ (trivializationAt F V p.proj).baseSet) :
    extChartAt (IB.prod 𝓘(𝕜, F)) p x =
      (extChartAt IB p.proj x.proj, (trivializationAt F V p.proj x).2) := by
  rw [FiberBundle.extChartAt]
  simp [Trivialization.coe_fst' _ hx]

/-- **The derivative of the bundle projection is the first projection.** Tangent vectors at a
point `p` of the total space are read in the preferred chart at `p`, as pairs of a base and a fibre
coordinate, and tangent vectors of the base in the chart at `p.proj`; in these coordinates the
derivative of the projection keeps the base coordinate. -/
theorem mfderiv_proj (p : TotalSpace F V) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) p = ContinuousLinearMap.fst 𝕜 EB F := by
  refine HasMFDerivAt.mfderiv ⟨(FiberBundle.continuous_proj F V).continuousAt, ?_⟩
  have hy := mem_extChartAt_target (I := IB.prod 𝓘(𝕜, F)) p
  -- In the preferred charts the projection is the first projection of the model.
  refine (hasFDerivAt_fst (𝕜 := 𝕜) (E := EB) (F := F)).hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, proj_extChartAt_symm p hy,
      (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]
  · simp only [writtenInExtChartAt, Function.comp_apply, proj_extChartAt_symm p hy,
      (extChartAt IB p.proj).right_inv (fst_mem_extChartAt_target p hy)]

end Bundle
