/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Diffeomorph.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.TangentCone.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.Order.Interval.Basic

-- Access the constructor body to supply its missing public computation rule, and the body of
-- `IsLocalDiffeomorphAt` to construct and destructure its witness.

/-!
# The inverse function theorem for manifolds

Mathlib knows that a `C^n` local diffeomorphism has invertible differentials
(`IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv`) and lists the converse as a TODO in
`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean`. This file proves that converse at interior
points of Banach manifolds: a map which is `C^n` on an open set, with `1 ≤ n`, and whose `mfderiv`
at a point of that set is a continuous linear equivalence, is a `C^n` local diffeomorphism there.

The interior-point form applies to maps between manifolds with boundary whenever the source point
lies away from the boundary; invertibility of the differential then forces its image to be an
interior point as well. On a boundaryless source manifold the source condition is automatic, even
when either ambient model has boundary, yielding the usual global criterion from invertibility of
every differential.

The file also records that maximal-atlas charts and their inverses are local diffeomorphisms, and
that being a local diffeomorphism at a point is an open condition: the partial diffeomorphism
witnessing it at one point witnesses it at every nearby point, and that a local diffeomorphism can
be cancelled on the right of a composite local diffeomorphism, and on the left when the remaining
right factor is continuous at the point. Conversely, an open partial homeomorphism to the model
space which is a local diffeomorphism on its source is a chart of the maximal atlas.

The extended-chart constructor lets maximal-atlas coordinates, including Frobenius flat charts,
serve as partial diffeomorphisms in constructions of local submanifolds. A partial
diffeomorphism of the model space read through it has explicit source and forward map
(`TauCeti.mem_extChartPartialDiffeomorph_trans_trans_symm_source`,
`TauCeti.extChartPartialDiffeomorph_trans_trans_symm_apply`).

## Main results

* `TauCeti.isLocalDiffeomorphAt_comp_extChartAt_symm_add`: a `C^n` map is a local
  diffeomorphism along any chart slice on whose direction its differential is injective.
* `IsLocalDiffeomorph.coe_diffeomorphOfBijective`: the associated global diffeomorphism
  has the original forward map.
* `OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas`: extend any maximal-atlas chart
  for a boundaryless model to a partial diffeomorphism onto the model vector space.
* `OpenPartialHomeomorph.toPartialDiffeomorph`: any maximal-atlas chart as a partial
  diffeomorphism onto its target in the model space.
* `TauCeti.extChartPartialDiffeomorph`: an extended chart restricted to the interior of its target,
  as a partial diffeomorphism onto an open subset of the model space.
* `TauCeti.exists_partialDiffeomorph_comp_extChartAt`: a diffeomorphism from the model space onto
  a normed space composed with an extended chart restricted to an open set, as a partial
  diffeomorphism with its derivative.
* `TauCeti.exists_mem_maximalAtlas_mfderiv_eq`: a coordinate change of the model space at the chart
  image of an interior point, read through the extended chart and translated to fix that image, is
  a chart of the maximal atlas, with the differential given by the chain rule.
* `TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph`: an open partial homeomorphism between
  model spaces which is `C^n` in both directions, as a partial diffeomorphism.
* `PartialDiffeomorph.symm_apply_apply`: the inverse of a partial diffeomorphism undoes it on its
  source.
* `TauCeti.exists_norm_fderiv_comp_extend_symm_le_mul_norm_fderiv_comp_extChartAt_symm`: on a
  boundaryless manifold, Fréchet derivative norms of a map into a normed space read in any
  maximal-atlas chart are bounded by a multiple of those read in the preferred chart.
* `TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq`: the inverse function theorem for manifolds.
* `TauCeti.isLocalDiffeomorphAt_iff_exists_mfderiv_eq`: the resulting characterisation of
  `IsLocalDiffeomorphAt` at an interior point, for a map which is `C^n` on an open set.
* `TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`: in equal finite dimensions, an injective
  differential suffices.
* `TauCeti.isLocalDiffeomorphAt_of_eqOn_comp`: if `Φ ∘ Ψ = κ` on an open set containing `x`,
  where `Ψ` is a local diffeomorphism at `x` and `κ` has injective differential there in equal
  finite dimensions, then `Φ` is a local diffeomorphism at `Ψ x`.
* `TauCeti.isLocalDiffeomorphAt_of_eqOn`: a map agreeing with a partial diffeomorphism on its
  source is a local diffeomorphism there.
* `OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas`: a maximal-atlas chart is a
  local diffeomorphism at every point of its source.
* `OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas`: its inverse is a local
  diffeomorphism at every point of its target.
* `IsManifold.mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt`: conversely, an open partial
  homeomorphism to the model space which is a local diffeomorphism at every point of its source
  is a maximal-atlas chart.
* `PartialDiffeomorph.trans_mem_maximalAtlas`: a partial diffeomorphism followed by a
  maximal-atlas chart is a maximal-atlas chart.
* `PartialDiffeomorph.contDiffOn_comp_symm_of_contMDiffOn`: a `C^n` map `K : P × M → W` into a
  normed space, read through the inverse of a partial diffeomorphism `φ : M → V`, is `C^n`.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eventuallyEq`: a maximal-atlas chart pulls back
  along a local diffeomorphism to a maximal-atlas chart.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_extend_eventuallyEq`: the pulled back chart can
  be chosen with the same extended coordinates at the basepoint, so that `f` composed with the
  inverse extended chart agrees near that point with the inverse extended chart of the target.
* `IsLocalDiffeomorphAt.eventually`: being a local diffeomorphism at a point is an open
  condition.
* `IsLocalDiffeomorphAt.exists_mem_nhds_injOn`: a local diffeomorphism is locally injective.
* `Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn`: a local diffeomorphism injective on a
  compact set is injective, and a local diffeomorphism, on an open neighbourhood of it.
* `IsLocalDiffeomorphAt.of_comp_right`: a map whose composite with a local diffeomorphism is a local
  diffeomorphism is itself one.
* `IsLocalDiffeomorphAt.comp_iff_right`: the resulting characterisation of local
  diffeomorphisms out of the target of a local diffeomorphism.
* `IsLocalDiffeomorphAt.of_comp_left`: a continuous map followed by a local diffeomorphism is a
  local diffeomorphism if the composite is one.
* `TauCeti.isLocalDiffeomorphAt_of_writtenInExtChartAt`: at an interior point with interior image,
  a continuous map whose extended-chart representative is a local diffeomorphism is one.
* `TauCeti.isLocalDiffeomorphAt_of_fderiv_eq`: the inverse function theorem in a Banach space, as a
  local diffeomorphism.
* `TauCeti.isLocalDiffeomorph_of_mfderiv_eq`: the global version.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 4.5 (the inverse
  function theorem for manifolds): a smooth map whose differential at a point is invertible is a
  local diffeomorphism near that point.
-/

public section

noncomputable section

open Set
open scoped Manifold Topology

namespace TauCeti

section General

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The diffeomorphism associated to a bijective local diffeomorphism has the given forward map.
This computation rule lets callers use the constructor without unfolding its choice of inverse. -/
@[simp]
theorem _root_.IsLocalDiffeomorph.coe_diffeomorphOfBijective
    {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
    {f : M → N} (hf : IsLocalDiffeomorph I J n f) (hf' : Function.Bijective f) :
    ⇑(hf.diffeomorphOfBijective hf') = f := by
  rfl

section Charts

variable (I : ModelWithCorners 𝕂 E H) (n : WithTop ℕ∞) [IsManifold I n M]

/-- The extended chart at `x`, restricted to the interior of its target and regarded as a partial
diffeomorphism from `M` to the model space `E`. -/
def extChartPartialDiffeomorph (x : M) : PartialDiffeomorph I 𝓘(𝕂, E) M E n := by
  let chart := extChartAt I x
  let V := interior chart.target
  have hsource : IsOpen (chart.source ∩ chart ⁻¹' V) := by
    simpa only [chart, V] using
      isOpen_extChartAt_preimage' (I := I) x isOpen_interior
  let himage := PartialEquiv.IsImage.of_preimage_eq
    (e := chart) (s := chart ⁻¹' V) (t := V) rfl
  let ce := himage.restr
  have htarget : ce.target = V := by
    -- `ce` is exactly the restriction supplied by `himage`; expose it to use the named target
    -- equation instead of unfolding the `PartialEquiv` constructor.
    change himage.restr.target = V
    rw [PartialEquiv.IsImage.restr_target]
    exact inter_eq_right.2 interior_subset
  exact {
    toPartialEquiv := ce
    open_source := hsource
    open_target := htarget ▸ isOpen_interior
    contMDiffOn_toFun := by
      apply (contMDiffOn_extChartAt (I := I) (n := n) (x := x)).mono
      intro y hy
      simpa only [chart, extChartAt_source] using hy.1
    contMDiffOn_invFun :=
      (contMDiffOn_extChartAt_symm (I := I) x).mono fun _ hy => interior_subset hy.2
  }

private theorem extChartPartialDiffeomorph_toPartialEquiv (x : M) :
    (extChartPartialDiffeomorph I n x).toPartialEquiv =
      (PartialEquiv.IsImage.of_preimage_eq
        (e := extChartAt I x)
        (s := (extChartAt I x) ⁻¹' interior (extChartAt I x).target)
        (t := interior (extChartAt I x).target) rfl).restr := (rfl)

/-- The source of the restricted extended chart consists of points in the original chart source
whose chart coordinates lie in the interior of the chart target. -/
theorem extChartPartialDiffeomorph_source (x : M) :
    (extChartPartialDiffeomorph I n x).source =
      (extChartAt I x).source ∩
        (extChartAt I x) ⁻¹' interior (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_source]

/-- The target of the restricted extended chart is the interior of the original chart target. -/
@[simp]
theorem extChartPartialDiffeomorph_target (x : M) :
    (extChartPartialDiffeomorph I n x).target = interior (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_target,
    inter_eq_right.2 interior_subset]

/-- The forward function of the restricted extended chart agrees with the original extended
chart. -/
@[simp]
theorem coe_extChartPartialDiffeomorph (x : M) :
    ⇑(extChartPartialDiffeomorph I n x) = extChartAt I x := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_apply]

/-- The inverse of the restricted extended chart agrees pointwise with the inverse extended
chart. -/
@[simp]
theorem extChartPartialDiffeomorph_symm_apply (x : M) (y : E) :
    (extChartPartialDiffeomorph I n x).toPartialEquiv.symm y = (extChartAt I x).symm y := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_symm_apply]

end Charts

section EqOn

variable {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}

/-- A map agreeing with a partial diffeomorphism on its source is a `C^n` local diffeomorphism at
every point of that source. -/
theorem isLocalDiffeomorphAt_of_eqOn {Φ : PartialDiffeomorph I J M N n} {f : M → N} {x : M}
    (hx : x ∈ Φ.source) (hf : EqOn f Φ Φ.source) : IsLocalDiffeomorphAt I J n f x :=
  ⟨Φ, hx, hf⟩

/-- **Being a local diffeomorphism at a point is an open condition.** A `C^n` local diffeomorphism
at `x` is a `C^n` local diffeomorphism at every nearby point. -/
theorem _root_.IsLocalDiffeomorphAt.eventually {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt I J n f y := by
  -- The partial diffeomorphism witnessing the property at `x` witnesses it on its open source.
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf
  filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
  exact isLocalDiffeomorphAt_of_eqOn hy hfΦ

/-- **Cancelling a local diffeomorphism on the right.** If `e` is a `C^n` local diffeomorphism at
`x` and `f ∘ e` is a `C^n` local diffeomorphism at `x`, then `f` is a `C^n` local diffeomorphism at
`e x`: near `e x` it is `f ∘ e` composed with a local inverse of `e`. -/
theorem _root_.IsLocalDiffeomorphAt.of_comp_right {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕂 F' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {e : M → N} {f : N → P} {x : M}
    (hfe : IsLocalDiffeomorphAt I K n (f ∘ e) x) (he : IsLocalDiffeomorphAt I J n e x) :
    IsLocalDiffeomorphAt J K n f (e x) := by
  obtain ⟨Ψ, hxΨ, hfeΨ⟩ := hfe
  have hx : he.localInverse (e x) = x := he.localInverse_left_inv he.localInverse_mem_target
  refine ⟨he.localInverse.trans Ψ, by simp [he.localInverse_mem_source, hx, hxΨ], fun y hy ↦ ?_⟩
  simpa [he.localInverse_right_inv hy.1] using hfeΨ hy.2

/-- **Cancelling a local diffeomorphism on the left.** If `f` is a `C^n` local diffeomorphism at
`e x`, the map `e` is continuous at `x`, and `f ∘ e` is a `C^n` local diffeomorphism at `x`, then
`e` is a `C^n` local diffeomorphism at `x`: near `x` it is `f ∘ e` followed by a local inverse of
`f`. Continuity of `e` cannot be dropped, since it is what keeps `e` near `x` inside the domain of
that local inverse. -/
theorem _root_.IsLocalDiffeomorphAt.of_comp_left {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕂 F' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {e : M → N} {f : N → P} {x : M}
    (hfe : IsLocalDiffeomorphAt I K n (f ∘ e) x) (hf : IsLocalDiffeomorphAt J K n f (e x))
    (he : ContinuousAt e x) : IsLocalDiffeomorphAt I J n e x := by
  obtain ⟨Ψ, hxΨ, hfeΨ⟩ := hfe
  -- shrink the source of `Ψ` to an open set which `e` maps into the domain of the local inverse
  obtain ⟨t, hte, ht, hxt⟩ := mem_nhds_iff.1 <|
    he.preimage_mem_nhds (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)
  refine ⟨(Ψ.restrOpen t ht).trans hf.localInverse, ?_, fun y hy ↦ ?_⟩
  · simp [hxΨ, hxt, ← hfeΨ hxΨ, hf.localInverse_mem_source]
  · obtain ⟨⟨hyΨ, hyt⟩, -⟩ : (y ∈ Ψ.source ∧ y ∈ t) ∧ _ := by simpa using hy
    simp [← hfeΨ hyΨ, hf.localInverse_left_inv (hte hyt)]

/-- The extended chart at `x` is a `C^n` local diffeomorphism to the model vector space at every
point of its source whose chart image lies in the interior of the chart target. -/
theorem isLocalDiffeomorphAt_extChartAt [IsManifold I n M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hy' : extChartAt I x y ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt I 𝓘(𝕂, E) n (extChartAt I x) y :=
  isLocalDiffeomorphAt_of_eqOn (by rw [extChartPartialDiffeomorph_source]; exact ⟨hy, hy'⟩)
    fun _ _ ↦ by simp

/-- The inverse of the extended chart at `x` is a `C^n` local diffeomorphism from the model vector
space at every point of the interior of the chart target. -/
theorem isLocalDiffeomorphAt_extChartAt_symm [IsManifold I n M] {x : M} {z : E}
    (hz : z ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) I n (extChartAt I x).symm z :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (extChartPartialDiffeomorph I n x).symm) (by simpa using hz)
    fun _ _ ↦ by simp

/-- **Local diffeomorphisms are detected in extended charts.** A map `f` continuous at an interior
point `x` with interior image `f x`, whose representative in the extended charts at `x` and `f x` is
a `C^n` local diffeomorphism at the chart image of `x`, is a `C^n` local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_writtenInExtChartAt [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hIx : I.IsInteriorPoint x) (hJfx : J.IsInteriorPoint (f x))
    (hf : ContinuousAt f x)
    (hw : IsLocalDiffeomorphAt 𝓘(𝕂, E) 𝓘(𝕂, F) n (writtenInExtChartAt I J x f)
      (extChartAt I x x)) :
    IsLocalDiffeomorphAt I J n f x := by
  -- Cancel the inverse chart on the right, then the chart at `f x` on the left.
  -- By definition, `writtenInExtChartAt I J x f` is
  -- `(extChartAt J (f x) ∘ f) ∘ (extChartAt I x).symm`.
  have h := hw.of_comp_right (f := extChartAt J (f x) ∘ f) (e := (extChartAt I x).symm)
    (isLocalDiffeomorphAt_extChartAt_symm ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp hIx))
  rw [extChartAt_to_inv] at h
  exact h.of_comp_left (isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source (f x))
    ((ModelWithCorners.isInteriorPoint_iff (I := J)).mp hJfx)) hf

end EqOn

end General

section InverseFunctionTheorem

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [CompleteSpace E] {I : ModelWithCorners 𝕂 E H}
  {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
  [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- **The inverse function theorem in a Banach space**, as a local diffeomorphism. If `g` is `C^n`
on an open set `t` with `1 ≤ n`, `a` belongs to `t`, and the derivative at `a` is a continuous
linear equivalence, then `g` is a `C^n` local diffeomorphism at `a`. -/
theorem isLocalDiffeomorphAt_of_fderiv_eq {g : E → F} {t : Set E} {a : E}
    (hg : ContDiffOn 𝕂 n g t) (ht : IsOpen t) (ha : a ∈ t) (hn : 1 ≤ n) {e : E ≃L[𝕂] F}
    (he : (e : E →L[𝕂] F) = fderiv 𝕂 g a) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) 𝓘(𝕂, F) n g a := by
  obtain ⟨Θ, rfl, hΘmem, hΘsub, hΘsymm⟩ := ContDiffOn.exists_openPartialHomeomorph hg ht ha hn he
  exact Θ.isLocalDiffeomorphAt_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 (hg.mono hΘsub))
    (contMDiffOn_iff_contDiffOn.2 hΘsymm) hΘmem

/-- **The inverse function theorem for manifolds.** If `f` is `C^n` on an open set `s` with
`1 ≤ n`, `x` belongs to `s` and is an interior point, and the differential at `x` is a
continuous linear equivalence, then `f` is a `C^n` local diffeomorphism at `x`.

Mathlib's `Mathlib/Geometry/Manifold/LocalDiffeomorph.lean` lists this implication as a TODO. -/
theorem isLocalDiffeomorphAt_of_mfderiv_eq (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n)
    {e : TangentSpace I x ≃L[𝕂] TangentSpace J (f x)}
    (he : (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) = mfderiv I J f x) :
    IsLocalDiffeomorphAt I J n f x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hmdiff : MDifferentiableAt I J f x :=
    (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hn0
  -- A surjective differential at an interior point has interior image.
  have hJfx : J.IsInteriorPoint (f x) :=
    hmdiff.isInteriorPoint_of_surjective_mfderiv (he ▸ e.surjective) hIx
  refine isLocalDiffeomorphAt_of_writtenInExtChartAt hIx hJfx hmdiff.continuousAt ?_
  -- The chart representative of `f` is `C^n` on an open neighbourhood `t` of `extChartAt I x x`.
  let t : Set E := interior (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (s ∩ f ⁻¹' (extChartAt J (f x)).source)
  have ht : IsOpen t :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      (hf.continuousOn.isOpen_inter_preimage hs (isOpen_extChartAt_source (f x)))
  have hxt : extChartAt I x x ∈ t := by
    refine ⟨(ModelWithCorners.isInteriorPoint_iff (I := I)).mp hIx, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact ⟨hx, mem_extChartAt_source (f x)⟩
  have hgt : ContDiffOn 𝕂 n (writtenInExtChartAt I J x f) t := by
    simp only [writtenInExtChartAt]
    exact ((contMDiffOn_iff.1 hf).2 x (f x)).mono fun _ hy ↦ ⟨interior_subset hy.1, hy.2⟩
  -- Its derivative there is `e`: the tangent spaces are the model spaces, and the model range is a
  -- neighbourhood of the chart image of the interior point `x`.
  have hfd : (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) =
      fderiv 𝕂 (writtenInExtChartAt I J x f) (extChartAt I x x) := by
    rw [he, hmdiff.mfderiv_abuse, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hIx)]
  exact isLocalDiffeomorphAt_of_fderiv_eq hgt ht hxt hn hfd

variable [BoundarylessManifold I M]

/-- **The inverse function theorem for manifolds**, global form: a `C^n` map (`1 ≤ n`) from a
boundaryless source manifold, all of whose differentials are continuous linear equivalences, is a
`C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_of_mfderiv_eq (hf : ContMDiff I J n f) (hn : 1 ≤ n)
    (he : ∀ y : M, ∃ e : TangentSpace I y ≃L[𝕂] TangentSpace J (f y),
      (e : TangentSpace I y →L[𝕂] TangentSpace J (f y)) = mfderiv I J f y) :
    IsLocalDiffeomorph I J n f := fun y => by
  obtain ⟨e, hey⟩ := he y
  exact isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) hf.contMDiffOn isOpen_univ (mem_univ y)
    BoundarylessManifold.isInteriorPoint hn hey

end InverseFunctionTheorem

end TauCeti
