/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Topology.VectorBundle.Riemannian.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Continuity and compactness in Riemannian vector bundles

In a vector bundle whose fibers carry inner products depending continuously on the base point,
the fiber norm is a continuous function on the total space.  When the model fiber is
finite-dimensional, this file proves that the vectors of norm at most `r` lying over a compact
subset of the base form a compact subset of the total space.  The compactness statement holds more
generally for fiber norms that are continuous on the total space and for which each
trivialization is locally bounded, as for the operator norm on covectors. Similarly, the pointwise
inner product of two continuous sections for a `Bundle.ContinuousRiemannianMetric`, which need not
be registered as a `RiemannianBundle` instance, is continuous.

This is the properness statement that turns a bound on the speed of a curve in the base together
with relative compactness of its image into relative compactness of its velocity lift.  The
part of the bundle lying over a compact set need not be compact on its own: the fibers of a
bundle with a positive-dimensional model fiber are noncompact, so the norm bound is what makes
the statement true.  The proof is local: near each point of the base, the fiber norm bounds the
model norm of the coordinates in the trivialization at that point (in the Riemannian case by
`eventually_norm_trivializationAt_lt`), so the coordinates of a convergent ultrafilter of bounded
vectors converge too.

Pulling a continuous metric back along a continuously evaluated family of linear maps gives a
continuous family of bilinear forms on a fixed finite-dimensional model. This does not require
continuous reference inner products on the fibres.

## Main results

* `TauCeti.inner_eq_of_totalSpaceMk_eq`: equal points in a bundle total space with fibrewise inner
  products have equal fibre inner products.
* `Continuous.norm_bundle`: the fiber norm of a continuous map into the fibers of a continuous
  Riemannian bundle is continuous, with `TauCeti.continuous_norm_bundle` its tautological case.
* `Bundle.Trivialization.continuousAt_norm_symmL`: in a continuous Riemannian bundle, the fiber
  norm of `e.symmL ℝ (b x) (w x)` is continuous at `x₀` when `b` and `w` are continuous at `x₀`
  and `b x₀ ∈ e.baseSet`.
* `Bundle.Trivialization.continuousOn_innerSL_comp_symmL`: the covectors `⟪η x, ·⟫` of a
  section continuous on a subset of the base set of a trivialization, read in it, are continuous
  there, with `Bundle.Trivialization.continuousAt_innerSL_comp_symmL` its version at a point.
* `IsOpen.norm_lt_bundle`: the vectors of norm less than `r` over an open set form an open subset
  of the total space.
* `IsCompact.norm_le_bundle`: the vectors of norm at most `r` over a compact set form a compact
  subset of the total space.
* `IsCompact.norm_le_bundle_of_continuous`: the same for a continuous fiber norm with locally
  bounded trivializations.
* `Bundle.RiemannianMetric.ext`: bare Riemannian metrics are equal when their fibrewise inner
  products agree.
* `Bundle.RiemannianBundle.ext`: two `RiemannianBundle` structures are equal when their
  fibrewise inner products agree.
* `Bundle.RiemannianMetric.inner_riemannianBundle`: the inner product induced by
  `[RiemannianBundle]` is `RiemannianBundle.g.inner`.
* `Bundle.RiemannianMetric.norm_eq_sqrt_inner`: the induced fiber norm equals the
  square root of the diagonal inner product.
* `Bundle.RiemannianMetric.isSymm_toBilinForm_inner`: the inner product of a Riemannian metric
  on a fiber is a symmetric bilinear form.
* `Bundle.RiemannianMetric.inner_self_nonneg`: the diagonal values `g(v, v)` of a metric are
  nonnegative.
* `Bundle.ContinuousRiemannianMetric.ext`: continuous Riemannian metrics are equal when their
  fibrewise inner products agree.
* `Bundle.RiemannianMetric.toContinuousRiemannianMetric`: a Riemannian metric whose induced fibre
  inner products vary continuously, as a continuous Riemannian metric.
* `Bundle.ContinuousRiemannianMetric.continuous_inner`: the pointwise inner product of two
  continuous maps into the fibers is continuous, with versions `continuousWithinAt_inner`,
  `continuousAt_inner` and `continuousOn_inner`.
* `Bundle.ContinuousRiemannianMetric.hasCompactSupport_inner`: the scalar pairing is compactly
  supported when either section is compactly supported.
-/

public section

open Bundle Filter Set
open scoped Topology

variable
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

section Norm

variable [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

variable {X : Type*} [TopologicalSpace X] {b : X → B} {v : ∀ x, E (b x)}

/-- Given a continuous map into the fibers of a continuous Riemannian bundle, its fiber norm is
a continuous function. -/
theorem Continuous.norm_bundle (hv : Continuous fun x ↦ (v x : TotalSpace F E)) :
    Continuous fun x ↦ ‖v x‖ := by
  simp only [norm_eq_sqrt_real_inner]
  exact (hv.inner_bundle hv).sqrt

namespace TauCeti

variable (F E) in
/-- In a continuous Riemannian bundle, the fiber norm is a continuous function on the total
space. -/
theorem continuous_norm_bundle : Continuous fun z : TotalSpace F E ↦ ‖z.snd‖ :=
  Continuous.norm_bundle (b := TotalSpace.proj) (v := fun z ↦ z.snd)
    (continuous_id.congr fun z ↦ (TotalSpace.eta z).symm)

end TauCeti

end Norm

section Compact

variable [FiniteDimensional ℝ F]

section General

variable [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The norm-bounded part of a normed vector bundle over a compact set is compact.** Let the
fibers of a vector bundle with finite-dimensional model fiber carry norms, such that the fiber
norm is continuous on the total space and each trivialization is bounded in norm near its base
point. Then the vectors of norm at most `r` lying over a compact subset of the base form a compact
subset of the total space. -/
theorem IsCompact.norm_le_bundle_of_continuous
    (hnorm : Continuous fun z : TotalSpace F E ↦ ‖z.snd‖)
    (hloc : ∀ x, ∃ C, ∀ᶠ y in 𝓝 x, ∀ w : E y,
      ‖(trivializationAt F E x).continuousLinearMapAt ℝ y w‖ ≤ C * ‖w‖)
    {K : Set B} (hK : IsCompact K) (r : ℝ) :
    IsCompact {z : TotalSpace F E | z.proj ∈ K ∧ ‖z.snd‖ ≤ r} := by
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun 𝒰 hS ↦ ?_
  -- The base points converge to some `x ∈ K`.
  obtain ⟨x, hxK, hx⟩ := hK.ultrafilter_le_nhds' (𝒰.map TotalSpace.proj)
    (Ultrafilter.mem_map.2 (mem_of_superset hS fun _ hz ↦ hz.1))
  replace hx : Tendsto (TotalSpace.proj : TotalSpace F E → B) 𝒰 (𝓝 x) := hx
  set e := trivializationAt F E x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨C, hC⟩ := hloc x
  have hU : {z : TotalSpace F E | z.proj ∈ e.baseSet ∧
      ∀ w, ‖e.continuousLinearMapAt ℝ z.proj w‖ ≤ C * ‖w‖} ∈ 𝒰 :=
    hx (inter_mem (e.open_baseSet.mem_nhds hxe) hC)
  -- The fiber coordinates in `e` are bounded, so they converge to some `v`.
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : F) (|C| * r)).ultrafilter_le_nhds'
    (𝒰.map fun z ↦ (e z).2) <| Ultrafilter.mem_map.2 <| mem_of_superset (inter_mem hS hU)
      fun z ⟨⟨_, hzr⟩, hzb, hzC⟩ ↦ by
        have h := hzC z.snd
        rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hzb] at h
        exact mem_closedBall_zero_iff.2 <| h.trans <|
          (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hzr (abs_nonneg C))
  -- `hv` is about the second coordinate of `e`, which is `(e z).2` by definition.
  replace hv : Tendsto (fun z ↦ (e z).2) (𝒰 : Filter (TotalSpace F E)) (𝓝 v) := hv
  -- So the vectors converge to the vector with coordinates `(x, v)`.
  have hsource : e.source ∈ 𝒰 := mem_of_superset hU fun z hz ↦ e.mem_source.2 hz.1
  have he : Tendsto e 𝒰 (𝓝 (x, v)) :=
    -- A pair is determined by its components; the second components agree by `rfl`.
    (hx.prodMk_nhds hv).congr' (mem_of_superset hsource fun z hz ↦
      show (z.proj, (e z).2) = e z from Prod.ext (e.coe_fst hz).symm rfl)
  have hlim : (𝒰 : Filter (TotalSpace F E)) ≤ 𝓝 (e.toOpenPartialHomeomorph.symm (x, v)) :=
    tendsto_id'.1 <| ((e.continuousAt_symm (e.mem_target.2 hxe)).tendsto.comp he).congr'
      (mem_of_superset hsource fun z hz ↦ e.left_inv hz)
  refine ⟨_, ⟨?_, ?_⟩, hlim⟩
  · rwa [e.proj_symm_apply' hxe]
  · exact (isClosed_le hnorm continuous_const).mem_of_tendsto hlim
      (mem_of_superset hS fun _ hz ↦ hz.2)

end General

variable [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- **The norm-bounded part of a Riemannian bundle over a compact set is compact.** In a
continuous Riemannian vector bundle with finite-dimensional model fiber, the vectors of norm at
most `r` lying over a compact subset of the base form a compact subset of the total space. -/
theorem IsCompact.norm_le_bundle {K : Set B} (hK : IsCompact K) (r : ℝ) :
    IsCompact {z : TotalSpace F E | z.proj ∈ K ∧ ‖z.snd‖ ≤ r} :=
  hK.norm_le_bundle_of_continuous (TauCeti.continuous_norm_bundle F E)
    (fun x ↦ (eventually_norm_trivializationAt_lt F E x).imp fun _ h ↦
      h.2.mono fun _ hy ↦ (ContinuousLinearMap.le_of_opNorm_le _ hy.le)) r

end Compact


