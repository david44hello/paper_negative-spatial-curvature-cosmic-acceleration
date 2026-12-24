/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Riemannian.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Basic Riemannian bundle constructions

This file provides conversions between Mathlib's Riemannian bundle classes and bundled
Riemannian metrics, and records that the Riemannian norm of the differential of a `C¹` map
depends continuously on both the base point and the tangent vector. It also gives a
differentiability criterion for maps whose tangent maps preserve inner products.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`: package the metric of a
  `C^n` Riemannian bundle.
* `Bundle.ContMDiffRiemannianMetric.InducesRiemannianDistance`: express that a smooth metric
  induces the ambient Riemannian distance.
* `Bundle.ContMDiffRiemannianMetric.ext`: smooth Riemannian metrics with the same fibrewise inner
  products are equal.
* `Bundle.ContMDiffRiemannianMetric.InducesRiemannianDistance.toIsRiemannianManifold`: a metric
  that induces the Riemannian distance makes the manifold a Riemannian manifold once its metric
  bundle is installed.
* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner`: the packaged metric is
  the bundle's inner product.
* `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`: package the inner products of the
  fibres of a `C^n` Riemannian bundle, rather than those of a `RiemannianBundle` instance, as a
  `C^n` Riemannian metric; `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace_inner` says it is
  the fibre inner product.
* `Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle`: forgetting
  regularity after packaging recovers the bundle's metric.
* `Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle`: conversely, installing a metric as the
  `RiemannianBundle` instance makes its inner product the fiber inner product.
* `Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero`: view a continuous Riemannian bundle as
  a `C^0` Riemannian bundle.
* `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle`: conversely, view a `C^n`
  Riemannian bundle as a continuous Riemannian bundle.
* `IsContMDiffRiemannianBundle.vectorSpace`: the standard metric of an inner product space is
  analytic.
* `TauCeti.injective_mfderiv_of_inner_mfderiv`, `TauCeti.mdifferentiableAt_of_inner_mfderiv`: a
  map whose tangent map preserves the inner products has injective tangent map and is
  differentiable.
* `TauCeti.exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible`: an invertible differential
  preserving the inner products is a linear isometric equivalence of tangent spaces.
* `ContMDiffOn.continuousOn_norm_mfderiv_apply`: the norm `‖df_z ξ‖` is jointly continuous
  in `z` and `ξ` on an open domain.
* `ContMDiffOn.continuousOn_norm_mfderiv`: for a `C¹` map `f` from an open subset of a normed space
  to a Riemannian manifold, `z ↦ ‖df_z ξ‖` is continuous.
* `ContMDiff.isClosed_setOf_norm_mfderiv_le`: for a `C¹` map `f` between manifolds whose tangent
  spaces carry continuous Riemannian metrics, the tangent vectors `v` with `‖df v‖ ≤ c‖v‖` form a
  closed subset of the tangent bundle.
* `ContMDiffOn.contDiffOn_inner_mfderiv`: for a `C^(m+1)` map `f` from an open subset of a normed
  space to a `C^m` Riemannian manifold, `z ↦ ⟪df_z ξ, df_z η⟫` is `C^m`.
* `TauCeti.fromTangentSpaceₗᵢ x`: the identification of a tangent space of a real inner product
  space with the space itself, as a linear isometry for the standard Riemannian metric. It
  evaluates as `NormedSpace.fromTangentSpace x` (`TauCeti.fromTangentSpaceₗᵢ_apply`), and its
  underlying linear equivalence is the identity (`TauCeti.fromTangentSpaceₗᵢ_toLinearEquiv`).
* `TauCeti.inner_tangentSpace_congr` and `TauCeti.norm_tangentSpace_congr`: inner products and
  norms of vectors in the tangent spaces at two equal points agree.
* `TauCeti.mfderiv_mem_ball_of_apply_eq_self`: if `f` fixes `p` and its differential at `p`
  preserves the metric there, it maps every ball around the origin of `T_p M` into itself.
* `TauCeti.Manifold.inner_tangentSpace_vectorSpace` and
  `TauCeti.Manifold.inner_mfderiv_eq_inner_mvfderiv`: the canonical identification of a tangent
  space of a real inner-product space with the model space preserves inner products, and rewrites
  inner products of `mfderiv` into `mvfderiv`.
* `ContinuousLinearMap.norm_mfderiv_iterate_apply`: for a continuous linear map `A` of a real
  inner product space, the norm of the derivative of `Aⁿ` applied to a tangent vector is the norm
  of `Aⁿ` applied to that vector.
-/

public section

open Bundle Manifold
open scoped Bundle ContDiff Manifold

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Package the metric of a `C^n` Riemannian bundle as a `C^n` Riemannian metric. -/
noncomputable def ofIsContMDiffRiemannianBundle
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB n F V] :
    ContMDiffRiemannianMetric IB n F V where
  inner := RiemannianBundle.g.inner
  symm := RiemannianBundle.g.symm
  pos := RiemannianBundle.g.pos
  isVonNBounded := RiemannianBundle.g.isVonNBounded
  contMDiff := by
    obtain ⟨g, hg, hinner⟩ :=
      IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
    convert hg using 1
    funext x
    congr 1
    ext v w
    exact hinner x v w

/-- The Riemannian metric packaged from a `C^n` Riemannian bundle is its inner product. -/
@[simp]
theorem ofIsContMDiffRiemannianBundle_inner
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB n F V]
    (x : B) (v w : V x) :
    (ofIsContMDiffRiemannianBundle (IB := IB) (n := n) (F := F) (V := V)).inner x v w =
      RiemannianBundle.g.inner x v w := by
  rfl

/-- Once a `C^n` Riemannian metric `g` is installed as the `RiemannianBundle` instance, the inner
product of each fiber is `g.inner`. -/
theorem inner_riemannianBundle (g : ContMDiffRiemannianMetric IB n F V) (x : B) (v w : V x) :
    letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
    Inner.inner ℝ v w = g.inner x v w := by
  rfl

end Bundle.ContMDiffRiemannianMetric

namespace IsContMDiffRiemannianBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A `C^n` Riemannian bundle is a continuous Riemannian bundle. Like
`Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero`, this is a theorem rather than an instance:
the model `IB` and the smoothness `n` do not appear in its conclusion. -/
theorem toIsContinuousRiemannianBundle [IsContMDiffRiemannianBundle IB n F V] :
    IsContinuousRiemannianBundle F V := by
  obtain ⟨g, hg, hinner⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
  exact ⟨⟨g, hg.continuous, hinner⟩⟩

end IsContMDiffRiemannianBundle

namespace TauCeti

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

/-- At a point where the differential of `Φ` is invertible and preserves the Riemannian inner
products, it is a linear isometric equivalence of tangent spaces. -/
theorem exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible {Φ : M → N} {x : M}
    (hinv : (mfderiv I I' Φ x).IsInvertible)
    (hinner : ∀ v w : TangentSpace I x, ⟪mfderiv I I' Φ x v, mfderiv I I' Φ x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    ∃ e : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I' (Φ x), ∀ v, e v = mfderiv I I' Φ x v := by
  obtain ⟨A, hA⟩ := hinv
  have hAv : ∀ v, A v = mfderiv I I' Φ x v := fun v ↦ by rw [← hA, ContinuousLinearEquiv.coe_coe]
  refine ⟨LinearEquiv.isometryOfInner A.toLinearEquiv fun v w ↦ ?_, hAv⟩
  simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, hAv] using hinner v w

end TauCeti

section NormMFDeriv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Riemannian norm of the differential of a `C¹` map on an open subset of a normed
space is jointly continuous in the base point and the tangent vector. -/
theorem ContMDiffOn.continuousOn_norm_mfderiv_apply
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : F → M} {U : Set F} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hn : 1 ≤ n) (hU : IsOpen U) :
    ContinuousOn (fun z : F × F ↦ ‖mfderiv 𝓘(ℝ, F) I f z.1 z.2‖) (U ×ˢ Set.univ) := by
  intro z hz
  have hmap : ContinuousAt (tangentMap 𝓘(ℝ, F) I f)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm z) :=
    (hf.contMDiffAt (hU.mem_nhds hz.1)).continuousAt_tangentMap hn
  have h := hmap.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.continuousAt
  exact ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).continuousAt.comp
    h).continuousWithinAt

/-- Let `f` be a `C^n` map, `1 ≤ n`, from an open subset `U` of a real normed space to a manifold
whose tangent spaces carry a continuous Riemannian metric. For each fixed vector `ξ`, the
Riemannian norm of `df_z ξ` depends continuously on `z ∈ U`. -/
theorem ContMDiffOn.continuousOn_norm_mfderiv
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : F → M} {U : Set F} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hn : 1 ≤ n) (hU : IsOpen U) (ξ : F) :
    ContinuousOn (fun z ↦ ‖mfderiv 𝓘(ℝ, F) I f z ξ‖) U :=
  (hf.continuousOn_norm_mfderiv_apply hn hU).comp
    (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
    (fun _ hz ↦ ⟨hz, Set.mem_univ _⟩)

end NormMFDeriv


