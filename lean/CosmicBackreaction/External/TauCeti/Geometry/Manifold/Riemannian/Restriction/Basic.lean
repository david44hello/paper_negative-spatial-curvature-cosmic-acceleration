/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Distance
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Restrictions of Riemannian metrics

This file restricts a `C^n` Riemannian metric to an open submanifold. Mathlib models the tangent
space of a manifold on the model vector space itself, so the restricted metric is pointwise the
ambient metric; the content is that this family is `C^n` for the inherited manifold and tangent
bundle structures.

It also restricts a `C^n` metric on `M × ℝ` to the manifold with boundary `M × [a, b]`, as the
pullback along the inclusion, whose differential is invertible also at the boundary.

## Main definitions

* `Bundle.RiemannianMetric.restrictOpenTangentSpace`: restriction of a fibrewise Riemannian metric.
* `Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace`: restriction of a `C^n` Riemannian
  metric.
* `Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_eq_of_inner_eq`: metrics that agree
  on an open set have equal restrictions to it.
* `Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_rescale`: restricting a conformally
  rescaled metric commutes with rescaling.
* `TauCeti.Manifold.contMDiffRiemannianMetricOpen`: the ambient instance metric restricted to an
  open submanifold.
* `TauCeti.Manifold.tangentSpaceOpenLinearIsometryEquiv`: for the inherited metric, the
  identification of the tangent spaces of an open submanifold and of the ambient manifold is a
  linear isometric equivalence.
* `TauCeti.Manifold.instRiemannianBundleOpen`,
  `TauCeti.Manifold.instIsContinuousRiemannianBundleOpen`, and
  `TauCeti.Manifold.instIsContMDiffRiemannianBundleOpen`: the corresponding scoped instances.
* `Bundle.ContMDiffRiemannianMetric.riemannianBundle_restrictOpenTangentSpace_eq`: restricting the
  ambient `RiemannianBundle` of a bundled metric `g` to an open submanifold agrees with installing
  `g.restrictOpenTangentSpace`.
* `TauCeti.Manifold.pathELength_subtypeVal_comp`: the length of a curve in an open submanifold
  equals the length of its composition with the inclusion into the ambient manifold.
* `TopologicalSpace.Opens.riemannianEDist_le_riemannianEDist_subtype`: restriction to an open
  submanifold cannot decrease Riemannian distance.
* `Bundle.ContMDiffRiemannianMetric.restrictIcc`: the restriction of a metric on `M × ℝ` to
  `M × [a, b]`.

The three instances are in the `TauCeti` scope; use `open scoped TauCeti` to install them. In
particular, under the usual separation hypotheses this makes `EMetricSpace.ofRiemannianMetric`
available on the open submanifold.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 1, §2.
-/

public section

open Bundle Filter Manifold TopologicalSpace
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Bundle.RiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Restrict a Riemannian metric on a tangent bundle to an open submanifold. -/
noncomputable def restrictOpenTangentSpace
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    RiemannianMetric (fun x : U ↦ TangentSpace I x) where
  inner := TauCeti.Manifold.restrictOpenTangentSpaceBilinear g.inner U
  symm x v w := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact g.symm x.val _ _
  pos x v hv := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact g.pos x.val _
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearEquiv.map_ne_zero_iff.mpr hv)
  continuousAt x := by
    have h : ContinuousAt (fun v : TangentSpace I x ↦
        g.inner x.val (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)) 0 :=
      (g.continuousAt x.val).comp_of_eq
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).continuousAt (map_zero _)
    simpa only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply] using h
  isVonNBounded x := by
    have heq : {v | TauCeti.Manifold.restrictOpenTangentSpaceBilinear g.inner U x v v < 1} =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap ''
          {v | g.inner x.val v v < 1} := by
      simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.image_symm_eq_preimage,
        Set.preimage_ofPred_eq]
    rw [heq]
    exact (g.isVonNBounded x.val).image
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap

/-- Restricting a Riemannian metric evaluates the ambient metric through the canonical tangent-space
identification. -/
@[simp]
theorem restrictOpenTangentSpace_inner
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).inner x v w =
      g.inner (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w) :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply g.inner U x v w

end Bundle.RiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Restrict a `C^n` Riemannian metric on a manifold to an open submanifold. -/
noncomputable def restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    ContMDiffRiemannianMetric I n E (fun x : U ↦ TangentSpace I x) :=
  { g.toRiemannianMetric.restrictOpenTangentSpace U with
  contMDiff x := TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear (g.contMDiff x) }

/-- Restricting a `C^n` Riemannian metric evaluates the ambient metric through the canonical
tangent-space identification. -/
@[simp]
theorem restrictOpenTangentSpace_inner
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).inner x v w =
      g.inner (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w) := by
  exact Bundle.RiemannianMetric.restrictOpenTangentSpace_inner g.toRiemannianMetric U x v w

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The `C^n` Riemannian metric on an open submanifold obtained by restricting the ambient
metric. -/
noncomputable def contMDiffRiemannianMetricOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    ContMDiffRiemannianMetric I n E (fun x : U ↦ TangentSpace I x) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := n) (F := E) (V := fun x : M ↦ TangentSpace I x)).restrictOpenTangentSpace U

/-- The restricted Riemannian metric is the ambient metric under the canonical identification of
tangent spaces. -/
@[simp]
theorem contMDiffRiemannianMetricOpen_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (U : Opens M) (x : U) (v w : TangentSpace I x) :
    (contMDiffRiemannianMetricOpen (I := I) (n := n) U).inner x v w =
      RiemannianBundle.g.inner (x : M)
        (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  simpa only [contMDiffRiemannianMetricOpen,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] using
    Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner
    (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := n) (F := E) (V := fun x : M ↦ TangentSpace I x)) U x v w

end TauCeti.Manifold

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open submanifold inherits the ambient Riemannian bundle (fibrewise inner product). -/
@[instance_reducible]
noncomputable def Manifold.instRiemannianBundleOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (U : Opens M) :
  RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
  ⟨RiemannianBundle.g.restrictOpenTangentSpace U⟩

scoped[TauCeti] attribute [instance] Manifold.instRiemannianBundleOpen

section IsManifold

variable {n : ℕ∞ω} [IsManifold I 1 M]

-- (4.35.0 backport) instIsContinuousRiemannianBundleOpen omitted in cut-out

/-- The restricted Riemannian bundle is as `C^n` as the ambient one. -/
theorem Manifold.instIsContMDiffRiemannianBundleOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    IsContMDiffRiemannianBundle I n E (fun x : U ↦ TangentSpace I x) := by
  let g := Manifold.contMDiffRiemannianMetricOpen (I := I) (n := n) U
  exact ⟨g.inner, g.contMDiff, by
    intro x v w
    exact (Bundle.RiemannianMetric.restrictOpenTangentSpace_inner
      RiemannianBundle.g U x v w).trans
        (Manifold.contMDiffRiemannianMetricOpen_inner (I := I) (n := n) U x v w).symm⟩

scoped[TauCeti] attribute [instance] Manifold.instIsContMDiffRiemannianBundleOpen

end IsManifold

namespace Manifold

/-- The inner product installed on an open submanifold is the ambient inner product under the
canonical tangent-space identification. -/
@[simp]
theorem inner_tangentSpace_open
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    letI := instRiemannianBundleOpen (I := I) U
    inner ℝ v w = RiemannianBundle.g.inner (x : M)
      (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) := by
  exact Bundle.RiemannianMetric.restrictOpenTangentSpace_inner RiemannianBundle.g U x v w

end Manifold

end TauCeti


