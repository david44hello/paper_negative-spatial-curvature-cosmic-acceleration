/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.PullbackGroupoid
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Diffeomorph.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# A manifold carrying a chosen Riemannian metric

The Riemannian API (gradient, volume density, Levi-Civita connection, curvature) is driven by a
`RiemannianBundle` instance on the tangent bundle. Comparing two metrics `g` and `g'` on the same
manifold `M`, for instance a metric and a conformal rescaling of it, would require two
incompatible instances on the same carrier. Instead, `TauCeti.WithMetric g` is a copy of `M`
whose `RiemannianBundle` instance is `g`; different metrics give different copies, and each
copy has exactly one metric instance.

The copy carries the topology, charts and manifold structure of `M`, transported along the
tautological equivalence `ofWithMetric : WithMetric g → M`, and the Borel `σ`-algebra of that
topology. The map `ofWithMetric` is a diffeomorphism of every order, its differential is the
identity of the model space, and the metric of the copy is the pullback of `g` along it. Two
copies of `M` are related by the identity diffeomorphism
`TauCeti.WithMetric.diffeomorphWithMetric`.

## Main definitions

* `TauCeti.WithMetric g`: the manifold `M` with the Riemannian metric `g`, together with the
  conversions `TauCeti.WithMetric.toWithMetric` and `TauCeti.WithMetric.ofWithMetric`.
* `TauCeti.WithMetric.diffeomorph`: the diffeomorphism `WithMetric g ≃ M`.
* `TauCeti.WithMetric.diffeomorphWithMetric`: the identity diffeomorphism between the copies of
  `M` carrying two metrics.
* `TauCeti.WithMetric.metric`: the metric of the copy, the pullback of `g` along `ofWithMetric`,
  installed as its `RiemannianBundle` instance.

## Main results

* `TauCeti.WithMetric.mfderiv_ofWithMetric`: the differential of `ofWithMetric` is the identity.
* `TauCeti.WithMetric.mfderiv_comp_ofWithMetric`: the chain rule for a function read on the copy,
  without a differentiability hypothesis.
* `TauCeti.WithMetric.inner_def`: the inner product of the copy is `g` evaluated on the
  transported tangent vectors.
* `TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame`: the chart frames of the copy are
  those of `M`.
-/

public section

open Bundle Set
open scoped Manifold ContDiff NNReal Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The manifold `M` carrying the Riemannian metric `g`: a copy of `M` whose `RiemannianBundle`
instance is `g`. Distinct metrics on `M` give distinct copies, so that two metrics can be compared
without installing two metric instances on one carrier. -/
@[ext]
structure WithMetric (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) where
  /-- The point of `M` regarded as a point of the copy carrying `g`. -/
  toWithMetric (g) ::
  /-- The underlying point of `M`. -/
  ofWithMetric : M

namespace WithMetric

section Charts

variable (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))

/-- The tautological equivalence between the copy of `M` carrying `g` and `M`. -/
def equiv : WithMetric g ≃ M where
  toFun := ofWithMetric
  invFun := toWithMetric g
  left_inv _ := rfl
  right_inv _ := rfl

variable {g} in
theorem ofWithMetric_injective : Function.Injective (ofWithMetric : WithMetric g → M) :=
  (equiv g).injective

/-- The copy of `M` carrying `g` has the topology of `M`. -/
instance : TopologicalSpace (WithMetric g) :=
  TopologicalSpace.induced ofWithMetric ‹_›

/-- The tautological homeomorphism between the copy of `M` carrying `g` and `M`. -/
def homeomorph : WithMetric g ≃ₜ M where
  toEquiv := equiv g
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem coe_homeomorph : ⇑(homeomorph g) = ofWithMetric :=
  (rfl)

/-- The copy of `M` carrying `g` has the charts of `M`, precomposed with `ofWithMetric`. -/
instance : ChartedSpace H (WithMetric g) :=
  (homeomorph g).pullbackChartedSpace

/-- The chart transitions of the copy are those of `M`, so it is a manifold of the same
smoothness. -/
instance {k : ℕ∞ω} [IsManifold I k M] : IsManifold I k (WithMetric g) :=
  (homeomorph g).pullback_isManifold I k

variable {g}

theorem extChartAt_apply (α x : WithMetric g) :
    extChartAt I α x = extChartAt I α.ofWithMetric x.ofWithMetric :=
  (rfl)

theorem extChartAt_symm_apply (α : WithMetric g) (z : E) :
    (extChartAt I α).symm z = toWithMetric g ((extChartAt I α.ofWithMetric).symm z) :=
  (rfl)

end Charts

variable {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

section Diffeomorph

variable (g) in
/-- The tautological diffeomorphism, of every order, between the copy of `M` carrying `g` and
`M`. -/
def diffeomorph (k : ℕ∞ω) : WithMetric g ≃ₘ^k⟮I, I⟯ M :=
  (homeomorph g).pullbackDiffeomorph I k

@[simp]
theorem coe_diffeomorph (k : ℕ∞ω) : ⇑(diffeomorph g k) = ofWithMetric :=
  (homeomorph g).coe_pullbackDiffeomorph I k

end Diffeomorph

section Derivatives

theorem continuous_ofWithMetric : Continuous (ofWithMetric : WithMetric g → M) :=
  (homeomorph g).continuous

theorem continuous_toWithMetric : Continuous (toWithMetric g) :=
  (homeomorph g).symm.continuous

/-- In charts, `ofWithMetric` is the identity near the base point. -/
private theorem writtenInExtChartAt_ofWithMetric_eventuallyEq (x : WithMetric g) :
    writtenInExtChartAt I I x ofWithMetric =ᶠ[𝓝[range I] extChartAt I x x] id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x.ofWithMetric] with z hz
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_symm_apply]
  exact (extChartAt I x.ofWithMetric).right_inv hz

/-- In charts, `toWithMetric g` is the identity near the base point. -/
private theorem writtenInExtChartAt_toWithMetric_eventuallyEq (x : M) :
    writtenInExtChartAt I I x (toWithMetric g) =ᶠ[𝓝[range I] extChartAt I x x] id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_apply]
  exact (extChartAt I x).right_inv hz

/-- `ofWithMetric` is a diffeomorphism, hence smooth of every order. -/
theorem contMDiff_ofWithMetric {k : ℕ∞ω} :
    ContMDiff I I k (ofWithMetric : WithMetric g → M) :=
  coe_diffeomorph (g := g) k ▸ (diffeomorph g k).contMDiff

/-- The differential of `ofWithMetric` is the identity of the model space. -/
theorem hasMFDerivAt_ofWithMetric (x : WithMetric g) :
    HasMFDerivAt I I ofWithMetric x (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  ⟨continuous_ofWithMetric.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (writtenInExtChartAt_ofWithMetric_eventuallyEq x)
    ((writtenInExtChartAt_ofWithMetric_eventuallyEq x).eq_of_nhdsWithin (mem_range_self _))⟩

/-- The differential of `toWithMetric g` is the identity of the model space. -/
theorem hasMFDerivAt_toWithMetric (x : M) :
    HasMFDerivAt I I (toWithMetric g) x (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  ⟨continuous_toWithMetric.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (writtenInExtChartAt_toWithMetric_eventuallyEq x)
    ((writtenInExtChartAt_toWithMetric_eventuallyEq x).eq_of_nhdsWithin (mem_range_self _))⟩

/-! The tangent spaces `TangentSpace I x` of a point `x` of the copy and
`TangentSpace I x.ofWithMetric` of the underlying point of `M` are both, by definition, the model
space `E`. The following lemmas state that the differentials of `ofWithMetric` and `toWithMetric g`
are the identity under this identification; later statements comparing tangent vectors of the copy
with tangent vectors of `M` go through these lemmas rather than through the identification. -/

/-- The differential of `ofWithMetric` is the identity of the model space. -/
theorem mfderiv_ofWithMetric (x : WithMetric g) :
    mfderiv I I ofWithMetric x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  (hasMFDerivAt_ofWithMetric x).mfderiv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map out of `M` is differentiable at a point exactly when it is differentiable as a map out
of the copy of `M`. -/
theorem mdifferentiableAt_comp_ofWithMetric_iff {u : M → M'} {x : WithMetric g} :
    MDifferentiableAt I I' (u ∘ ofWithMetric) x ↔ MDifferentiableAt I I' u x.ofWithMetric := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x (hasMFDerivAt_ofWithMetric x).mdifferentiableAt⟩
  exact h.comp (g := u ∘ ofWithMetric) (f := toWithMetric g) x.ofWithMetric
    (hasMFDerivAt_toWithMetric x.ofWithMetric).mdifferentiableAt

/-- The chain rule along `ofWithMetric`. Since `ofWithMetric` is a diffeomorphism, it holds
without a differentiability hypothesis on `u`. -/
theorem mfderiv_comp_ofWithMetric (u : M → M') (x : WithMetric g) :
    mfderiv I I' (u ∘ ofWithMetric) x =
      (mfderiv I I' u x.ofWithMetric).comp (mfderiv I I ofWithMetric x) := by
  by_cases h : MDifferentiableAt I I' u x.ofWithMetric
  · exact mfderiv_comp x h (hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.zero_comp,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_comp_ofWithMetric_iff.not.2 h)]

end Derivatives

section Metric

variable [FiniteDimensional ℝ E]

variable (g) in
/-- The metric of the copy of `M` carrying `g`: the pullback of `g` along `ofWithMetric`. -/
def metric : ContMDiffRiemannianMetric I n E (fun x : WithMetric g ↦ TangentSpace I x) :=
  g.pullback ofWithMetric contMDiff_ofWithMetric fun x ↦ by
    rw [mfderiv_ofWithMetric]
    exact Function.injective_id

/-- The copy of `M` carrying `g` has the metric `g`. -/
instance : RiemannianBundle (fun x : WithMetric g ↦ TangentSpace I x) :=
  ⟨(metric g).toRiemannianMetric⟩

/-- The inner product of two tangent vectors of the copy of `M` carrying `g` is `g` evaluated on
the corresponding tangent vectors of `M`. -/
theorem inner_def (x : WithMetric g) (v w : TangentSpace I x) :
    inner ℝ v w =
      g.inner x.ofWithMetric (mfderiv I I ofWithMetric x v) (mfderiv I I ofWithMetric x w) :=
  ContMDiffRiemannianMetric.pullback_inner _ _ _ _ x v w

end Metric

end WithMetric

end TauCeti
