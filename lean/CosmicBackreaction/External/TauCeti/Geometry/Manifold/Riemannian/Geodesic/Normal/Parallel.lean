/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Connection.Joint
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
public import CosmicBackreaction.External.TauCeti.Analysis.ODE.DysonSeries
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Parallel transport along normal radial geodesics

A normal orthonormal frame identifies the parallel-field equation with a linear operator ODE
on the initial tangent space. A smooth extension of the connection coefficients near
a prescribed closed radial segment allows the Dyson series to solve this equation.
Reconstruction in the moving frame gives tangent fields whose Levi-Civita derivative
vanishes. Metric compatibility proves inner-product preservation, and finite dimensionality
then gives linear isometry equivalences between the endpoint tangent spaces.

The coefficient extension is auxiliary: all statements on the radial segment use the original
geometric connection operator. On a prescribed segment containing `0` the construction is
geometric parallel transport from `p`, and so does not depend on the segment
(`radialParallelLinearMap_eq_of_mem`); outside the segment it carries no geometric meaning.
Neither a prescribed parallel frame nor a model scalar equation is assumed.

The inverse radial-frame coordinates reconstruct tangent vectors and preserve their norm.
Differentiating these coordinates reads the covariant derivative in the parallel frame.

See J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}

variable [I.Boundaryless] [T2Space M]

namespace IsNormalDomain

private theorem exists_radialConnectionExtension (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (_hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) :
    ∃ A : ℝ → TangentSpace I p →L[ℝ] TangentSpace I p,
      ContDiff ℝ ∞ A ∧ ∀ t ∈ Icc l r, A =ᶠ[𝓝 t]
        (fun s : ℝ ↦ -b.normalFrameConnectionOperator (U := U) v
          (riemannianExp I M p (s • v))) := by
  obtain ⟨A, hA, -, -, -, hEq⟩ :=
    (h.contDiffOn_normalFrameConnectionOperator_radial b v).neg
      |>.exists_contDiff_eventuallyEq_on_isCompact isCompact_Icc
        (h.isOpen.preimage (continuous_id.smul continuous_const)) hseg
  exact ⟨A, hA, hEq⟩

private def radialConnectionExtension (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) :
    ℝ → TangentSpace I p →L[ℝ] TangentSpace I p :=
  Classical.choose (h.exists_radialConnectionExtension b v hlr hseg)

private theorem contDiff_radialConnectionExtension (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) :
    ContDiff ℝ ∞ (h.radialConnectionExtension b v hlr hseg) :=
  (Classical.choose_spec (h.exists_radialConnectionExtension b v hlr hseg)).1

private theorem radialConnectionExtension_eventuallyEq (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) :
    ∀ t ∈ Icc l r, h.radialConnectionExtension b v hlr hseg =ᶠ[𝓝 t]
      (fun s : ℝ ↦ -b.normalFrameConnectionOperator (U := U) v
        (riemannianExp I M p (s • v))) :=
  (Classical.choose_spec (h.exists_radialConnectionExtension b v hlr hseg)).2

/-- The Dyson solution for the normal-frame parallel equation near a closed radial segment.

It is built from an auxiliary smooth extension of the connection coefficients, so it solves the
geometric coefficient equation only at parameters of the prescribed segment `Icc l r`. When that
segment contains `0`, its frame reconstruction is geometric parallel transport from `p` along
the radial geodesic at every parameter of the segment, independently of the segment chosen
(`radialParallelCoefficients_eq_of_mem`). Outside the segment its values depend on the
auxiliary extension. -/
def radialParallelCoefficients (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (t : ℝ) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  TauCeti.dysonSeriesLeft (h.radialConnectionExtension b v hlr hseg) t

/-- The coefficient propagator starts at the identity. -/
@[simp]
theorem radialParallelCoefficients_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) :
    h.radialParallelCoefficients b v hlr hseg 0 = 1 := by
  exact TauCeti.dysonSeriesLeft_zero _

/-- The coefficient propagator is smooth. -/
theorem contDiff_radialParallelCoefficients (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) :
    ContDiff ℝ ∞ (h.radialParallelCoefficients b v hlr hseg) := by
  rw [contDiff_infty]
  intro n
  exact (TauCeti.contDiff_dysonSeriesLeft
    ((h.contDiff_radialConnectionExtension b v hlr hseg).of_le (m := (n : ℕ∞ω))
      (by simp))).of_le (by exact_mod_cast Nat.le_succ n)

/-- The frame reconstruction of the coefficient propagator at the radial parameter `t`.

When `t` and `0` both lie in the prescribed segment `Icc l r`, this is parallel transport from
`p` along the radial geodesic `s ↦ exp_p (s • v)` (see `alongCurve_radialParallel_eq_zero` and
`radialParallelLinearMap_eq_of_mem`). For other parameters it depends on the auxiliary
coefficient extension and carries no geometric meaning. -/
def radialParallelLinearMap (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (v : TangentSpace I p) {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (t : ℝ) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (t • v)) where
  toFun a := b.normalFrameExpansion (U := U) (riemannianExp I M p (t • v))
    (radialParallelCoefficients (U := U) h b v hlr hseg t a)
  map_add' a a' := by simp
  map_smul' c a := by simp

/-- The radial transport map reconstructs the Dyson solution in the moving orthonormal frame.
This is parallel transport only at parameters of a prescribed segment containing `0`. -/
theorem radialParallelLinearMap_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (v : TangentSpace I p) {l r : ℝ} (hlr : l ≤ r)
    (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (t : ℝ) (a : TangentSpace I p) :
    radialParallelLinearMap (U := U) h b v hlr hseg t a =
      b.normalFrameExpansion (U := U) (riemannianExp I M p (t • v))
        (radialParallelCoefficients (U := U) h b v hlr hseg t a) := by rfl

/-- Covariant differentiation of a reconstructed field is its coefficient derivative plus
connection. -/
theorem inner_alongCurve_normalFrameExpansion (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {y : ℝ → TangentSpace I p} {t : ℝ} {y' : TangentSpace I p}
    (hy : HasDerivAt y y' t) (ht : t • v ∈ U) (k : ι) :
    ⟪normalOrthonormalFrame I M p U b k (riemannianExp I M p (t • v)),
      alongCurve (leviCivitaConnection I M)
        (fun s : ℝ ↦ riemannianExp I M p (s • v))
        (fun s ↦ b.normalFrameExpansion (U := U) (riemannianExp I M p (s • v)) (y s)) t⟫_ℝ =
      ⟪b k, y' + b.normalFrameConnectionOperator (U := U) v
        (riemannianExp I M p (t • v)) (y t)⟫_ℝ := by
  set γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  let e := fun i s ↦ normalOrthonormalFrame I M p U b i (γ s)
  have hq : γ t ∈ riemannianExp I M p '' U := mem_image_of_mem _ ht
  have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • v) := contDiff_id.smul contDiff_const
  have hγ : MDiffAt γ t :=
    ((contMDiffAt_riemannianExp (h.subset_expDomain ht)).comp t
      hlin.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have he (i : ι) : MDiffAt (T% (normalOrthonormalFrame I M p U b i)) (γ t) :=
    ((h.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
      (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hecoord (i : ι) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (e i) (γ t)) t :=
    differentiableAt_sectionCoord γ (e i) ((he i).comp t hγ)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hcoeff (i : ι) : HasDerivAt (fun s ↦ ⟪b i, y s⟫_ℝ) ⟪b i, y'⟫_ℝ t :=
    (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t hy
  have hterm (i : ι) : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun s ↦ ⟪b i, y s⟫_ℝ • e i s) (γ t)) t := by
    rw [sectionCoord_fun_smul]
    exact (hcoeff i).differentiableAt.smul (hecoord i)
  have hframe (i : ι) : alongCurve (leviCivitaConnection I M) γ (e i) t =
      leviCivitaConnection I M (normalOrthonormalFrame I M p U b i) (γ t)
        (normalCoordinateField I M p U v (γ t)) := by
    rw [alongCurve_pullback (leviCivitaConnection I M) γ _
      (hasMFDerivAt_curveVelocity hγ) (he i),
      h.curveVelocity_riemannianExp_smul_eq_normalCoordinateField ht]
  have hexp : (fun s ↦ b.normalFrameExpansion (U := U) (γ s) (y s)) =
      (fun s ↦ ∑ i, ⟪b i, y s⟫_ℝ • e i s) := by
    funext s
    exact b.normalFrameExpansion_apply (γ s) (y s)
  rw [hexp, alongCurve_sum _ _ Finset.univ _ (fun i _ ↦ hterm i), inner_sum]
  simp only [alongCurve_smul _ _ _ _ (hcoeff _).differentiableAt (hecoord _),
    (hcoeff _).deriv, hframe, inner_add_right, real_inner_smul_right]
  rw [Finset.sum_add_distrib, OrthonormalBasis.inner_normalFrameConnectionOperator]
  have horth := orthonormal_iff_ite.mp (h.orthonormal_normalOrthonormalFrame b hq)
  have hfirst : ∑ i, ⟪b i, y'⟫_ℝ *
      ⟪normalOrthonormalFrame I M p U b k (γ t), e i t⟫_ℝ = ⟪b k, y'⟫_ℝ := by
    simp [e, horth]
  rw [hfirst]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [γ]
  rw [OrthonormalBasis.normalFrameConnectionCoefficient_apply, mul_comm]
  congr 1
  exact real_inner_comm _ _

/-- A differentiable coefficient path reconstructs a differentiable tangent field along a radial
curve. -/
theorem differentiableAt_sectionCoord_normalFrameExpansion (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {y : ℝ → TangentSpace I p} {t : ℝ} (hy : DifferentiableAt ℝ y t) (ht : t • v ∈ U) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E)
      (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (fun s ↦ b.normalFrameExpansion (U := U) (riemannianExp I M p (s • v)) (y s))
      (riemannianExp I M p (t • v))) t := by
  set γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  have hq : γ t ∈ riemannianExp I M p '' U := mem_image_of_mem _ ht
  have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • v) := contDiff_id.smul contDiff_const
  have hγ : MDiffAt γ t :=
    ((contMDiffAt_riemannianExp (h.subset_expDomain ht)).comp t
      hlin.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hecoord (i : ι) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (fun s ↦ normalOrthonormalFrame I M p U b i (γ s)) (γ t)) t :=
    differentiableAt_sectionCoord γ _
      ((((h.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
        (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)).comp t hγ)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hexp : (fun s ↦ b.normalFrameExpansion (U := U) (γ s) (y s)) =
      (fun s ↦ ∑ i, ⟪b i, y s⟫_ℝ • normalOrthonormalFrame I M p U b i (γ s)) := by
    funext s
    exact b.normalFrameExpansion_apply (γ s) (y s)
  rw [hexp, sectionCoord_fun_sum]
  apply DifferentiableAt.fun_sum
  intro i _
  rw [sectionCoord_fun_smul]
  exact ((innerSL ℝ (b i)).differentiableAt.comp t hy).smul (hecoord i)

/-- Solving the geometric coefficient equation gives a parallel tangent field. -/
theorem alongCurve_normalFrameExpansion_eq_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {y : ℝ → TangentSpace I p} {t : ℝ}
    (hy : HasDerivAt y (-b.normalFrameConnectionOperator (U := U) v
      (riemannianExp I M p (t • v)) (y t)) t) (ht : t • v ∈ U) :
    alongCurve (leviCivitaConnection I M)
      (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (fun s ↦ b.normalFrameExpansion (U := U) (riemannianExp I M p (s • v)) (y s)) t = 0 := by
  let γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  have hq : γ t ∈ riemannianExp I M p '' U := mem_image_of_mem _ ht
  let bq : OrthonormalBasis ι ℝ (TangentSpace I (γ t)) :=
    OrthonormalBasis.mk (h.orthonormal_normalOrthonormalFrame b hq)
      ((h.isLocalFrameOn_normalOrthonormalFrame b).generating hq)
  have hzero (k : ι) :
      ⟪bq k, alongCurve (leviCivitaConnection I M) γ
        (fun s ↦ b.normalFrameExpansion (U := U) (γ s) (y s)) t⟫_ℝ = 0 := by
    have hh := h.inner_alongCurve_normalFrameExpansion b v hy ht k
    simpa only [neg_add_cancel, inner_zero_right, bq, OrthonormalBasis.coe_mk] using hh
  rw [← bq.sum_repr' (alongCurve (leviCivitaConnection I M) γ
    (fun s ↦ b.normalFrameExpansion (U := U) (γ s) (y s)) t)]
  simp only [hzero, zero_smul, Finset.sum_const_zero]

/-- On the radial segment, the propagator solves the normal-frame connection equation. -/
theorem hasDerivAt_radialParallelCoefficients_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U)
    (a : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc l r) :
    HasDerivAt (fun s ↦ radialParallelCoefficients (U := U) h b v hlr hseg s a)
      (-b.normalFrameConnectionOperator (U := U) v (riemannianExp I M p (t • v))
        (radialParallelCoefficients (U := U) h b v hlr hseg t a)) t := by
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply
    (h.contDiff_radialConnectionExtension b v hlr hseg).continuous a t
  have heq := (h.radialConnectionExtension_eventuallyEq b v hlr hseg t ht).eq_of_nhds
  simpa only [heq, radialParallelCoefficients, neg_apply] using hd

/-- The reconstructed Dyson field is parallel on the prescribed radial segment. -/
theorem alongCurve_radialParallel_eq_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U)
    (a : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc l r) :
    alongCurve (leviCivitaConnection I M)
      (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (fun s ↦ b.normalFrameExpansion (U := U) (riemannianExp I M p (s • v))
        (radialParallelCoefficients (U := U) h b v hlr hseg s a)) t = 0 := by
  exact h.alongCurve_normalFrameExpansion_eq_zero b v
    (h.hasDerivAt_radialParallelCoefficients_apply b v hlr hseg a ht) (hseg t ht)

/-- Radial parallel transport preserves the inner product on a segment containing the initial
point. -/
theorem inner_radialParallel (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l < r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (h0 : 0 ∈ Icc l r)
    (a a' : TangentSpace I p) {t : ℝ} (ht : t ∈ Icc l r) :
    ⟪b.normalFrameExpansion (U := U) (riemannianExp I M p (t • v))
        (radialParallelCoefficients (U := U) h b v hlr.le hseg t a),
      b.normalFrameExpansion (U := U) (riemannianExp I M p (t • v))
        (radialParallelCoefficients (U := U) h b v hlr.le hseg t a')⟫_ℝ = ⟪a, a'⟫_ℝ := by
  let γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  let P := fun (z : TangentSpace I p) s ↦ b.normalFrameExpansion (U := U) (γ s)
    (radialParallelCoefficients (U := U) h b v hlr.le hseg s z)
  have hγ (s : ℝ) (hs : s ∈ Icc l r) : MDiffAt γ s := by
    have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • v) := contDiff_id.smul contDiff_const
    exact ((contMDiffAt_riemannianExp (h.subset_expDomain (hseg s hs))).comp s
      hlin.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hcoord (z : TangentSpace I p) (s : ℝ) (hs : s ∈ Icc l r) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (P z) (γ s)) s :=
    h.differentiableAt_sectionCoord_normalFrameExpansion b v
      (h.hasDerivAt_radialParallelCoefficients_apply b v hlr.le hseg z hs).differentiableAt
      (hseg s hs)
  have hparallel (z : TangentSpace I p) (s : ℝ) (hs : s ∈ Icc l r) :
      alongCurve (leviCivitaConnection I M) γ (P z) s = 0 :=
    h.alongCurve_radialParallel_eq_zero b v hlr.le hseg z hs
  have hrestrict (z : TangentSpace I p) (s : ℝ) (hs : s ∈ Icc l r) :
      alongCurveWithin (leviCivitaConnection I M) γ (P z) (Icc l r) s = 0 := by
    rw [alongCurveWithin_eq_alongCurve _ γ (P z) (uniqueDiffOn_Icc hlr s hs)
      (hγ s hs) (hcoord z s hs), hparallel z s hs]
  have hconst : ⟪P a t, P a' t⟫_ℝ = ⟪P a 0, P a' 0⟫_ℝ :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      isPreconnected_Icc (fun s hs ↦ (hγ s hs).mdifferentiableWithinAt)
      (fun s hs ↦ (hcoord a s hs).differentiableWithinAt)
      (fun s hs ↦ (hcoord a' s hs).differentiableWithinAt) (hrestrict a) (hrestrict a') ht h0
  rw [hconst]
  dsimp only [P]
  rw [radialParallelCoefficients_zero, one_apply_eq_self, one_apply_eq_self]
  exact h.inner_normalFrameExpansion_pair b (mem_image_of_mem _ (hseg 0 h0)) a a'

/-- The transported vector has the prescribed initial value, with its canonical tangent-space
type. -/
@[simp]
theorem radialParallelLinearMap_apply_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (a : TangentSpace I p) :
    radialParallelLinearMap (U := U) h b v hlr hseg 0 a = a := by
  simp only [radialParallelLinearMap_apply, radialParallelCoefficients_zero, one_apply_eq_self]
  have hinit (q : M) (hq : q = p) : b.normalFrameExpansion (U := U) q a = a := by
    subst q
    exact h.normalFrameExpansion_self b a
  apply hinit
  rw [zero_smul, riemannianExp_zero]

/-- Radial parallel transport as a linear isometry equivalence of the tangent spaces. -/
def radialParallelIsometry (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l < r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (h0 : 0 ∈ Icc l r)
    {t : ℝ} (ht : t ∈ Icc l r) :
    TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I (riemannianExp I M p (t • v)) := by
  let P : TangentSpace I p →ₗᵢ[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    { toLinearMap := radialParallelLinearMap (U := U) h b v hlr.le hseg t
      norm_map' := fun a ↦ by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simpa only [radialParallelLinearMap_apply, real_inner_self_eq_norm_sq] using
          h.inner_radialParallel b v hlr hseg h0 a a ht }
  exact LinearIsometryEquiv.ofSurjective P
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P.toLinearMap)
      ((TauCeti.finrank_tangentSpace (I := I) p).trans
        (TauCeti.finrank_tangentSpace (I := I) (riemannianExp I M p (t • v))).symm)).mp P.injective)

/-- The isometry equivalence acts by the constructed parallel transport map. -/
theorem radialParallelIsometry_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l < r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U) (h0 : 0 ∈ Icc l r)
    {t : ℝ} (ht : t ∈ Icc l r) (a : TangentSpace I p) :
    h.radialParallelIsometry b v hlr hseg h0 ht a =
      radialParallelLinearMap (U := U) h b v hlr.le hseg t a := by rfl

/-- The reconstructed radial parallel field is smooth as a map into the tangent bundle. -/
theorem contMDiffAt_radialParallelLinearMap_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ t ∈ Icc l r, t • v ∈ U)
    (a : TangentSpace I p) {t : ℝ} (ht : t • v ∈ U) :
    ContMDiffAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun s : ℝ ↦ TotalSpace.mk' E (riemannianExp I M p (s • v))
        (h.radialParallelLinearMap b v hlr hseg s a)) t := by
  let γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • v) := contDiff_id.smul contDiff_const
  have hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t :=
    (contMDiffAt_riemannianExp (h.subset_expDomain ht)).comp t hlin.contMDiff.contMDiffAt
  have hq : γ t ∈ riemannianExp I M p '' U := mem_image_of_mem _ ht
  have hc (i : ι) : ContDiff ℝ ∞ (fun s : ℝ ↦
      ⟪b i, h.radialParallelCoefficients b v hlr hseg s a⟫_ℝ) :=
    contDiff_const.inner ℝ ((h.contDiff_radialParallelCoefficients b v hlr hseg).clm_apply
      contDiff_const)
  simp only [radialParallelLinearMap_apply, OrthonormalBasis.normalFrameExpansion_apply]
  apply ContMDiffAt.sum_sectionAlong Finset.univ _ hγ
  intro i _
  exact (hc i).contMDiff.contMDiffAt.smul_totalSpace
    (((h.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
      (h.isOpen_image.mem_nhds hq)).comp t hγ)

end IsNormalDomain
end TauCeti.Manifold
