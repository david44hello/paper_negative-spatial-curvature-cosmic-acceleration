/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Taken from https://github.com/google-deepmind/formal-papers at bad099820035, module PaperLib.Geometry.Riemannian.SpaceForm. Shortened: declarations that are not needed here are left out.
-- Changed: in the proof of `isNormalDomain_ball_rescale_const` the last equations are stated in the model space, so that the kernel needs little memory.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Scaling
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Bilinear
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.Cutoff
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ParametricFDeriv
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.SecondDerivative
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.TangentCone.Basic
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Gram.Pair
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Analysis.ODE.DysonSeries
public import CosmicBackreaction.External.TauCeti.Analysis.ODE.Gronwall.TwoSided
public import CosmicBackreaction.External.TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.PullbackGroupoid
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Distance
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.LieBracket
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.Order.Interval.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# Space Forms and Constant-Curvature Models

This module constructs concrete complete simply connected space-form models for every curvature sign
(`b = 0`, `b > 0`, `b < 0`) in every dimension `d + 1 ≥ 1`, proves constant-rescaling invariance of
geodesics and normal balls, establishes explicit normal-ball radii for each model, and provides
concrete nontrivial witnesses combining space forms with geodesic-sphere embeddings from
`PaperLib.Geometry.Riemannian.GeodesicSphere`.

## Main declarations
* `TauCeti.hasConstantSectionalCurvature_euclideanSpace`,
  `TauCeti.isNormalDomain_ball_unitSphere`,
  `TauCeti.sphereModelMetric`, `TauCeti.sphereModelMetric_def`,
  `TauCeti.hasConstantSectionalCurvature_sphereModel`, `TauCeti.isNormalDomain_ball_sphereModel`,
  `TauCeti.coe_riemannianExp_upperHalfSpace`, `TauCeti.isNormalDomain_univ_upperHalfSpace`,
  `TauCeti.isNormalDomain_ball_upperHalfSpace`, `TauCeti.hyperbolicModelMetric`,
  `TauCeti.hyperbolicModelMetric_def`, `TauCeti.hasConstantSectionalCurvature_hyperbolicModel`,
  `TauCeti.completeSpace_hyperbolicModel`, `TauCeti.isNormalDomain_ball_hyperbolicModel`,
  `TauCeti.exists_spaceForm_normalBall`:
  complete constant-curvature space-form models for all `b : ℝ` with explicit normal balls.
* `TauCeti.flatSphereCylinder_witness`, `TauCeti.sphericalGeodesicSphere_witness`:
  concrete `[Nontrivial]` witnesses in `ℝ^3 × ℝ^ℓ` and `S^3`.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology

namespace TauCeti

/-! ### 1. Constant-rescaling invariance of geodesics and normal balls -/

section ConstantRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Constant positive rescaling of a smooth metric preserves the Christoffel map of its
Levi-Civita connection. -/
private theorem christoffelMap_leviCivitaConnection_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  ext v u
  have hmd : MDiffAt (T% (fun y : M ↦ e.symm y v)) x := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact TangentBundle.mdifferentiableAt_trivializationAt_symm_apply x v
  have hlc := g.leviCivitaConnection_rescale_const_apply (by simp) hc hmd
  have h1 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact Manifold.covariantDerivative_symm_apply_symm b
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) hx v u
  have h2 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact Manifold.covariantDerivative_symm_apply_symm b
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) hx v u
  have heq : e.symm x
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := e.baseSet)) x v u) =
      e.symm x
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
            IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
          Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := e.baseSet)) x v u) := by
    rw [← h1, ← h2]
    exact DFunLike.congr_fun hlc (e.symm x u)
  have hlin := congrArg (e.continuousLinearMapAt ℝ x) heq
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hx, e.continuousLinearMapAt_apply_of_mem ℝ hx,
    e.apply_mk_symm hx, e.apply_mk_symm hx] at hlin
  exact hlin

/-- Constant positive rescaling preserves `expDomain` and `riemannianExp`. -/
private theorem exp_rescale_const [I.Boundaryless] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) :
    ((let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      Manifold.expDomain I M p) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.expDomain I M p)) ∧
    ((let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      Manifold.riemannianExp I M p) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.riemannianExp I M p)) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hgeo (γ : ℝ → M) (s : Set ℝ) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOn I γ s) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOn I γ s) := by
    by_cases hs : UniqueDiffOn ℝ s
    · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      have h1 :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.isGeodesicCurveOn_iff_chart (I := I) (M := M) (γ := γ) hs
      have h2 :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.isGeodesicCurveOn_iff_chart (I := I) (M := M) (γ := γ) hs
      rw [h1, h2]
      exact and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ by
        rw [christoffelMap_leviCivitaConnection_rescale_const g hc]
    · exact ⟨fun h ↦ absurd (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g'.toRiemannianMetric⟩; h.uniqueDiffOn) hs,
        fun h ↦ absurd (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; h.uniqueDiffOn) hs⟩
  have hfrom (γ : ℝ → M) (s : Set ℝ) (v : TangentSpace I p) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOnFrom I γ s p v) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOnFrom I γ s p v) :=
    ⟨fun h ↦
      have ⟨h1, h2, h3⟩ :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
        (⟨(hgeo γ s).1 h.isGeodesicCurveOn, h.zero_mem, h.initial_eq⟩ : _ ∧ _ ∧ _)
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟨h1, h2, h3⟩,
     fun h ↦
      have ⟨h1, h2, h3⟩ :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        (⟨(hgeo γ s).2 h.isGeodesicCurveOn, h.zero_mem, h.initial_eq⟩ : _ ∧ _ ∧ _)
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟨h1, h2, h3⟩⟩
  have hint (v : TangentSpace I p) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Manifold.geodesicInterval I M p v) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.geodesicInterval I M p v) := by
    ext t
    simp only [Manifold.mem_geodesicInterval_iff]
    exact exists_congr fun γ ↦ exists_congr fun a ↦ exists_congr fun b ↦
      and_congr_left fun _ ↦ hfrom γ (Ioo a b) v
  refine ⟨by ext v; simp only [Manifold.mem_expDomain_iff, hint], funext fun v ↦ ?_⟩
  by_cases hv : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      (1 : ℝ) ∈ Manifold.geodesicInterval I M p v)
  · obtain ⟨γ, a, b, hγ, h1⟩ := (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; (Manifold.mem_geodesicInterval_iff (I := I) (M := M)).1 hv)
    refine (?_ : _ = γ 1).trans (?_ : _ = γ 1).symm
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]
      exact ((hfrom γ (Ioo a b) v).2 hγ).eqOn_maximalGeodesic h1
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]; exact hγ.eqOn_maximalGeodesic h1
  · have hv' : ¬ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g'.toRiemannianMetric⟩; (1 : ℝ) ∈ Manifold.geodesicInterval I M p v) := fun h ↦
      hv (Eq.mp (congrArg (fun s : Set ℝ ↦ (1 : ℝ) ∈ s) (hint v)) h)
    refine (?_ : _ = p).trans (?_ : _ = p).symm
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]; exact Manifold.maximalGeodesic_eq_of_not_mem hv'
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]; exact Manifold.maximalGeodesic_eq_of_not_mem hv

/-- An injective differential of `riemannianExp` at an exponential-domain vector yields a local
diffeomorphism at that vector. Abstracting the manifold avoids unfolding concrete metric bundles. -/
private theorem isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
    [I.Boundaryless] [T2Space M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {p : M} {v : TangentSpace I p} (hv : v ∈ Manifold.expDomain I M p)
    (hinj : Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (Manifold.riemannianExp I M p) v := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let _ : FiniteDimensional ℝ (TangentSpace I (Manifold.riemannianExp I M p v)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let e := (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v).toLinearMap
    |>.linearEquivOfInjective hinj (by simp [TauCeti.finrank_tangentSpace])
  exact isLocalDiffeomorphAt_of_mfderiv_eq (Manifold.contMDiffOn_riemannianExp (I := I) p)
    (Manifold.isOpen_expDomain (I := I) p) hv BoundarylessManifold.isInteriorPoint (by simp)
    (e := e.toContinuousLinearEquiv) (by ext; simp [e])

/-- On any constant-curvature-`1` manifold, `riemannianExp` is a local diffeomorphism at every
exponential-domain vector of norm `< π`. -/
private theorem isLocalDiffeomorphAt_riemannianExp_of_const_curv_one
    [I.Boundaryless] [T2Space M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1)
    {p : M} {v : TangentSpace I p} (hv : v ∈ Manifold.expDomain I M p) (hvlt : ‖v‖ < Real.pi) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (Manifold.riemannianExp I M p) v := by
  refine isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv hv
    ((injective_iff_map_eq_zero _).2 fun w hw ↦ ?_)
  let w' : TangentSpace I p := w
  have hinner := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    (I := I) (M := M) (p := p) (v := v) (κ := 1) hv (fun t _ ↦ hK.hasSectionalCurvatureAt _) w' w'
  have hw' : mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w' = 0 := hw
  rw [hw', inner_zero_left] at hinner
  have hs_pos : 0 < curvatureSine (1 * ‖v‖ ^ 2) 1 := by
    rw [one_mul]
    refine curvatureSine_pos zero_lt_one fun hpos ↦ ?_
    rw [Real.sqrt_sq (norm_nonneg v)]
    exact (one_lt_div (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos)).2 hvlt
  set a : ℝ := ⟪(ℝ ∙ v).starProjection w', (ℝ ∙ v).starProjection w'⟫_ℝ
  set b : ℝ := ⟪w' - (ℝ ∙ v).starProjection w', w' - (ℝ ∙ v).starProjection w'⟫_ℝ
  have ha_nn : 0 ≤ a := real_inner_self_nonneg
  have hb_nn : 0 ≤ b := real_inner_self_nonneg
  have ha0 : a = 0 := by nlinarith [pow_pos hs_pos 2]
  have hb0 : b = 0 := by nlinarith [pow_pos hs_pos 2]
  exact (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 hb0)).trans
    ((inner_self_eq_zero (𝕜 := ℝ)).1 ha0)

/-- Transport `IsNormalDomain` across two equal `RiemannianMetric` structures on
`TangentSpace I`. -/
private theorem isNormalDomain_ball_of_riemannianBundle_eq
    (inst : RiemannianBundle (fun y : M ↦ TangentSpace I y))
    (instM : let _ := inst; IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : inst.g = g.toRiemannianMetric) {p : M} {r : ℝ}
    (hU : let _ := inst; let _ := instM; Manifold.IsNormalDomain I M p (Metric.ball 0 r)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Manifold.IsNormalDomain I M p (Metric.ball 0 r) := by
  obtain ⟨_⟩ := inst; subst hg; exact hU

/-- A normal ball of radius `r / √c` for `g` transfers to a normal ball of radius `r` for `c • g`.
-/
private theorem isNormalDomain_ball_rescale_const [I.Boundaryless] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c r : ℝ} (hc : 0 < c) (p : M)
    (hU : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      Manifold.IsNormalDomain I M p (Metric.ball 0 (r / Real.sqrt c))) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
    Manifold.IsNormalDomain I M p (Metric.ball 0 r) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  obtain ⟨hdom_eq, hexp_eq⟩ := exp_rescale_const g hc p
  have hball_eq :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Metric.ball (0 : TangentSpace I p) r) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Metric.ball (0 : TangentSpace I p) (r / Real.sqrt c)) := by
    ext v
    have h1 : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        ‖v‖) = Real.sqrt (g'.inner p v v) :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      norm_eq_sqrt_real_inner v
    have h2 : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        ‖v‖) = Real.sqrt (g.inner p v v) :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      norm_eq_sqrt_real_inner v
    have hmem1 : (v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g'.toRiemannianMetric⟩; Metric.ball (0 : TangentSpace I p) r)) ↔
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
          ‖v‖) < r :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      mem_ball_zero_iff
    have hmem2 : (v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; Metric.ball (0 : TangentSpace I p) (r / Real.sqrt c))) ↔
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          ‖v‖) < r / Real.sqrt c :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      mem_ball_zero_iff
    rw [hmem1, hmem2, h1, h2, ContMDiffRiemannianMetric.rescale_inner, Real.sqrt_mul hc.le,
      lt_div_iff₀' (Real.sqrt_pos.mpr hc)]
  have hsub : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Metric.ball (0 : TangentSpace I p) r) ⊆
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Manifold.expDomain I M p) := by
    rw [hball_eq, hdom_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; hU.subset_expDomain
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  refine ⟨Metric.isOpen_ball,
    by rw [hball_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g.toRiemannianMetric⟩; hU.zero_mem,
    by rw [hball_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g.toRiemannianMetric⟩; hU.starConvex,
    hsub,
    by rw [hball_eq, hexp_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g.toRiemannianMetric⟩; hU.injOn,
    fun ⟨v, hv⟩ ↦ ?_⟩
  have hv' : v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      Metric.ball (0 : TangentSpace I p) (r / Real.sqrt c)) := by rwa [← hball_eq]
  have hdomv : v ∈ Manifold.expDomain I M p := hsub hv
  have hdomv' : v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; Manifold.expDomain I M p) := by rwa [← hdom_eq]
  refine isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv hdomv fun w₁ w₂ hEq ↦ ?_
  have hinj_g : Injective (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩;
      mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v) :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    hU.injective_mfderiv_riemannianExp hv'
  -- The equations below are stated in the model space `E`, not in the tangent spaces at the values of the
  -- two exponential maps. Otherwise the kernel compares these two values by unfolding the geodesic flow.
  have hderiv_eq (w : TangentSpace I p) :
      @Eq E (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w)
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w) := by
    have h1 := Manifold.curveVelocity_riemannianExp_add_smul (I := I) (M := M) (p := p)
      (v := v) (w := w) (u := 0) (by simpa only [zero_smul, add_zero] using hdomv)
    rw [zero_smul, add_zero] at h1
    have h1' : @Eq E (Manifold.curveVelocity I
          (fun s : ℝ ↦ Manifold.riemannianExp I M p (v + s • w)) 0)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w) := h1
    have h2' : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        @Eq E (Manifold.curveVelocity I (fun s : ℝ ↦ Manifold.riemannianExp I M p (v + s • w)) 0)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w)) := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      have h := Manifold.curveVelocity_riemannianExp_add_smul (I := I) (M := M) (p := p)
        (v := v) (w := w) (u := 0) (by simpa only [zero_smul, add_zero] using hdomv')
      rw [zero_smul, add_zero] at h
      exact h
    have hcurve : (fun s : ℝ ↦ Manifold.riemannianExp I M p (v + s • w)) =
        (fun s : ℝ ↦ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; Manifold.riemannianExp I M p (v + s • w))) :=
      funext fun s ↦ congrFun hexp_eq (v + s • w)
    exact h1'.symm.trans
      ((congrArg (β := E) (fun γ : ℝ → M ↦ Manifold.curveVelocity I γ 0) hcurve).trans h2')
  have hEq' : @Eq E (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w₁)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w₂) := hEq
  exact hinj_g (((hderiv_eq w₁).symm.trans hEq').trans (hderiv_eq w₂))

end ConstantRescaling

/-! ### 2. Concrete complete space-form models (`b = 0`, `b > 0`, `b < 0`) -/

section SphericalModel

/-- On the unit round sphere `S^n` of an `(n + 1)`-dimensional inner product space, every tangent
ball `Metric.ball 0 r` with `0 < r ≤ π` is a normal domain at every base point `p`. -/
theorem isNormalDomain_ball_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1)
    {r : ℝ} (hr : 0 < r) (hrpi : r ≤ Real.pi) :
    Manifold.IsNormalDomain (𝓡 n) (Metric.sphere (0 : E) 1) p (Metric.ball 0 r) := by
  have hdim : Module.finrank ℝ E = n + 1 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hexp_univ : Manifold.expDomain (𝓡 n) (Metric.sphere (0 : E) 1) p = Set.univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; exact Manifold.zero_mem_expDomain (I := 𝓡 n) (M := Metric.sphere (0 : E) 1) p
    have ha : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : TangentSpace (𝓡 n) p := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ha]
    let q : Metric.sphere (0 : E) 1 :=
      ⟨mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p u,
        mem_sphere_zero_iff_norm.mpr (by rw [← norm_tangentSpace_sphere, hu])⟩
    have hgeo := (isGeodesicCurveOnFrom_sphereGreatCircle p q
      (inner_coe_mvfderiv_subtypeVal_sphere p u) u rfl).comp_mul_left ‖v‖
      uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ _)
    rw [show ‖v‖ • u = v from smul_inv_smul₀ ha v] at hgeo
    rw [Manifold.mem_expDomain_iff, Manifold.mem_geodesicInterval_iff]
    exact ⟨_, -1, 2, hgeo.mono (uniqueDiffOn_Ioo _ _) (subset_univ _) (by norm_num), by norm_num⟩
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace (𝓡 n) p) r).starConvex (Metric.mem_ball_self hr),
    hexp_univ.symm ▸ subset_univ _, fun v hv w hw hvw ↦ ?_, fun ⟨v, hv⟩ ↦
      isLocalDiffeomorphAt_riemannianExp_of_const_curv_one hasConstantSectionalCurvature_sphere
        (hexp_univ.symm ▸ mem_univ v) ((mem_ball_zero_iff.1 hv).trans_le hrpi)⟩
  have hvlt : ‖v‖ < Real.pi := (mem_ball_zero_iff.1 hv).trans_le hrpi
  have hwlt : ‖w‖ < Real.pi := (mem_ball_zero_iff.1 hw).trans_le hrpi
  have hcoe := congrArg (Subtype.val : Metric.sphere (0 : E) 1 → E) hvw
  rw [coe_riemannianExp_sphere, coe_riemannianExp_sphere] at hcoe
  have hcos : Real.cos ‖v‖ = Real.cos ‖w‖ := by
    have hp1 : inner ℝ (p : E) (p : E) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.property, one_pow]
    simpa only [inner_add_right, real_inner_smul_right, hp1, mul_one,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero] using
      congrArg (inner ℝ (p : E)) hcoe
  have hnorm_eq : ‖v‖ = ‖w‖ :=
    Real.strictAntiOn_cos.injOn ⟨norm_nonneg v, hvlt.le⟩ ⟨norm_nonneg w, hwlt.le⟩ hcos
  by_cases hv0 : ‖v‖ = 0
  · rw [norm_eq_zero.1 hv0, norm_eq_zero.1 (hnorm_eq.symm.trans hv0)]
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hsin_pos : 0 < Real.sin ‖v‖ / ‖v‖ :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi hvpos hvlt) hvpos
    rw [← hnorm_eq] at hcoe
    exact injective_mvfderiv_subtypeVal_sphere p
      (smul_right_injective E hsin_pos.ne' (add_left_cancel hcoe))

/-- The round metric of constant sectional curvature `b > 0` on `S^(d + 1)`, namely
`sphereRoundMetricOfRadius (1 / Real.sqrt b) _`. -/
@[expose] def sphereModelMetric (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  sphereRoundMetricOfRadius (1 / Real.sqrt b) (div_pos one_pos (Real.sqrt_pos.mpr hb))

/-- Definitional formula for `sphereModelMetric`. -/
theorem sphereModelMetric_def (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    sphereModelMetric d hb =
      sphereRoundMetricOfRadius (1 / Real.sqrt b) (div_pos one_pos (Real.sqrt_pos.mpr hb)) := by
  rfl

/-- The spherical model `S^(d + 1)(1 / √b)` (`b > 0`) has constant sectional curvature `b`. -/
theorem hasConstantSectionalCurvature_sphereModel (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := ⟨(sphereModelMetric d hb).toRiemannianMetric⟩
    (leviCivitaConnection (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 (d + 1))) b := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := hasConstantSectionalCurvature_sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    (r := 1 / Real.sqrt b) (div_pos one_pos (Real.sqrt_pos.mpr hb))
  have hcurv : ((1 / Real.sqrt b) ^ 2)⁻¹ = b := by
    rw [one_div, inv_pow, inv_inv, Real.sq_sqrt hb.le]
  rwa [hcurv] at h

/-- On the spherical model `S^(d + 1)(1 / √b)` (`b > 0`), every tangent ball `Metric.ball 0 r`
with `0 < r ≤ π / √b` is a normal domain at every base point `p`. -/
theorem isNormalDomain_ball_sphereModel (d : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hrpi : r ≤ Real.pi / Real.sqrt b)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := ⟨(sphereModelMetric d hb).toRiemannianMetric⟩
    Manifold.IsNormalDomain (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) p (Metric.ball 0 r) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g0 : ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
    (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)).ofLE le_top
  have hc : 0 < (1 / Real.sqrt b) ^ 2 := pow_pos (div_pos one_pos (Real.sqrt_pos.mpr hb)) 2
  have hrad : r / Real.sqrt ((1 / Real.sqrt b) ^ 2) = r * Real.sqrt b := by
    rw [Real.sqrt_sq (div_nonneg zero_le_one (Real.sqrt_nonneg b)), one_div, div_inv_eq_mul]
  have hU0 :=
    isNormalDomain_ball_unitSphere (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) p
      (mul_pos hr (Real.sqrt_pos.mpr hb)) ((le_div_iff₀ (Real.sqrt_pos.mpr hb)).1 hrpi)
  rw [← hrad] at hU0
  have hU1 := isNormalDomain_ball_rescale_const g0 hc p
    (isNormalDomain_ball_of_riemannianBundle_eq inferInstance inferInstance g0
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm hU0)
  let g1 := g0.rescale (fun _ ↦ (1 / Real.sqrt b) ^ 2) contMDiff_const fun _ ↦ hc
  have hmeq : g1.toRiemannianMetric = (sphereModelMetric d hb).toRiemannianMetric := by
    have hinner :
        g1.toRiemannianMetric.inner = (sphereModelMetric d hb).toRiemannianMetric.inner := by
      ext x v w
      change g1.inner x v w = (sphereModelMetric d hb).inner x v w
      rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner,
        sphereRoundMetric_inner, sphereModelMetric_def, sphereRoundMetricOfRadius_inner,
        inner_tangentSpace_sphere]
    cases h1 : g1.toRiemannianMetric
    cases h2 : (sphereModelMetric d hb).toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  exact isNormalDomain_ball_of_riemannianBundle_eq ⟨g1.toRiemannianMetric⟩
    (Bundle.instIsContMDiffRiemannianBundle g1) (sphereModelMetric d hb) hmeq hU1

end SphericalModel

/-! ### 3. Concrete nontrivial witnesses -/

end TauCeti
