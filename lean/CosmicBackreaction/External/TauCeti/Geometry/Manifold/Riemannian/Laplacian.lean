/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Giada Franz, Otis Chodosh
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Laplacian. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Constant
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Gradient
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.LieBracket
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Bilinear
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.Cutoff
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.SecondDerivative
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Sphere.LinearIsometry
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.Order.Interval.Basic

/-!
# Divergence, Hessian, and Laplace–Beltrami operators

This file introduces the pointwise Riemannian divergence as the trace of the Levi–Civita
covariant derivative, the scalar Hessian obtained by pairing that derivative of the gradient,
and the Laplace–Beltrami operator with the convention `Δ = div ∘ grad`.  The orthonormal-basis
trace formula makes the relationship between the Laplacian and the Hessian explicit, and
`ModelWithCorners.laplaceBeltrami_eq_metricTrace_hessianForm` identifies the Laplacian with the
metric trace of the Hessian as a continuous bilinear form `ModelWithCorners.hessianForm`, which is
symmetric at points of `C²` regularity, homogeneous where the gradient is differentiable at the
point, and additive when in addition both functions are differentiable near the point. The
linearity laws of the Laplacian are the metric traces of those of the Hessian form, under the same
hypotheses. The operator laws include the Leibniz rule and the chain rule
`Δ (h ∘ f) = h'(f) Δ f + h''(f) |grad f|²` for a real function `h`, with its special case
`Δ (log f) = Δ f / f - |grad f|² / f²`. On a finite-dimensional normed space whose metric is a
field of bilinear forms `g`, the Hessian in linear coordinates is `D²f(u, v) - Df(Γ(u, v))` with
`Γ` the Christoffel symbols of `g`. On a finite-dimensional inner-product space, the operator
agrees with Mathlib's flat Laplacian, constant vector fields have divergence `0`, the Hessian of
the squared norm is twice the inner product, that of the quadratic form `x ↦ ⟪A x, x⟫` of a
symmetric `A` is `2 ⟪A v, w⟫`, and the Hessian of a linear functional vanishes. The Hessian
conventions follow Lee, *Introduction to Riemannian Manifolds*, Chapter 3.

The Laplace–Beltrami locality lemmas are adapted from Giada Franz's locality helper.
The operator depends only on the germ of the function: locally equal functions have equal
Hessian forms (`ModelWithCorners.hessianForm_congr_of_eventuallyEq`), hence equal Laplacians,
when the gradient is differentiable at the point, and the Laplacian vanishes off the function's
topological support without any regularity assumption.

The pointwise Hessian linearity lemmas are adapted from Otis Chodosh's formalization in
`riccardobrasca/ColdingMinicozziTheory`,
`ForTauCeti/Geometry/Manifold/Riemannian/Hessian/Contact.lean`,
revision `d540eafdb38a37ee49e7298d601131ceaa207ced`.
-/

noncomputable section
public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The scalar Hessian of `f` at `x` as a continuous bilinear form on the tangent space,
`(v, w) ↦ ⟪∇_v grad f, w⟫`: the metric lowering of the Levi–Civita covariant derivative of the
gradient. Its values are `TauCeti.Manifold.hessian` (`ModelWithCorners.hessianForm_apply`). -/
noncomputable def _root_.ModelWithCorners.hessianForm (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ).comp (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x)

/-- The Hessian form is the metric lowering `innerSL ℝ ∘L ∇ grad f` of the Levi–Civita covariant
derivative of the gradient. -/
theorem _root_.ModelWithCorners.hessianForm_def (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) :
    I.hessianForm f x =
      (innerSL ℝ).comp (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x) := by
  rw [ModelWithCorners.hessianForm]

/-- The scalar Hessian of `f`, pairing the covariant derivative of its gradient with a second
tangent vector: the values of `ModelWithCorners.hessianForm`. -/
noncomputable def hessian (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  I.hessianForm f x v w

/-- The scalar Hessian of `f` is `⟪∇_v grad f, w⟫` for the Levi–Civita connection. -/
theorem _root_.ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    hessian I f x v w =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x v) w := by
  rw [hessian, I.hessianForm_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Evaluating the Hessian form at two tangent vectors gives `TauCeti.Manifold.hessian`. -/
@[simp]
theorem _root_.ModelWithCorners.hessianForm_apply (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    I.hessianForm f x v w = hessian I f x v w := by
  rw [hessian]

section HessianSymmetry

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A pure-trace Hessian identifies the covariant derivative of the gradient pointwise. -/
theorem leviCivitaConnection_mgradient_of_hessian_eq_mul_inner [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} {a : ℝ}
    (h : ∀ u v : TangentSpace I x, hessian I f x u v = a * inner ℝ u v)
    (u : TangentSpace I x) :
    CovariantDerivative.leviCivitaConnection I M (mgradient I f) x u = a • u := by
  apply ext_inner_right ℝ
  intro v
  rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient, h, real_inner_smul_left]

end HessianSymmetry

section OperatorLaws

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Hessian form commutes with constant scalar multiplication at a point where the gradient
is differentiable. -/
theorem _root_.ModelWithCorners.hessianForm_smul_of_mdifferentiableAt_mgradient (c : ℝ)
    {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x) :
    I.hessianForm (c • f) x = c • I.hessianForm f x := by
  rw [I.hessianForm_def, I.hessianForm_def, mgradient_smul,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hf,
    ContinuousLinearMap.comp_smul]

/-- The Hessian commutes with constant scalar multiplication at a point where the gradient is
differentiable. -/
theorem _root_.ModelWithCorners.hessian_smul_of_mdifferentiableAt_mgradient (c : ℝ) {f : M → ℝ}
    {x : M}
    (hf : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x)
    (v w : TangentSpace I x) :
    hessian I (c • f) x v w = c * hessian I f x v w := by
  rw [← I.hessianForm_apply, I.hessianForm_smul_of_mdifferentiableAt_mgradient c hf, smul_apply,
    smul_apply, I.hessianForm_apply, smul_eq_mul]

/-- The Hessian commutes with multiplication of a `C²` function by a real constant. -/
theorem hessian_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (x : M) (v w : TangentSpace I x) :
    hessian I (c • f) x v w = c * hessian I f x v w :=
  I.hessian_smul_of_mdifferentiableAt_mgradient c (mdifferentiableAt_mgradient (hf x)) v w

end OperatorLaws

/-! ### Linear coordinates -/

/-! ### The flat model -/

open scoped Gradient Laplacian

end TauCeti.Manifold
