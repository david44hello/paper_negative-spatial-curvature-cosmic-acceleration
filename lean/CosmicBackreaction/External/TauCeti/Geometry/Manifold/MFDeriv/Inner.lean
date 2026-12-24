/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.Inner. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.Cutoff
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Gradient
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.SecondDerivative
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The derivative of an inner product of vector-valued functions on a manifold

For two functions `g, g' : M → F` from a real manifold to an `RCLike` inner product space, both
differentiable at `x`, the derivative of `y ↦ ⟪g y, g' y⟫` obeys the product rule
`d⟪g, g'⟫ = ⟪dg, g'⟫ + ⟪g, dg'⟫`. This is the manifold counterpart of Mathlib's
`fderiv_inner_apply`, stated for `mvfderiv`.

On an open subset of a real inner product space, the derivative of the squared distance
`y ↦ ‖y - a‖ ^ 2` vanishes exactly at the centre `a`.
The squared-norm chain rule gives the differential for any differentiable vector-valued map;
at a zero of the map, this differential vanishes.

On a real inner product space itself, the distance `‖· - c‖` to a point is smooth away from `c`,
with differential `⟪y - c, ·⟫ / ‖y - c‖`; it and the squared distance have vanishing differential
exactly at `c`.

## Main results

* `TauCeti.mvfderiv_inner_apply`: the product rule for the inner product.
* `TauCeti.mvfderiv_inner_const_apply`: the derivative of `⟪g, e⟫` for a constant vector `e`.
* `TauCeti.mvfderiv_norm_sq_comp`: the chain rule for the squared norm.
* `TauCeti.mvfderiv_norm_sq_comp_eq_zero_of_eq_zero`: the squared norm of a differentiable
  vector-valued map has vanishing differential at a zero.
* `TauCeti.mvfderiv_norm_sq_sub_subtypeVal_eq_zero_iff`: along the inclusion of an open subset,
  the only critical point of squared distance is the centre.
* `TauCeti.mvfderiv_norm_sub_sq_model_space_apply`, `TauCeti.mvfderiv_norm_sub_model_space_apply`:
  the differentials of the squared distance and of the distance to a point.
* `TauCeti.contMDiffAt_norm_sub_model_space`: the distance to a point is smooth away from it.
-/

public section

open ContinuousLinearMap Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]

namespace TauCeti

/-- The **product rule** for the inner product of two vector-valued functions on a manifold. -/
theorem mvfderiv_inner_apply {g g' : M → F} {x : M} (hg : MDiffAt g x) (hg' : MDiffAt g' x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner 𝕜 (g y) (g' y)) x v =
      inner 𝕜 (mvfderiv I g x v) (g' x) + inner 𝕜 (g x) (mvfderiv I g' x v) := by
  have hpair : HasMFDerivAt I 𝓘(ℝ, F × F) (fun y ↦ (g y, g' y)) x
      ((mvfderiv I g x).prod (mvfderiv I g' x)) :=
    hg.hasMFDerivAt.prodMk hg'.hasMFDerivAt
  have hinner : HasFDerivAt (fun p : F × F ↦ inner 𝕜 p.1 p.2)
      (fderivInnerCLM 𝕜 (g x, g' x)) (g x, g' x) :=
    isBoundedBilinearMap_inner.hasFDerivAt (g x, g' x)
  have hpair' : mvfderiv I (fun y ↦ (g y, g' y)) x =
      (mvfderiv I g x).prod (mvfderiv I g' x) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (fun y ↦ (g y, g' y)) x w,
      NormedSpace.fromTangentSpace_apply, hpair.mfderiv]
    exact ContinuousLinearMap.prod_apply _ _ _
  rw [← Function.comp_def (fun p : F × F ↦ inner 𝕜 p.1 p.2) fun y ↦ (g y, g' y),
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun y ↦ (g y, g' y)) (φ := fun p : F × F ↦ inner 𝕜 p.1 p.2)
    hinner.differentiableAt hpair.mdifferentiableAt, hinner.fderiv,
    hpair']
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, add_comm]

end TauCeti
