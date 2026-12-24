/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Gradient
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Gradients of restricted ambient functions and height functions on the round sphere

For a real-valued function `F : E → ℝ` differentiable at `p ∈ Sⁿ`, its restriction `F ∘ (↑)` to the
unit sphere differentiates along a tangent vector `v` as `⟪∇ F p, v⟫`, with `v` read in `E` through
the differential of the inclusion. Consequently, its round gradient read in `E` is the tangential
projection `∇ F p - ⟪∇ F p, p⟫ p` of the Euclidean gradient `∇ F p`, with squared norm
`‖∇ F p‖² - ⟪∇ F p, p⟫²`.

Specialising to the linear height function `p ↦ ⟪a, p⟫` (`a ∈ E`) recovers the formulas without
completeness hypotheses on `E`: its round gradient read in `E` is `a - ⟪a, p⟫ p`, of squared length
`‖a‖² - ⟪a, p⟫²`.

These height gradients span every tangent space of the sphere; they are the vector fields from which
the curvature of the round sphere is computed, and the negative gradient flow of a height function
moves points along the meridians towards the south pole. Expanding in any finite orthonormal basis
of `E` expresses `(sphereTangentEquiv x).symm` as a linear combination of height gradients, giving
`C^m` regularity (for every `m : ℕ∞ω`, including `m = ω`) of orthogonal ambient lifts into the
tangent bundle.

## Main results

* `TauCeti.mvfderiv_comp_coe_sphere`: the differential of `F ∘ (↑)` on `Sⁿ` pairs `∇ F p` with the
  pushforward tangent vector.
* `TauCeti.mvfderiv_coe_mgradient_comp_coe_sphere`: the round gradient of `F ∘ (↑)`, read in `E`,
  is `∇ F p - ⟪∇ F p, p⟫ p`.
* `TauCeti.norm_mgradient_comp_coe_sphere_sq`: its squared round norm is
  `‖∇ F p‖² - ⟪∇ F p, p⟫²`.
* `TauCeti.contMDiff_inner_coe_sphere`: the height function `p ↦ ⟪a, p⟫` is smooth on `Sⁿ`.
* `TauCeti.mvfderiv_inner_coe_sphere`, `TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere`,
  `TauCeti.norm_mgradient_inner_coe_sphere_sq`: the height-function specialisations `p ↦ ⟪a, p⟫`.
* `TauCeti.forall_mvfderiv_inner_coe_sphere_eq_zero_iff`: in positive dimension, the differential
  of the height function `p ↦ ⟪a, p⟫` vanishes identically only for `a = 0`.
* `TauCeti.sphereTangentEquiv_symm_eq_sum_mgradient`: `(sphereTangentEquiv x).symm w` expanded as a
  linear combination of round height gradients along any finite orthonormal basis of `E`.
* `TauCeti.contMDiff_sphereTangentEquiv_symm` and
  `TauCeti.contMDiff_section_sphereTangentEquiv_symm`: `C^m` regularity of lifting orthogonal
  ambient maps into `TangentBundle (𝓡 n) (sphere (0 : E) 1)`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (gradients for an induced metric).
-/

public section

open Bundle InnerProductSpace Metric Module
open scoped ContDiff Gradient InnerProductSpace Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The differential of the restriction `F ∘ (↑)` of a differentiable ambient function `F : E → ℝ`
to the unit sphere sends a tangent vector `v` at `p` to `⟪∇ F p, v⟫`, with `v` read in `E`. -/
theorem mvfderiv_comp_coe_sphere [CompleteSpace E] {F : E → ℝ} {p : sphere (0 : E) 1}
    (hF : DifferentiableAt ℝ F p) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (F ∘ ((↑) : sphere (0 : E) 1 → E)) p v =
      inner ℝ (∇ F p) (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v) := by
  rw [mvfderiv_comp_apply_of_differentiableAt hF
    ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero), inner_gradient_left]

/-- **The round gradient of a restricted ambient function.** Read in `E`, the round gradient at `p`
of `F ∘ (↑)` is the orthogonal projection `∇ F p - ⟪∇ F p, p⟫ p` of the Euclidean gradient onto the
tangent hyperplane `(ℝ ∙ p)ᗮ`. -/
theorem mvfderiv_coe_mgradient_comp_coe_sphere [CompleteSpace E] {F : E → ℝ}
    {p : sphere (0 : E) 1} (hF : DifferentiableAt ℝ F p) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p
        (Manifold.mgradient (𝓡 n) (F ∘ ((↑) : sphere (0 : E) 1 → E)) p) =
      ∇ F p - inner ℝ (∇ F p) (p : E) • (p : E) := by
  have hp : inner ℝ (p : E) (p : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  have ht : ∇ F p - inner ℝ (∇ F p) (p : E) • (p : E) ∈ (ℝ ∙ (p : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, hp, real_inner_comm]
    ring
  let u : TangentSpace (𝓡 n) p := (sphereTangentEquiv p).symm ⟨_, ht⟩
  have hu : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p u =
      ∇ F p - inner ℝ (∇ F p) (p : E) • (p : E) := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact NormedSpace.fromTangentSpace_apply _ _
  have hgrad : Manifold.mgradient (𝓡 n) (F ∘ ((↑) : sphere (0 : E) 1 → E)) p = u := by
    refine (Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [inner_tangentSpace_sphere, hu, mvfderiv_comp_coe_sphere hF, inner_sub_left,
      real_inner_smul_left, inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
  rw [hgrad, hu]

/-- The height function `p ↦ ⟪a, p⟫` on the unit sphere is analytic, hence smooth. -/
theorem contMDiff_inner_coe_sphere (a : E) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ω fun p : sphere (0 : E) 1 ↦ inner ℝ a (p : E) :=
  (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The differential of the height function `p ↦ ⟪a, p⟫` on the unit sphere sends a tangent vector
`v` to `⟪a, v⟫`, with `v` read in `E` through the differential of the inclusion. -/
theorem mvfderiv_inner_coe_sphere (a : E) (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p v =
      inner ℝ a (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v) := by
  have h : (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) =
      innerSL ℝ a ∘ ((↑) : sphere (0 : E) 1 → E) :=
    funext fun q ↦ (innerSL_apply_apply ℝ a (q : E)).symm
  rw [h, (innerSL ℝ a).mvfderiv_comp_apply
    ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero), innerSL_apply_apply]

/-- **The round gradient of a height function.** Read in `E`, the gradient at `p` of the height
function `q ↦ ⟪a, q⟫` for the round metric is the tangential part `a - ⟪a, p⟫ p` of `a`. -/
theorem mvfderiv_coe_mgradient_inner_coe_sphere (a : E) (p : sphere (0 : E) 1) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p
        (Manifold.mgradient (𝓡 n) (fun q : sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p) =
      a - inner ℝ a (p : E) • (p : E) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  simpa only [Function.comp_def, coe_innerSL_apply, gradient_inner_const_left] using
    mvfderiv_coe_mgradient_comp_coe_sphere (n := n) (p := p) (innerSL ℝ a).differentiableAt

end TauCeti
