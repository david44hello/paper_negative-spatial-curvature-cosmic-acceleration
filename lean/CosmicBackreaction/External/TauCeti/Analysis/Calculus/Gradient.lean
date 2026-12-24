/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.Gradient. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
-- Private: the derivative sum and scalar rules, the symmetry of second derivatives and the local
-- Lipschitz property of `C¹` maps are used only inside the proofs below.

/-!
# The gradient is an isometric conjugate-linear image of the Fréchet derivative

Mathlib defines `gradient f x`, written `∇ f x`, as the Riesz representative
`(InnerProductSpace.toDual 𝕜 F).symm (fderiv 𝕜 f x)` of the Fréchet derivative of a scalar
function on an inner product space, and develops its differential calculus. This file records the
three consequences of the defining formula that come from `toDual` being a *conjugate-linear
isometric equivalence*: the gradient has the same norm as the derivative, it is additive, and it
is conjugate-homogeneous. Since `toDual` is moreover continuous, the gradient of an arbitrary
function is Borel measurable, as the Fréchet derivative is.

These are exactly what is needed to see a family of gradients as a conjugate-linear,
norm-preserving image of the corresponding family of derivatives. Over `ℝ` it is linear; for
instance, `φ ↦ ∇ φ` is linear on real-valued test functions, and `‖∇ φ‖` may be estimated by any
theorem about `‖Dφ‖`.

The file also computes the gradient of the squared distance `y ↦ ‖y - x₀‖ ^ 2` and records the
chain rule for the gradient of a real profile composed with a real function.

## Main declarations

* `TauCeti.norm_gradient_eq_norm_fderiv`: `‖∇ f x‖ = ‖fderiv 𝕜 f x‖`.
* `TauCeti.gradient_eq_of_iteratedFDeriv_one`: equal first iterated derivatives give equal
  gradients, including at different points.
* `TauCeti.gradient_add`: additivity of the gradient at a point of differentiability.
* `TauCeti.gradient_add_const` and `TauCeti.gradient_const_add`: adding a constant does not change
  the gradient.
* `TauCeti.hasGradientAt_inner_const_left` and `TauCeti.gradient_inner_const_left`: the functional
  `y ↦ ⟪v, y⟫_𝕜` has gradient `v`.
* `TauCeti.eq_smul_of_hasGradientAt_of_lt_norm`: over `ℝ`, a function equal to `v ↦ t ⟪a, v⟫_ℝ`
  wherever `‖v‖ ≥ C` has gradient `t a` at every `w` with `‖w‖ > C`.
* `TauCeti.hasGradientAt_euclideanSpace_apply` and `TauCeti.gradient_euclideanSpace_apply`: on
  `EuclideanSpace 𝕜 ι`, the coordinate `y ↦ y i` has gradient `eᵢ`.
* `TauCeti.gradient_const_smul`: `∇ (c • f) x = conj c • ∇ f x`.
* `TauCeti.gradient_neg` and `TauCeti.gradient_sub`: the gradient of a negative and of a
  difference.
* `TauCeti.gradient_fun_mul`: the Leibniz rule `∇ (f g) = conj f ∇ g + conj g ∇ f`.
* `TauCeti.gradient_comp_linearIsometryEquiv_right`: `∇ (f ∘ l) x = l⁻¹ (∇ f (l x))` for a
  linear isometry equivalence `l`.
* `TauCeti.gradient_comp_neg`: `∇ (fun y ↦ f (-y)) x = -∇ f (-x)`, and
  `TauCeti.gradient_neg_of_even`: the gradient of an even function is odd.
* `TauCeti.gradient_of_notMem_tsupport`: the gradient vanishes off the topological support.
* `TauCeti.gradient_eq_zero_iff`: `∇ f x = 0 ↔ fderiv 𝕜 f x = 0`.
* `OrthonormalBasis.sum_fderiv_mul_inner`: the expansion
  `∑ i, fderiv 𝕜 f x (b i) * ⟪b i, v⟫_𝕜 = ⟪∇ f x, v⟫_𝕜` in an orthonormal basis `b`.
* `HasCompactSupport.gradient`: the gradient of a compactly supported function is compactly
  supported; `HasCompactSupport.mono_of_forall_gradient`: so is any function vanishing where both
  the function and its gradient vanish.
* `TauCeti.measurable_gradient`: the gradient of any function is measurable.
* `TauCeti.gradient_apply_eq_fderiv_apply_single`: on `EuclideanSpace ℝ ι`, the `i`-th coordinate
  of the gradient `∇ f` is the partial derivative `∂ᵢ f`.
* `TauCeti.gradient_comp_ofLp_apply`: for a function `f` on the sup-normed `ι → ℝ` read on
  `EuclideanSpace ℝ ι` through `WithLp.ofLp`, the `i`-th coordinate of the gradient is `∂ᵢ f`.
* `ContDiff.gradient_right`: over `ℝ`, where `toDual` is linear, the gradient of a `C^{m+1}`
  function is `Cᵐ`, and `ContDiff.continuous_gradient`: that of a `Cⁿ` function with `n ≠ 0` is
  continuous; `ContDiff.locallyLipschitz_neg_gradient`: the negative gradient field of a `C²`
  function is locally Lipschitz; `HasCompactSupport.memLp_gradient`: the gradient of a compactly
  supported `C¹` function is in `Lᵖ(μ)` for every measure `μ` finite on compact sets;
  `ContDiffAt.continuousAt_fderiv_gradient` and
  `ContDiffAt.eventually_differentiableAt_gradient`: the Hessian of a function `C²` at `x` is
  continuous at `x`, and its gradient is differentiable near `x`.
* `TauCeti.hasGradientAt_mul_norm_sq_add` and `TauCeti.gradient_mul_norm_sq_add`: over `ℝ`, the
  quadratic `y ↦ (a / 2) ‖y‖² + c` has gradient `a • y` at `y`.
* `TauCeti.hasGradientAt_norm_sq_sub` and `TauCeti.gradient_norm_sq_sub`: over `ℝ`, the function
  `y ↦ ‖y - x₀‖ ^ 2` has gradient `2 • (x - x₀)` at `x`.
* `HasDerivAt.comp_hasGradientAt`: over `ℝ`, the chain rule for the gradient of `f ∘ g`, namely
  `f' • g'` when `f` has derivative `f'` at `g x` and `g` has gradient `g'` at `x`.
* `TauCeti.inner_fderiv_gradient`: over `ℝ`,
  `⟪fderiv ℝ (∇ f) x v, w⟫ = iteratedFDeriv ℝ 2 f x ![v, w]`.
* `HasDerivAt.hasGradientAt_comp_apply`: on `EuclideanSpace ℝ ι`, if `f` has derivative `f'` at
  `x i`, then `y ↦ f (y i)` has gradient `f' • eᵢ` at `x`.
* `TauCeti.norm_smul_gradient_add_smul_gradient_le`: over `ℝ`, the product-rule gradient
  `ζ ∇φ + φ ∇ζ` is bounded by `2 N P` when `ζ`, `∇ζ` are bounded by `N` and `φ`, `∇φ` by `P`.
* `TauCeti.isSymmetric_of_hasFDerivAt_gradient`: over `ℝ`, the derivative of the gradient (the
  Hessian as an endomorphism of `E`) is a symmetric operator wherever it exists, provided the
  function is differentiable nearby.
* `IsOpen.exists_gradient_eq_and_eq_of_fderiv_gradient_eq_smul_id`: over `ℝ`, a function whose
  Hessian is `σ id` on a connected open set is `(σ / 2) ‖x‖² + ⟪c, x⟫ + β` there.
* `TauCeti.isLocalMax_sub_inner_of_forall_le` and `TauCeti.eq_gradient_of_forall_le`: over `ℝ`,
  if the affine function `u y + ⟪p, · - y⟫` lies above `u` on a neighbourhood of `y`, then
  `u - ⟪p, ·⟫` has a local maximum at `y`, and `p = ∇ u y` when `u` is differentiable at `y`.
* `TauCeti.norm_gradient_fderiv_apply_le`: `‖∇ (∂ᵥ f) x‖ ≤ ‖v‖ ‖D²f x‖`.
* `TauCeti.norm_iteratedFDeriv_two_sub_le_sum`: the operator norm of `D²f x - D²f y` is at most
  the sum, over an orthonormal basis `(bᵢ)`, of `‖∇ (∂_{bᵢ} f) x - ∇ (∂_{bᵢ} f) y‖`.
* `OrthonormalBasis.holderOnWith_iteratedFDeriv_two_of_dist_gradient_le`: if the gradients of the
  directional derivatives along an orthonormal basis are `α`-Hölder, so is `D²f`.
-/

public section

namespace TauCeti

open InnerProductSpace

open Filter
open scoped ComplexConjugate Gradient Topology

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {f g : F → 𝕜} {x : F}

/-- The continuous linear functional `y ↦ inner 𝕜 v y` has gradient `v` at every point `x`. -/
theorem hasGradientAt_inner_const_left (v x : F) :
    HasGradientAt (fun y : F => inner 𝕜 v y) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (innerSL 𝕜 v).hasFDerivAt.congr_fderiv ?_
  ext y
  simp

/-- The continuous linear functional `y ↦ inner 𝕜 v y` has gradient `v` at every point `x`. -/
@[simp]
theorem gradient_inner_const_left (v x : F) :
    ∇ (fun y : F => inner 𝕜 v y) x = v :=
  (hasGradientAt_inner_const_left v x).gradient

end TauCeti
