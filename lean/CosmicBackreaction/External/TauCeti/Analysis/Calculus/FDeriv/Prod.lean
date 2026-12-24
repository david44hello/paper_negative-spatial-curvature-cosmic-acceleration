/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.FDeriv.Prod. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Derivative lemmas on products

A function on a product `E × F` of the form `φ ∘ Prod.fst + ψ ∘ Prod.snd`, with `φ : E → G` and
`ψ : F → G`, is a *separated sum*: it depends on the two coordinates through two independent
functions. Its derivative at `(a, b)` is the coproduct `φ'.coprod ψ'` of the derivatives of the
two summands, so it vanishes exactly when both summands have vanishing derivative. This is the
first-order input for the study of critical points of separated sums, for instance of Morse
functions on a product manifold.

The derivative of a graph map `(x, y) ↦ (x, u (x, y))` can likewise be reconstructed from the
derivatives of its two coordinate slices. When the vertical slice has identity derivative, the
result is the canonical linear graph shear.

For a function of a scalar first variable, the partial derivatives along the coordinate lines
`s ↦ (s, b)` and `t ↦ (a, t)` are its derivative applied to `(1, 0)` and `(0, 1)`. The same holds
one order higher for the first derivative, and more generally along any line `r ↦ p + r • q`.
When the first variable lies in `𝕜 = ℝ` or `𝕜 = ℂ`, a function differentiable everywhere whose
partial derivative in the first variable vanishes everywhere is constant along every horizontal
line. For a function differentiable at every point of a union `𝕜 × T` of horizontal lines, the
partial derivative vanishes on `𝕜 × T` exactly when the function is constant along each of these
lines.

The derivative of the reflected map `(s, t) ↦ u(-s, t)` is the derivative of `u` at the
reflected point precomposed with the reflection `LinearIsometryEquiv.negFst`
(`TauCeti.fderiv_comp_neg_fst`); in particular the reflection negates the derivative along the
first factor and keeps the one along the second, and it keeps the distance of the derivative to
the derivative `(s, t) ↦ t • v` of a map constant along the first factor
(`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`).

The product `η (t) * u (t, x)` of a function of the first variable alone and a function on the
product, with values in a normed commutative algebra, has the expected derivative, with a norm
bound in terms of bounds on the factors and their derivatives (`TauCeti.hasFDerivAt_mul_fst`,
`TauCeti.norm_fderiv_mul_fst_le`).

In the same algebra setting, the map `(y, w) ↦ (y, f y * w)`, which rescales the fibre over `y` by
`f y`, has derivative `(u, n) ↦ (u, f z * n + w * D f(z) u)` at `(z, w)`
(`TauCeti.hasFDerivAt_prodMk_fst_mul_snd`, `TauCeti.fderiv_prodMk_fst_mul_snd`).

## Main declarations

* `HasFDerivAt.comp_fst_add_comp_snd`: the derivative of a separated sum is the coproduct of the
  derivatives of its summands.
* `TauCeti.hasDerivAt_prodMk_left`, `TauCeti.hasDerivAt_prodMk_right`: the coordinate lines
  through a point have velocities `(1, 0)` and `(0, 1)`.
* `TauCeti.hasDerivAt_fderiv_apply_fst`, `TauCeti.hasDerivAt_fderiv_apply_snd`: the partial
  derivatives of a first partial derivative.
* `TauCeti.hasDerivAt_fderiv_apply_line`: the derivative of a first derivative along a line.
* `TauCeti.apply_eq_apply_zero_of_fderiv_fst_eq_zero`: a differentiable function with vanishing
  partial derivative in its first variable, in `ℝ` or `ℂ`, is constant along horizontal lines.
* `TauCeti.eq_zero_of_fderiv_fst_eq_zero_of_tendsto`: such a function which tends to `0` along a
  nontrivial filter, for instance as `s → +∞`, on each horizontal line vanishes.
* `TauCeti.fderiv_fst_eqOn_zero_iff`: for a function differentiable at every point of `𝕜 × T`,
  with `𝕜 = ℝ` or `𝕜 = ℂ`, the partial derivative in the first variable vanishes on `𝕜 × T`
  exactly when the function is constant along the horizontal lines through `T`.
* `TauCeti.fderiv_comp_fst_add_comp_snd`: the same for the totalized derivative.
* `TauCeti.range_fderiv_prodMk_const`, `TauCeti.mem_range_fderiv_prodMk_const_iff`: the range
  of the derivative of `w ↦ (w, c)` is the kernel of the second projection.
* `TauCeti.surjective_fderiv_prodMap`: a product `Prod.map f g` of maps with surjective
  derivatives has surjective derivative; `TauCeti.surjective_fderiv_prodMap_of_differentiableOn`
  is the same on a product `s ×ˢ t` of open sets.
* `TauCeti.fderiv_comp_fst_add_comp_snd_eq_zero_iff`: a separated sum of differentiable functions
  is critical at `(a, b)` exactly when both summands are critical at `a` and `b`.
* `DifferentiableAt.hasFDerivAt_slice_fst`, `DifferentiableAt.hasFDerivAt_slice_snd`: the
  derivatives of the slices `y ↦ g (y, t)` and `t ↦ g (y, t)` of a map differentiable at the point
  `(y, t)`.
* `TauCeti.fderiv_slice_left`, `TauCeti.fderiv_slice_right`: the derivatives of the two slices
  of a function on a product are the restrictions of its derivative.
* `DifferentiableAt.isInvertible_fderiv_comp_inr_iff`: for a differentiable scalar-target map,
  invertibility of the right partial Fréchet derivative is equivalent to nonvanishing of the
  slice derivative.
* `TauCeti.differentiableAt_comp_snd_iff` and `TauCeti.fderiv_comp_snd`: a function of the
  second variable alone is differentiable exactly when the function is, and its derivative is the
  derivative of the function read on the second component, with no differentiability assumption.
* `TauCeti.fderiv_comp_snd_apply_mk_zero`: a function of the second variable alone has zero
  derivative along the first factor.
* `TauCeti.norm_fderiv_comp_snd_le`: the derivative of a function of the second variable alone
  has norm at most that of the derivative of the function.
* `TauCeti.fderiv_comp_fst`, `TauCeti.norm_fderiv_comp_fst_le`: the derivative of a function of
  the first variable alone, and the bound of its norm by that of the derivative of the function.
* `TauCeti.fderiv_add_comp_fst`: the derivative of `y ↦ f y + h y.1`, a function on the product
  plus a function of the first variable alone.
* `TauCeti.fderiv_comp_add_snd`: translating in the second coordinate commutes with taking the
  derivative.
* `TauCeti.fderiv_const_prodMk`: a map with a constant first coordinate has the derivative of its
  second coordinate, with no differentiability assumption.
* `TauCeti.fderiv_apply_fst`: the first coordinate of the derivative of a map into a product is
  the derivative of its first coordinate.
* `TauCeti.fderivWithin_fst_apply`, `TauCeti.fderivWithin_snd_apply`: the derivative within a set
  of a coordinate of a map into a product is that coordinate of its derivative within the set.
* `TauCeti.fderiv_apply_of_fst_eventuallyEq`: a map of products preserving the first coordinate
  near a point has derivative `v ↦ (v.1, D v)`, with `D` the derivative of its second coordinate.
* `HasDerivAt.hasFDerivAt_comp_snd`: a function `p ↦ x p.2` of a scalar second variable alone has
  derivative `(σ, τ) ↦ τ • x'`.
* `HasDerivAt.hasFDerivAt_comp_fst_sub_comp_snd`: the map `p ↦ u₁ p.1 - u₂ p.2` of two scalar
  variables has derivative `(s, t) ↦ s • a - t • b`.
* `TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right`: the derivative of a function
  on a product is the sum of the derivatives of its two slices.
* `TauCeti.fderiv_uncurry_apply`: the derivative of `(s, y) ↦ f s y` for a family with a scalar
  parameter, in terms of `deriv` in the parameter and the derivative of `f s`.
* `TauCeti.hasDerivAt_slice_left`, `TauCeti.hasDerivAt_slice_right`: the partial derivatives of
  a function in a scalar first or second variable are its derivative applied to `(1, 0)` and
  `(0, 1)`.
* `TauCeti.eventually_deriv_eq_fderiv_slice`: near `a`, the partial derivative in a scalar second
  variable of a family that is `C¹` at `(a, t)` is the derivative of the uncurried family applied
  to `(0, 1)`.
* `TauCeti.hasDerivAt_slice_right_left`, `TauCeti.hasDerivAt_slice_right_right`: the partial
  derivatives of a function on a triple product in a scalar middle or last variable are its
  derivative applied to `(0, 1, 0)` and `(0, 0, 1)`.
* `TauCeti.hasDerivAt_fst_slice_left`, `TauCeti.hasDerivAt_snd_slice_left`,
  `TauCeti.hasDerivAt_fst_slice_right`, `TauCeti.hasDerivAt_snd_slice_right`: the same for the two
  components of a map into a product.
* `TauCeti.strictMonoOn_fst_slice_of_pos`, `TauCeti.strictAntiOn_fst_slice_of_neg`: a vertical
  slice `t ↦ X(x, t)` of a map `(X, Y) : E × ℝ → ℝ × H` is strictly monotone (antitone) on an
  interval where `∂_y X` is positive (negative).
* `TauCeti.fderiv_apply_one_zero_fst_mul_fderiv_apply_zero_one_snd_eq_det`: at a point of a line
  `y = c` that a map of the plane sends into a horizontal line, `X_x Y_y` is its Jacobian
  determinant.
* `TauCeti.norm_deriv_slice_right_le`: the partial derivative in a scalar second variable has
  norm at most that of the derivative.
* `ContDiffOn.continuousOn_deriv_slice_right`: the partial derivative in a scalar second variable
  of a `C¹` map is continuous along every vertical segment inside its open domain.
* `TauCeti.continuous_deriv_slice_right_graph`: the partial derivative in a scalar second variable
  of a map that is `C¹` along a continuous graph `a ↦ (a, φ a)` is continuous along it.
* `TauCeti.continuous_fderiv_apply_slice_right`: for a `C¹` map, `t ↦ df(a, t) v` is continuous.
* `TauCeti.continuous_fderiv_slice_right`: the derivative of the second-variable slices of a `C¹`
  function of two variables is continuous in both variables.
* `TauCeti.tsupport_fderiv_slice_right_subset`: the derivatives of the second-variable slices
  are supported in the topological support of the function.
* `TauCeti.tsupport_deriv_slice_fst_subset`: a common closed support for nearby slices
  also supports the derivative in the scalar first variable.
* `TauCeti.fderiv_apply_mk_one_zero`: the derivative of a function in a scalar first variable,
  applied to `(1, 0)`, is the derivative of its first-variable slice.
* `HasFDerivAt.comp_graph`, `TauCeti.fderiv_comp_graph_apply`: the chain rule along a graph
  `x ↦ f (x, u x)`.
* `HasFDerivAt.superposition`: the chain rule for a superposition `x ↦ A x (u x)` in terms of the
  partial derivatives of `A`.
* `TauCeti.fderiv_comp_snd_prodMk`: the chain rule along a graph `w ↦ f (w.2, u w)` over the
  second factor of a product.
* `TauCeti.norm_fderiv_comp_graph_le`: the derivative along a graph has norm at most
  `‖Df‖ max 1 ‖Du‖`.
* `TauCeti.exists_bound_norm_fderiv_comp_graph`: along maps with values in a compact set and
  uniformly bounded derivatives, the derivatives of `x ↦ f (x, uᵢ x)` are uniformly bounded.
* `TauCeti.fderiv_lineMap_apply`, `TauCeti.fderiv_lineMap_apply_zero_one`,
  `TauCeti.norm_fderiv_lineMap_comp_inl_le`: the derivative of the straight-line homotopy
  `(x, t) ↦ AffineMap.lineMap (f x) (g x) t`, its time derivative `g x - f x`, and the bound of its
  spatial derivative by common bounds for `Df` and `Dg`.
* `HasFDerivAt.fderiv_comp_graph_eq_fderiv_slice_of_fderiv_right_eq_zero`: along a differentiable
  graph through a spatial critical point, only the parameter derivative contributes.
* `HasFDerivAt.comp_graph_of_fderiv_right_eq_zero`: a derivative witness along such a graph
  is the restriction of the ambient derivative to the first factor.
* `DifferentiableAt.hasFDerivAt_fst_prodMk_of_slices`: the derivative of a graph map from its
  horizontal derivative and its vertical identity derivative.
* `TauCeti.fderiv_comp_neg_fst`, `TauCeti.fderiv_comp_neg_fst_apply_mk_zero`,
  `TauCeti.fderiv_comp_neg_fst_apply_zero_mk`: the derivative of the reflected map
  `(s, t) ↦ u(-s, t)` and its derivatives along the two factors.
* `TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`: the reflection keeps the distance of the
  derivative to that of a map constant along the first factor.
* `TauCeti.hasFDerivAt_prodMk_fst_mul_snd`, `TauCeti.fderiv_prodMk_fst_mul_snd`: the derivative
  of the fibre rescaling `(y, w) ↦ (y, f y * w)`.
* `TauCeti.fderiv_clm_apply_comp_inr`: the derivative of `(z, v) ↦ g z v` along the second factor
  is `g x`.
* `HasFDerivAt.clm_comp_fst_apply`, `HasStrictFDerivAt.clm_comp_fst_apply`: the derivative of
  `v ↦ π v.1 (S v)` for a family `π` of continuous linear maps depending on the first variable.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {φ : E → G} {ψ : F → G} {φ' : E →L[𝕜] G} {ψ' : F →L[𝕜] G} {a : E} {b : F}

/-- The derivative of the second-variable slice `fun y ↦ f (a, y)` is the derivative of `f`
restricted to the second factor. -/
theorem fderiv_slice_right {f : E × F → G} (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (fun y ↦ f (a, y)) b = (fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inr 𝕜 E F) :=
  (hf.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv

section FstClmApplySnd

open Set

variable {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

/-- The derivative within `s ×ˢ univ` of `a ↦ (F a.1, C a.1 a.2)` at `(a₀, v)`, evaluated at
`(h, w)`, for `F : X → Y` and `C : X → V →L[𝕜] W` differentiable within `s` at `a₀`, is
`(DF h, DC h v + C a₀ w)`. -/
theorem fderivWithin_prodMk_fst_clm_apply_snd {s : Set X} {a₀ : X} {F : X → Y}
    {C : X → V →L[𝕜] W} (hF : DifferentiableWithinAt 𝕜 F s a₀)
    (hC : DifferentiableWithinAt 𝕜 C s a₀) (hs : UniqueDiffWithinAt 𝕜 s a₀) {v : V} (h : X)
    (w : V) :
    (fderivWithin 𝕜 (fun a : X × V ↦ (F a.1, C a.1 a.2)) (s ×ˢ univ) (a₀, v)) (h, w) =
      (fderivWithin 𝕜 F s a₀ h, fderivWithin 𝕜 C s a₀ h v + C a₀ w) := by
  have hmaps : MapsTo (Prod.fst : X × V → X) (s ×ˢ univ) s := fun _ hx ↦ hx.1
  have huniq : UniqueDiffWithinAt 𝕜 (s ×ˢ univ) (a₀, v) :=
    hs.prod uniqueDiffWithinAt_univ
  -- The calculus lemmas below are stated for explicit compositions with the two projections.
  -- The `change` steps only eta-expand those compositions and their derivatives.
  have hFp : DifferentiableWithinAt 𝕜 (fun a : X × V ↦ F a.1) (s ×ˢ univ) (a₀, v) := by
    change DifferentiableWithinAt 𝕜 (F ∘ Prod.fst) (s ×ˢ univ) (a₀, v)
    exact hF.comp (a₀, v) differentiableWithinAt_fst hmaps
  have hCp : DifferentiableWithinAt 𝕜 (fun a : X × V ↦ C a.1) (s ×ˢ univ) (a₀, v) := by
    change DifferentiableWithinAt 𝕜 (C ∘ Prod.fst) (s ×ˢ univ) (a₀, v)
    exact hC.comp (a₀, v) differentiableWithinAt_fst hmaps
  have hAp : DifferentiableWithinAt 𝕜 (fun a : X × V ↦ C a.1 a.2) (s ×ˢ univ) (a₀, v) :=
    hCp.clm_apply differentiableWithinAt_snd
  have hFp_eq := fderivWithin_comp (a₀, v) hF differentiableWithinAt_fst hmaps huniq
  change fderivWithin 𝕜 (fun a : X × V ↦ F a.1) (s ×ˢ univ) (a₀, v) = _ at hFp_eq
  have hCp_eq := fderivWithin_comp (a₀, v) hC differentiableWithinAt_fst hmaps huniq
  change fderivWithin 𝕜 (fun a : X × V ↦ C a.1) (s ×ˢ univ) (a₀, v) = _ at hCp_eq
  have hAp_eq := fderivWithin_clm_apply huniq hCp differentiableWithinAt_snd
  change fderivWithin 𝕜 (fun a : X × V ↦ C a.1 a.2) (s ×ˢ univ) (a₀, v) = _ at hAp_eq
  have hfst_app : (fderivWithin 𝕜 (Prod.fst : X × V → X) (s ×ˢ univ) (a₀, v)) (h, w) = h := by
    rw [fderivWithin_fst huniq]
    rfl
  have hsnd_app : (fderivWithin 𝕜 (Prod.snd : X × V → V) (s ×ˢ univ) (a₀, v)) (h, w) = w := by
    rw [fderivWithin_snd huniq]
    rfl
  rw [hFp.fderivWithin_prodMk hAp huniq, ContinuousLinearMap.prod_apply, hFp_eq,
    hAp_eq, hCp_eq]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply]
  rw [hfst_app, hsnd_app, add_comm]

end FstClmApplySnd

end TauCeti

end
