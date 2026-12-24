/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.Prod. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Derivatives of maps that factor through a projection

A map `g ∘ Prod.fst` on a product `M × N` depends on the first factor only, and its derivative at
`p` is the derivative of `g` at `p.1` applied to the first component of a tangent vector; similarly
for `g ∘ Prod.snd`. No differentiability hypothesis is needed: when `g` is not differentiable at
`p.1`, neither is `g ∘ Prod.fst` at `p`, since `g` is recovered from it by composing with
`x ↦ (x, p.2)`, so both derivatives vanish.

These are the chain-rule identities used to differentiate functions of one factor along vector
fields on a product manifold.

## Main results

* `TauCeti.mfderiv_comp_fst` and `TauCeti.mfderiv_comp_snd`: the derivative of a map that factors
  through a projection.
* `TauCeti.mfderiv_fst_apply` and `TauCeti.mfderiv_snd_apply`: the derivatives of the projections
  take the corresponding component of a tangent vector.
* `TauCeti.mvfderiv_comp_fst_apply` and `TauCeti.mvfderiv_comp_snd_apply`: the same for
  vector-valued functions, applied to a tangent vector.
* `TauCeti.mvfderiv_apply_eq_of_eventually_forall_eq`: the same for a function that agrees with a
  function of the first factor only for second coordinates near a point.
* `TauCeti.mvfderiv_comp_fst_add_comp_snd_apply`: the derivative of a separated sum
  `f ∘ Prod.fst + g ∘ Prod.snd` sends `(u, w)` to `df(u) + dg(w)`.
* `TauCeti.mvfderiv_comp_fst_add_comp_snd_eq_zero_iff` and
  `TauCeti.mfderiv_comp_fst_add_comp_snd_eq_zero_iff`: the differential of a separated sum vanishes
  at `p` exactly when the differentials of `f` at `p.1` and of `g` at `p.2` both vanish. For
  real-valued `f` and `g`: the critical points of the separated sum are the pairs of critical
  points.
* `TauCeti.mvfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd` and
  `TauCeti.mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd`: the same, read in the
  product charts with values in `E × E'` (`TauCeti.chartedSpaceProd`) for the model
  `𝓘(𝕜, E × E')`.
* `ContinuousLinearMap.mvfderiv_comp_fst_apply` and `ContinuousLinearMap.mvfderiv_comp_snd_apply`:
  the derivative of a continuous linear map applied to a vector-valued function of one factor.
* `TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply`: the product rule for a function of the first
  factor times a function of the second factor.
* `TauCeti.mvfderiv_comp_fst_apply_eq_smul_deriv` and
  `TauCeti.mvfderiv_comp_snd_apply_eq_smul_deriv`: for a scalar first, respectively second, factor,
  the derivative of a function of that factor in terms of the one-variable derivative `deriv`.
* `TauCeti.mvfderiv_curry_left`, `TauCeti.mvfderiv_curry_right`: the derivative of a slice with
  fixed second, respectively first, coordinate.
* `TauCeti.mvfderiv_diag_eq_add`: the derivative of `x ↦ S(x, x)` is the sum of the two
  partial derivatives of `S` on the diagonal.
* `TauCeti.mvfderiv_comp_prodMk_apply`: the chain rule for `y ↦ S(f y, g y)`, as the sum of the
  partial derivatives of `S` applied to the derivatives of `f` and `g`.
* `TauCeti.mfderiv_inr_eq_zero_of_forall_apply_eq`: a map constant on a slice `{p} × N` has
  differential vanishing on the vectors tangent to that slice.
* `HasDerivAt.mvfderiv_comp_fst_apply`: the derivative of a function of the scalar coordinate of
  `𝕜 × N`.
* `TauCeti.mfderiv_prodMap_comp_prodMkLeft` and `TauCeti.mfderiv_prodMap_comp_prodMkRight`:
  composing the differential of `Prod.map f g` with a slice inclusion commutes with the
  differential on the varied factor.
* `TauCeti.mfderiv_prodMap_apply_fst`: the differential of `Prod.map f g` acts on the first
  component of a tangent vector by the differential of `f`.
* `TauCeti.mfderiv_extChartAt_prod_apply`: the derivative of a product chart acts on each
  component through the derivative of the chart of that factor.
* `TauCeti.mfderivWithin_extChartAt_symm_prod_apply`: the derivative of the inverse of a product
  chart acts on each component through the derivative of the inverse chart of that factor;
  `TauCeti.mfderiv_extChartAt_symm_prod_apply` is the same for `mfderiv` without boundary.
* `TauCeti.mfderiv_extChartAt_symm_prod_modelSpace_apply`: when the second factor is a model
  space, the derivative of the inverse product chart is the identity on that factor.
* `TauCeti.mdifferentiableOn_modelSpace_prod_iff_differentiableOn`: on a product with a model
  space, differentiability on a product set inside a chart source is equivalent to Fréchet
  differentiability of the chart expression.
* `MDifferentiableAt.hasLeftInverse_mfderiv_fst_prod_iff`: the differential of a
  parameter-preserving map splits exactly when the differential of its slice splits.
* `MDifferentiableAt.injective_mfderiv_fst_prod_iff`: the differential of a
  parameter-preserving map is injective exactly when the differential of its slice is.
* `TauCeti.mfderiv_swap`: the derivative of the exchange of factors exchanges the components.
* `MDifferentiableAt.mfderiv_prodMk_apply`: the derivative of a pair of maps `x ↦ (f x, g x)`
  sends `v` to `(df v, dg v)`.
* `TauCeti.hasMFDerivAt_diag` and `TauCeti.mfderiv_diag_apply`: the derivative of the diagonal
  map `x ↦ (x, x)` sends `v` to `(v, v)`.
* `MDifferentiableAt.curry_left` and `MDifferentiableAt.curry_right`: a curried function
  differentiable jointly is differentiable in each variable separately.
* `MDifferentiableAt.mfderiv_uncurry_apply_zero_mk`: the differential of an uncurried family on
  a vertical vector `(0, v)` is the differential of the member of the family on `v`.
* `MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq`: the differential of a map restricting
  to `g` on a slice `M × {y}` is the differential of `g` on horizontal vectors `(u, 0)`.
* `MDifferentiableAt.mfderiv_uncurry_apply_mfderiv_uncurry_apply`: the differential of a family
  inverse at each parameter to another undoes the differential of that family, keeping the
  parameter direction.
* `MDifferentiableAt.mfderiv_snd_sub_fst_eq_mfderiv_of_mem_graph`: a curve on the graphs of a
  family of maps through the identity has velocity whose components differ by the infinitesimal
  motion of the family.

* `MDifferentiableAt.mfderiv_fst_apply` and `MDifferentiableAt.mfderiv_snd_apply`: the
  differential of a coordinate of a map into a product.
* `MDifferentiableAt.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct`: the derivative of a
  fibre-product condition `(f y).2 = (g y).1`.
* `MDifferentiableAt.mfderiv_prodMk_fst_snd_comp_apply`: the differential of
  `y ↦ ((φ (a y)).1, (ψ (b y)).2)`.
* `MDifferentiableAt.mfderiv_snd_eq_mfderiv_fst_of_fiberProduct_comp`: the derivative of a
  fibre-product condition `(φ (a y)).2 = (ψ (b y)).1` along maps `a` and `b`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a slice with fixed first coordinate is the product derivative composed
with the inclusion of the second tangent factor. -/
theorem mvfderiv_curry_right {f : M × N → F} (p : M) (x : N)
    (hf : MDifferentiableAt (I.prod J) 𝓘(𝕜, F) f (p, x)) :
    mvfderiv J (Function.curry f p) x =
      (mvfderiv (I.prod J) f (p, x)).comp
        (ContinuousLinearMap.inr 𝕜 (TangentSpace I p) (TangentSpace J x)) := by
  have hd := mvfderiv_comp_of_eq hf
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (rfl : (p, x) = (p, x))
  -- Remove the identity in the fixed-parameter inclusion `y ↦ (p, id y)`.
  dsimp only [id_eq] at hd
  rw [mfderiv_prod_right] at hd
  -- The product tangent synonym and the product of tangent synonyms have the same vectors;
  -- their `inr` maps agree pointwise. Composing with `y ↦ (p, y)` is currying at `p`.
  exact hd.trans (by ext v; rfl)

end TauCeti

/-! ### Product charts with values in a product of normed spaces -/

