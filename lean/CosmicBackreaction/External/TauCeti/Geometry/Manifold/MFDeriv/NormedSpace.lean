/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.NormedSpace. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Derivatives of vector-valued functions

For a function `g` from a manifold to a normed space `F`, Mathlib has two derivatives at `x`:
`mfderiv I 𝓘(𝕜, F) g x`, with values in the tangent space `TangentSpace 𝓘(𝕜, F) (g x)`, and
`mvfderiv I g x`, with values in `F` itself. They differ by the identification of the tangent space
with `F`. The canonical identification relates their vanishing, injectivity and ranges.

## Main results

* `NormedSpace.fromTangentSpace_apply`, `NormedSpace.fromTangentSpace_symm_apply`: the canonical
  tangent-space identification of a normed space preserves the underlying vector, as an explicit
  equation.
* `TauCeti.mvfderiv_eq_fderiv_apply`: on normed spaces, `mvfderiv` applied to a tangent vector is
  `fderiv` applied to it.
* `TauCeti.mvfderiv_apply_one_eq_deriv`: on the scalar field, `mvfderiv` applied to `1` is
  `deriv`.
* `HasFDerivAt.mfderiv_apply`: on normed spaces, the manifold derivative of a map with Fréchet
  derivative `f'` applies `f'` through the tangent-space identifications.
* `TauCeti.mvfderiv_apply_eval`: the derivative of evaluation `a ↦ a u` of continuous linear maps
  is evaluation at `u`.
* `TauCeti.mvfderiv_comp_apply_of_differentiableAt`: the chain rule when the outer map is
  between normed spaces.
* `TauCeti.mvfderiv_comp_chartAt_apply`: the chain rule through a chart, with the tangent vector
  read in the tangent trivialization.
* `TauCeti.mvfderiv_scalar_comp`: the chain rule `d(φ ∘ g) = φ'(g x) • dg` for scalar `φ`.
* `ContinuousLinearMap.mvfderiv_comp` and `ContinuousLinearMap.mvfderiv_comp_apply`: the chain
  rule when the outer map is continuous linear. For a continuous linear equivalence,
  `ContinuousLinearEquiv.mvfderiv_comp_apply` requires no differentiability hypothesis.
* `ContinuousLinearMap.mvfderiv_comp_modelWithCorners_apply`: the derivative of a continuous linear
  map `L` composed with a model with corners is `L`.
* `ContinuousLinearMap.mfderiv_iterate`, `ContinuousLinearMap.mfderiv_iterate_apply`: the
  derivative of the `n`-th iterate of a continuous linear map `A` is `A ^ n` at every point.
* `MDifferentiableAt.mvfderiv_prod_eq_add_apply`: the vector-valued derivative on a product
  is the sum of its partial derivatives.
* `MDifferentiableAt.mvfderiv_prod_eq_apply_of_snd_eq_zero`,
  `MDifferentiableAt.mvfderiv_prod_eq_apply_of_fst_eq_zero`: along a tangent vector of one factor,
  the derivative on a product is the derivative of the slice through the point.
* `MDifferentiableAt.mvfderiv_prod_eq_zero_iff`: the derivative on a product vanishes exactly when
  the derivatives of both slices through the point do.
* `MDifferentiableAt.mfderiv_prodMk_id_apply`: the derivative of the graph map `y ↦ (y, u y)`
  sends a tangent vector `v` to `(v, d u v)`.
* `TauCeti.fderiv_comp_graph_apply_of_mdifferentiableAt`: the chain rule along the graph of a
  manifold-valued map on a normed space.
* `TauCeti.fderiv_comp_apply_eq_mfderiv`: the chain rule for a map between normed spaces which
  factors through a manifold.
* `HasMFDerivAt.hasDerivAt_comp_graph`: the chain rule `d/du f(u, γ u) = ∂_t f + d(f u)(γ')` along
  a curve in a manifold.
* `TauCeti.continuous_fderiv_of_contMDiff`: the derivative in the domain variable of a `C¹`
  family along a `C¹` manifold-valued map is continuous.
* `TauCeti.mfderiv_apply_eq_zero_of_const_line`: the derivative of a map from a normed space
  vanishes on a direction along which the map is constant.
* `MDifferentiableAt.mvfderiv_prodMk_apply`: the derivative of a pair map into a product of normed
  spaces is the pair of the derivatives.
* `MDifferentiableAt.mvfderiv_fst_apply` and `MDifferentiableAt.mvfderiv_snd_apply`: the derivative
  of a component of a map into a product of normed spaces is that component of the derivative.
* `TauCeti.mvfderiv_apply`: the derivative of a component of a function into a finite product is
  the component of its derivative, and `TauCeti.mvfderiv_apply_apply` is its evaluated form.
* `mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply`,
  `mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply`: evaluating `mvfderiv` is evaluating
  `mfderiv` and applying the canonical tangent-space identification, with both sides of one type.
* `Submodule.map_mvfderiv`: the image of a tangent submodule under `mvfderiv` is the image under
  the canonical tangent-space identification of its image under `mfderiv`.
* `TauCeti.mvfderiv_const_smul`: `mvfderiv` commutes with multiplication by a constant scalar.
* `TauCeti.mvfderiv_const_smul_field`: the same for a scalar in a division semiring, without a
  differentiability hypothesis.
* `TauCeti.mdifferentiableAt_const_smul_iff₀`, `TauCeti.contMDiffAt_const_smul_iff₀`: for a
  nonzero scalar `c`, the map `c • g` is differentiable, or `C^n`, at a point exactly when `g` is.
* `TauCeti.mfderiv_fun_const_smul_field`: `mfderiv` of `c • g` is `c` times that of `g`, without a
  differentiability hypothesis.
* `TauCeti.mvfderiv_smul_algebra`: the Leibniz rule for multiplication by a function with values in
  a normed algebra acting on the target.
* `TauCeti.mvfderiv_apply_eq_neg_mul_mul_of_mul_eq_one`: the derivative of a pointwise inverse in a
  normed algebra is `dg = -g (df) g`.
* `TauCeti.mvfderiv_smul_left`: for a group acting on a normed space by continuous linear maps,
  the derivative of `k • ·` is `k • ·`.
* `TauCeti.mvfderiv_add_const`: adding a constant does not change `mvfderiv`, without a
  differentiability hypothesis, and neither does adding one on the left
  (`TauCeti.mvfderiv_const_add`) or subtracting one (`TauCeti.mvfderiv_sub_const`).
* `TauCeti.mvfderiv_fun_sum`: `mvfderiv` of a finite sum of differentiable functions is the sum of
  their `mvfderiv`s.
* `Filter.EventuallyEq.mvfderiv_eq`: `mvfderiv` depends only on the germ of the function.
* `TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt`: a map with the germ of the extended chart
  at `x` has the identity as derivative at `x`.
* `TauCeti.mvfderiv_modelWithCorners_apply`: the derivative of a model with corners is the
  identity.
* `TauCeti.mvfderiv_eq_fderivWithin_range`: the derivative at `x` of a map differentiable at
  `x` is the derivative of its coordinate expression within the range of the model with corners.
* `TauCeti.mvfderiv_eq_fderivWithin_extChartAt_target`: the derivative at `x` of a map
  differentiable at `x` is the derivative of its coordinate expression within the extended chart
  target.
* `TauCeti.mvfderiv_eq_zero_iff`: `mvfderiv I g x = 0 ↔ mfderiv I 𝓘(𝕜, F) g x = 0`.
* `TauCeti.range_mvfderiv_eq_top_of_mfderiv_ne_zero`: the derivative of a scalar function at a
  noncritical point is onto the scalars.
* `TauCeti.range_mvfderiv`: the tangent-space identification transports derivative ranges.
* `TauCeti.injective_mvfderiv_iff`:
  `Function.Injective (mvfderiv I g x) ↔ Function.Injective (mfderiv I 𝓘(𝕜, F) g x)`.
* `TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero`: a function whose `mvfderiv` is nonzero on
  some tangent vector is differentiable there.
* `TauCeti.mfderiv_neg_eq_zero_iff`: `mfderiv I 𝓘(𝕜, F) (-g) x = 0 ↔ mfderiv I 𝓘(𝕜, F) g x = 0`.
* `TauCeti.exists_contMDiffAt_mvfderiv_eq_one`, `TauCeti.exists_contMDiffAt_mvfderiv_ne_zero`: any
  nonzero tangent vector admits a scalar function `C^n` at the point whose differential sends it to
  `1`.
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The canonical model-space tangent identification preserves the underlying vector.
Use this equation explicitly: automatic simplification can change an equality's codomain
from the tangent fibre to the model, whose normed-space instances are distinct. -/
theorem _root_.NormedSpace.fromTangentSpace_apply (x : E) (v : TangentSpace 𝓘(𝕜, E) x) :
    NormedSpace.fromTangentSpace (𝕜 := 𝕜) x v = v := rfl

/-- The inverse model-space tangent identification preserves the underlying vector.
As with `fromTangentSpace_apply`, this equation is for explicit tangent/model conversions. -/
theorem _root_.NormedSpace.fromTangentSpace_symm_apply (x : E) (v : E) :
    (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm v = v := rfl

/-- For a normed vector-space target, `mvfderiv` applied to a tangent vector is the canonical
tangent-space identification applied to `mfderiv` of that vector. Both sides have type `F`, so
this is the form to rewrite with. -/
theorem _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
    (f : M → F) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(𝕜, F) f x v) := rfl

/-- The derivative at `x` of a vector-valued function, read in the target space, depends only on
the germ of the function at `x`. -/
theorem _root_.Filter.EventuallyEq.mvfderiv_eq {f₁ f : M → F} {x : M} (hf : f₁ =ᶠ[𝓝 x] f) :
    mvfderiv I f₁ x = mvfderiv I f x := by
  ext v
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hf.mfderiv_eq]
  -- `tangentSpaceCast` identifies two tangent spaces of `F`, both of which are `F` itself.
  rfl

/-- A map into the model space with the germ of the extended chart at `x` has the identity as
derivative at `x`, a tangent vector at `x` being read as a vector of the model space. -/
theorem mvfderiv_apply_of_eventuallyEq_extChartAt {f : M → E} {x : M}
    (hf : f =ᶠ[𝓝 x] extChartAt I x) (v : TangentSpace I x) : mvfderiv I f x v = v := by
  rw [hf.mvfderiv_eq]
  simp only [mvfderiv, mfderiv_extChartAt_eq_id]
  -- Both tangent identifications are the identity of `E` across type synonyms.
  rfl

/-- The chain rule for a vector-valued function on a manifold followed by a map between normed
spaces that is differentiable at the relevant point, evaluated on a tangent vector. -/
theorem mvfderiv_comp_apply_of_differentiableAt {g : M → F} {φ : F → F'} {x : M}
    (hφ : DifferentiableAt 𝕜 φ (g x)) (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (φ ∘ g) x v = fderiv 𝕜 φ (g x) (mvfderiv I g x v) := by
  rw [mvfderiv_comp_apply x hφ.mdifferentiableAt hg, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]

/-- The chain rule for a vector-valued function on a manifold followed by a continuous linear map,
evaluated on a tangent vector: the derivative of `L ∘ g` is `L` applied to the derivative of `g`. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp_apply (L : F →L[𝕜] F') {g : M → F} {x : M}
    (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (L ∘ g) x v = L (mvfderiv I g x v) := by
  rw [mvfderiv_comp_apply_of_differentiableAt L.differentiableAt hg, ContinuousLinearMap.fderiv]

/-- The derivative of a finite sum of vector-valued functions, read in the target space, is the
sum of their derivatives at a point where each summand is differentiable. This is the manifold
version of `fderiv_fun_sum`. -/
theorem mvfderiv_fun_sum {ι : Type*} {u : Finset ι} {f : ι → M → F} {x : M}
    (hf : ∀ i ∈ u, MDiffAt (f i) x) :
    mvfderiv I (fun y ↦ ∑ i ∈ u, f i y) x = ∑ i ∈ u, mvfderiv I (f i) x := by
  have hfun : (fun y ↦ ∑ i ∈ u, f i y) = ∑ i ∈ u, f i := by
    ext y
    simp
  have hH : HasMFDerivAt I 𝓘(𝕜, F) (∑ i ∈ u, f i) x (∑ i ∈ u, mvfderiv I (f i) x) :=
    HasMFDerivAt.sum fun i hi ↦ (hf i hi).hasMFDerivAt
  ext v
  rw [hfun, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hH.mfderiv]
  -- The tangent spaces of `F` in which `mfderiv` takes values are `F` itself.
  rfl

end TauCeti
