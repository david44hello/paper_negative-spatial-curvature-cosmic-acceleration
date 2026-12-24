/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.ImplicitFunction.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Smoothness of the complemented-kernel implicit function theorem

Let `f : E → F` be a map between Banach spaces which is strictly differentiable at `a` with
surjective derivative `f'` whose kernel is complemented. Mathlib's
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented` straightens `f` near `a`: it is
the homeomorphism `x ↦ (f x, P (x - a))` onto a neighbourhood of `(f a, 0)` in `F × ker f'`, where
`P` is the continuous projection onto `ker f'` chosen by the complementation hypothesis, and its
inverse restricted to the slice `{f a} × ker f'` is the implicit function of `f`.

Mathlib records the strict differentiability of that homeomorphism and of its inverse. This file
adds the `C^n` statements, obtained from Mathlib's smooth inverse theorem for an
`OpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`, and the value of the inverse
homeomorphism at `(f a, 0)`.

Smoothness of the inverse at a point of the target needs the derivative of the coordinate map to
be invertible there. At the base point that is the hypothesis of the theorem; away from it, it is
supplied by `TauCeti.Analysis.Calculus.InverseFunctionTheorem`, on the open neighbourhood
`HasStrictFDerivAt.implicitCoordSource` of the base point that the inverse function theorem itself
produced. So the implicit function is `C^n` on a whole neighbourhood of the origin of the slice,
not only at the origin: enough to compare two implicit-function charts smoothly, which is what a
manifold structure on a level set asks for.

Mathlib's `ImplicitFunctionData.contDiffAt_implicitFunction` is a `C^n` implicit function theorem
for the same data. It does not cover the complemented-kernel results below: it is stated over
`[RCLike 𝕜]` and assumes `n ≠ 0`,
whereas the results below hold over an arbitrary `[NontriviallyNormedField K]` — the generality in
which the underlying homeomorphism, and its consumer `TauCeti.levelSetChart`, are stated — and for
every `n : ℕ∞ω`. For product domains over `RCLike` scalars, this file strengthens Mathlib's
pointwise conclusion to smoothness on one open neighbourhood.

The implicit-function chart `Φ x = (f x, P (x - a))` also shows that a function `g` is locally a
function of `f` as soon as its derivative vanishes on the kernel of the derivative of `f`. Read
through `Φ`, such a `g` has zero derivative along each slice `{y} × ker f'`, so it is constant on
the convex pieces of those slices. Near `a` it is therefore `h ∘ f` with `h y = g (Φ⁻¹ (y, 0))`,
and `h` is as smooth as `f` and `g`.

## Main results

* `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`: a `C^n` equation on an open set with
  invertible partial derivative has an implicit function which is `C^n` on one open neighbourhood.
* `ContDiffOn.exists_isOpen_contDiffOn_implicitParameter`: the case of a scalar unknown, solving
  `ℓ (H (λ, u)) = 0` for `λ` when `ℓ` is one on the derivative of `H` in the `λ` direction.
* `ContDiffAt.exists_contDiffAt_zero_continuation`: a zero of `f (p₀, ·)` with invertible
  derivative continues to a family of zeros of `f (p, ·)`, `C^n` at `p₀` and locally unique.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_symm_self`: the inverse
  homeomorphism sends `(f a, 0)` back to the base point `a`.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented`: the
  complemented-kernel implicit-function homeomorphism is as smooth as the equation, at every point
  where the equation is.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm`: so is its
  inverse, at the image `(f a, 0)` of the base point.
* `HasStrictFDerivAt.eventually_implicitFunctionOfComplemented_eq`: near `0`, Mathlib's two
  spellings of the implicit function agree.
* `ContinuousLinearMap.implicitCoordEquiv`: the derivative `x ↦ (f' x, P x)` of the coordinate
  map, as a continuous linear equivalence; its inverse is the inclusion on `{0} × ker f'`
  (`ContinuousLinearMap.implicitCoordEquiv_symm_apply_zero_mk`).
* `ContinuousLinearMap.exists_isInvertible_prod_ker_of_surjective`: over `ℝ` or `ℂ`, for an onto
  operator `f` with finite-dimensional kernel there is a continuous linear map `q` to its kernel
  making the pair `(f, q)` invertible.
* `ContinuousLinearMap.linearCoord`: for a surjective linear map `A` between finite-dimensional
  real spaces, the coordinates `x ↦ (A x, P x)` with `P` a projection onto `ker A`
  (`ContinuousLinearMap.linearCoord_apply_fst`, `ContinuousLinearMap.linearCoord_coe`),
  and the linear section `ContinuousLinearMap.linearSection` of `A`, `y ↦ L⁻¹ (y, 0)`
  (`ContinuousLinearMap.apply_linearSection`, `ContinuousLinearMap.linearCoord_linearSection`).
  Every `x` is `s (A x) + P x` (`ContinuousLinearMap.linearSection_add_linearCoord_snd`).
* `HasStrictFDerivAt.implicitCoordSource`: an open neighbourhood of the base point on which the
  derivative of the coordinate map stays invertible.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_congr` and
  `HasStrictFDerivAt.implicitCoordSource_congr`: both constructions depend only on the equation
  and the base point.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem`: the
  inverse homeomorphism is `C^n` at every point of the target coming from that neighbourhood.
* `HasStrictFDerivAt.surjective_of_mem_implicitCoordSource`: the derivative of the equation stays
  surjective on that neighbourhood.
* `HasStrictFDerivAt.exists_isSliceChart_preimage_zero`: near a point where a `C^n` map has
  surjective derivative with complemented kernel, a `C^n` ambient chart flattens its zero set onto
  that kernel.
* `ContDiffAt.exists_eventuallyEq_comp_of_ker_fderiv_le`: near such a point, a `C^n` function
  whose derivative vanishes on the kernel of the derivative of `f` is `h ∘ f` for a function `h`
  which is `C^n` at `f a`.
* `ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`: the local normal form of a
  submersion. Near such a point a `C^n` map is its derivative composed with a `C^n` diffeomorphism
  `Θ x = L⁻¹ (f x, P (x - a))`, where `L = ContinuousLinearMap.implicitCoordEquiv`, so in suitable
  source coordinates a submersion is a surjective linear map.
* `ContDiffOn.exists_straightening_of_surjective_fderiv`: in finite dimensions, a `C¹` map with
  surjective derivative at `x₀` is `Dθ(x₀) ∘ Ψ` for a `C¹` map `Ψ` whose derivative is invertible
  near `x₀`.
* `ContDiffOn.exists_openPartialHomeomorph_apply_eq_of_linearIndependent`: in finite dimensions,
  a `C^m` map to `ℝ^S`, `m ≥ 1`, whose derivative components are linearly independent has its
  components among the coordinates of a `C^m` chart with values in `ℝⁿ`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace ContDiffOn

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A `C^n` equation on an open subset of a product whose derivative in the second variable is
invertible has an implicit function which is `C^n` on one open neighbourhood of the base parameter.

Mathlib proves smoothness at the base point. The local inverse used in that proof is smooth on its
whole open target, so restricting that target to the slice through the equation value gives a
single neighbourhood on which the implicit function is smooth. This distinction matters at
infinite regularity, where pointwise smoothness need not provide one neighbourhood valid for all
finite orders. -/
theorem exists_isOpen_contDiffOn_implicitFunction {u : E₁ × E₂} {f : E₁ × E₂ → F}
    {s : Set (E₁ × E₂)} {n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s)
    (hu : u ∈ s) (hn : n ≠ 0)
    (hi : (fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ U : Set E₁, IsOpen U ∧ u.1 ∈ U ∧
      ContDiffOn 𝕜 n ((hf.contDiffAt (hs.mem_nhds hu)).implicitFunction hn hi) U := by
  let hfu : ContDiffAt 𝕜 n f u := hf.contDiffAt (hs.mem_nhds hu)
  let hstrict := hfu.hasStrictFDerivAt hn
  let φ := hstrict.implicitFunctionDataOfProdDomain hi
  let e₀ := φ.hasStrictFDerivAt.toOpenPartialHomeomorph φ.prodFun
  let e := e₀.restrOpen s hs
  let U : Set E₁ := (fun x ↦ (f u, x)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hue : u ∈ e.source := by
    -- Restricting `e₀` to `s` replaces its source by `e₀.source ∩ s`.
    change u ∈ e₀.source ∩ s
    refine ⟨?_, hu⟩
    simpa only [e₀, φ, HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using
      φ.hasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
  have huU : u.1 ∈ U := by
    -- Membership in `U` unfolds to membership of the corresponding slice point in `e.target`.
    change (f u, u.1) ∈ e.target
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen, e₀, φ,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe, ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using e.map_source hue
  have hinv : ContDiffOn 𝕜 n e.symm e.target := by
    intro y hy
    have hxe : e.symm y ∈ e.source := e.map_target hy
    have hxe₀ : e.symm y ∈ e₀.source := hxe.1
    have hxS : e.symm y ∈ s := hxe.2
    have hy₀ : y ∈ e₀.target := by
      rw [← e.right_inv hy]
      exact e₀.map_source hxe₀
    have hprodAt : ContDiffAt 𝕜 n φ.prodFun (e₀.symm y) := by
      have hfAt : ContDiffAt 𝕜 n f (e₀.symm y) := by
        apply hf.contDiffAt (hs.mem_nhds ?_)
        simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hxS
      convert hfAt.prodMk contDiffAt_fst using 1
      funext x
      simp only [ImplicitFunctionData.prodFun_apply, φ,
        HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
        HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain]
    have hiAt : ContDiffAt 𝕜 n e₀.symm y :=
      φ.hasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm hy₀ hprodAt
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hiAt.contDiffWithinAt
  refine ⟨U, hU, huU, ?_⟩
  have hcomp : ContDiffOn 𝕜 n (fun x ↦ (e.symm (f u, x)).2) U :=
    (hinv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ hx).snd
  simpa only [hfu, hstrict, φ, e₀, e, U, ContDiffAt.implicitFunction_def,
    HasStrictFDerivAt.implicitFunctionOfProdDomain_def,
    ImplicitFunctionData.implicitFunction_def, Function.curry_apply,
    OpenPartialHomeomorph.coe_restrOpen_symm] using hcomp

end ContDiffOn

/-! ### Functions constant along the level sets of a submersion -/

end
