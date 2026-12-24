/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.Bilinear. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Derivatives of maps built from a continuous bilinear map

The quadratic map `z ↦ B z z` attached to a continuous bilinear map `B : E →L[𝕜] E →L[𝕜] F` is
smooth, with derivative at `y` the polarization `B.flip y + B y` of `B` evaluated at `y`; since
that derivative is linear in `y`, the second derivative is the constant continuous linear map
`B.flip + B`. This is the derivative computation behind the local model of a nondegenerate
critical point, but it depends on nothing beyond the bilinear chain rule
`ContinuousLinearMap.hasStrictFDerivAt_of_bilinear` and the smoothness of bounded bilinear maps.

The same chain rule differentiates the pairing `y ↦ B (u y) (∂_w u y)` of a `C²` map `u` with one
of its directional derivatives, the one-form `x ↦ B x` pulled back along `u` and evaluated in the
direction `w`; its derivative involves the second derivative of `u`. Along a curve, it shows that a
pairing `s ↦ B (u s) (v s)` which is constant has vanishing derivative `B u' v + B u v'`.

## Main results

* `ContinuousLinearMap.contDiff_apply_self`: `z ↦ B z z` is `C^n` for every `n`, and its
  corollary `ContinuousLinearMap.differentiable_apply_self`.
* `ContinuousLinearMap.hasStrictFDerivAt_apply_self`: `z ↦ B z z` is strictly
  differentiable at `y`, with derivative the polarization of `B` evaluated at `y`.
* `ContinuousLinearMap.hasFDerivAt_apply_self`, and its `fderiv` form
  `ContinuousLinearMap.fderiv_apply_self`.
* `ContinuousLinearMap.fderiv_fderiv_apply_self`: the second derivative of `z ↦ B z z` is
  the constant `B.flip + B`.
* `ContinuousLinearMap.hasFDerivAt_bilinear_fderiv_apply`: the derivative of
  `y ↦ B (u y) (∂_w u y)` at a point where `u` is `C²`.
* `ContinuousLinearMap.contDiffAt_bilinear_fderiv_apply`: `y ↦ B (u y) (∂_w u y)` is `C^n` at a
  point where `u` is `C^(n+1)`.
* `ContinuousLinearMap.apply_add_apply_eq_zero_of_const`: if `s ↦ B (u s) (v s)` is constant, then
  `B u' (v t) + B (u t) v' = 0`.
* `ContinuousLinearMap.contDiff_precomp_comp`: the pullback `(v, w) ↦ B (L v) (L w)` of a
  continuous bilinear map `B` along a continuous linear map `L` depends smoothly on `(B, L)`.
* `ContDiffOn.clm_bilinearComp`: the pullback `B x (L₁ x ·) (L₂ x ·)` of a smooth family of
  bilinear maps along smooth families of linear maps is smooth.
* `ContinuousLinearMap.continuous_bilinearComp`: `B.bilinearComp L₁ L₂` is jointly continuous in
  `(B, L₁, L₂)`, and its family form `ContinuousAt.clm_bilinearComp`.
* `ContinuousLinearMap.iteratedFDeriv_pullbackBilinL_comp`: the iterated derivatives of a family
  of bilinear maps, read along `u` and pulled back along `u`, are those of the family, taken in
  the directions of the images under `u` and pulled back along `u`.
* `ContinuousLinearMap.apply_self_fderiv_eq_of_eventuallyEq`: a local map fixing zero and
  preserving quadratic functions has a derivative preserving those quadratic functions.
* `ContinuousAt.hasFDerivAt_clm_apply_zero`: evaluating a family `A q` of continuous linear maps,
  continuous at `p`, on a vector `x` is differentiable at `(0, p)`, with no differentiability in
  `q`. For instance, the tube `(u, t) ↦ γ t + A t u` around a curve `γ`, built from a merely
  continuous frame `A t` of normal vectors, is differentiable along the curve.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}

/-- The pullback `(v, w) ↦ B (L v) (L w)` of a continuous bilinear map `B` along a continuous linear
map `L` is `C^n` as a function of the pair `(B, L)`. -/
theorem _root_.ContinuousLinearMap.contDiff_precomp_comp :
    ContDiff 𝕜 n fun p : (F →L[𝕜] F →L[𝕜] G) × (E →L[𝕜] F) ↦
      (ContinuousLinearMap.precomp G p.2).comp (p.1.comp p.2) := by
  have h : (fun p : (F →L[𝕜] F →L[𝕜] G) × (E →L[𝕜] F) ↦
      (ContinuousLinearMap.precomp G p.2).comp (p.1.comp p.2)) = fun p ↦
      ((ContinuousLinearMap.compL 𝕜 E F G).flip p.2).comp (p.1.comp p.2) := by
    ext p v w
    rfl
  rw [h]
  exact ((ContinuousLinearMap.compL 𝕜 E F G).flip.contDiff.comp contDiff_snd).clm_comp
    (contDiff_fst.clm_comp contDiff_snd)

end TauCeti

end
