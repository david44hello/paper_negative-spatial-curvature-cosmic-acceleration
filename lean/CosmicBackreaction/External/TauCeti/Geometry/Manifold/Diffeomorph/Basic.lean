/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Diffeomorph.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

-- Access the constructor only to supply its missing public characterization.

/-!
# Differentials of diffeomorphisms

The differentials of a diffeomorphism and its inverse undo each other, so the differential is
nonzero exactly where the tangent space is nontrivial, pulls back only the zero covector to zero
(`Diffeomorph.comp_mfderiv_eq_zero_iff`), pulls back covectors bijectively
(`Diffeomorph.comp_mfderiv_bijective`), and undoes the pullback of vector fields along the
diffeomorphism.
Differentiability at a point is also preserved by postcomposition with a diffeomorphism, so the
chain rule for postcomposition holds without differentiability assumptions (both for `mfderiv`
and for vector-valued maps via `Diffeomorph.mvfderiv_diffeomorph_comp`), including for maps
intertwined by diffeomorphisms near a point, injectivity of the differential is preserved by
postcomposition, and the tangent images of a map, the ranges of its differentials, are mapped by
the differential under postcomposition. (The corresponding precomposition results hold more
generally for local diffeomorphisms in `TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition`.)
These facts support inverse isometries, calibrated immersions, and transport of curve
differentiability through diffeomorphisms. The underlying equivalence and function of a
diffeomorphism viewed as a partial diffeomorphism are also characterized, for composition with
partial coordinates, and pulling back a `C^m` maximal-atlas chart along a `C^n` diffeomorphism
(`m ≤ n`) preserves membership in the maximal `C^m` atlas (`Diffeomorph.trans_mem_maximalAtlas`,
`Diffeomorph.trans_mem_maximalAtlas_iff`).
The linear map underlying the differential of a diffeomorphism viewed as a linear equivalence
(`Diffeomorph.mfderivToContinuousLinearEquiv_toLinearMap`) is the differential. A diffeomorphism
that is the `k`-th iterate of `f` has the `k`-th iterate of `f⁻¹` as its inverse
(`Diffeomorph.coe_symm_eq_iterate`).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- The inverse of the inverse of a diffeomorphism is the diffeomorphism itself. -/
@[simp]
theorem symm_symm (h : M ≃ₘ^n⟮I, J⟯ N) : h.symm.symm = h :=
  Diffeomorph.ext fun _ ↦ rfl

/-- The differentials of a diffeomorphism and its inverse compose to the identity. -/
@[simp]
theorem mfderiv_apply_mfderiv_symm_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (v : TangentSpace J (h x)) :
    mfderiv I J h x (mfderiv J I h.symm (h x) v) = v := by
  have hid : (h : M → N) ∘ h.symm = id := funext h.apply_symm_apply
  have hder : mfderiv J J ((h : M → N) ∘ h.symm) (h x) v =
      mfderiv I J h (h.symm (h x)) (mfderiv J I h.symm (h x) v) :=
    mfderiv_comp_apply (h x) (h.mdifferentiable hn (h.symm (h x)))
      (h.symm.mdifferentiable hn (h x)) v
  rw [hid, mfderiv_id, h.symm_apply_apply] at hder
  exact hder.symm

/-- The differential of the inverse undoes the differential of a diffeomorphism. -/
@[simp]
theorem mfderiv_symm_apply_mfderiv_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (v : TangentSpace I x) :
    mfderiv J I h.symm (h x) (mfderiv I J h x v) = v := by
  have hh := mfderiv_apply_mfderiv_symm_apply h.symm hn (h x) v
  rw [h.symm_symm, h.symm_apply_apply] at hh
  exact hh

end Diffeomorph

end
