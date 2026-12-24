/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.InnerProductSpace.LinearIsometry. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.Normed.Operator.LinearIsometry
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Linear isometries, orthogonal complements, and product decompositions

A linear isometry `f : E →ₗᵢ[𝕜] F` out of a complete inner product space identifies `F` with the
product of `E` and the orthogonal complement of the range of `f`, by `(u, w) ↦ f u + w`. Read
through this identification, `f` itself is the inclusion `u ↦ (u, 0)` of the first factor. This is
the normal form in which Mathlib's `Manifold.IsImmersionAt` asks for a map to be written in charts,
so this decomposition is what exhibits a linear isometry, and the maps of spheres and balls it
induces, as immersions.

A linear isometry also carries the orthogonal complement of a vector into the orthogonal
complement of its image; this is how it transports the stereographic charts of unit spheres. For
Euclidean spaces, a linear isometry matching a pair of standard basis vectors matches the
corresponding coordinates; this is how it transports the half-space charts of closed balls.

An isometry between the orthogonal complements of two unit vectors extends uniquely to
an ambient isometry sending one vector to the other. This extension works over both real
and complex inner product spaces, without completeness or dimension assumptions.

Orthogonal line coordinates associated with a unit vector identify the ambient space with
the product of its orthogonal hyperplane and the scalar line. The `L²` product version is
isometric; the ordinary product version is a continuous linear equivalence used for line
sections and product integration.

Along a smooth family of linear isometries of a finite-dimensional inner product space, the
inverses again depend smoothly on the parameter: expanding in an orthonormal basis `bᵢ`,
`(R p)⁻¹ x = ∑ i, ⟪R p bᵢ, x⟫ bᵢ`. So a smooth path of linear isometries moves the unit sphere by
diffeomorphisms.

## Main definitions

* `TauCeti.orthogonalLineIsometry` and `TauCeti.orthogonalLineEquiv`: orthogonal line coordinates.
* `TauCeti.lineOrthogonalIsometry`: isometric orthogonal line coordinates with the factors swapped,
  the scalar line first.
* `TauCeti.prodEuclideanIsometry`: a linear isometry of the `L²` product `ℝ × E` onto the Euclidean
  space of dimension `dim E + 1`.
* `LinearIsometry.orthogonalLeftInverse`: the contractive left inverse obtained by orthogonal
  projection onto the range, without completeness of the ambient space.
* `LinearIsometry.prodOrthogonalRangeEquiv`: the continuous linear equivalence
  `E × (range f)ᗮ ≃L[𝕜] F` given by `(u, w) ↦ f u + w`.
* `LinearIsometry.orthogonalComplementSingletonMap`: the restriction of a linear isometry to a map
  `(𝕜 ∙ v)ᗮ →ₗᵢ[𝕜] (𝕜 ∙ w)ᗮ`, where `w` is the image of `v`.

* `LinearIsometryEquiv.extendOrthogonalComplement`: extend an isometry of orthogonal
  complements by its prescribed action on the radial line.

## Main results

* `LinearIsometry.apply_eq_of_map_single`: a linear isometry of Euclidean spaces sending the `i`-th
  standard basis vector to the `j`-th one reads the `i`-th coordinate off as the `j`-th coordinate
  of the image.
* `LinearIsometry.inner_apply_eq_zero_of_anticomm`: a map anticommuting with a linear
  isometry sends its fixed vectors to vectors orthogonal to them.
* `LinearMap.eq_of_apply_eq_of_eqOn_orthogonal`: linear maps agreeing on a vector and
  its orthogonal complement are equal, without a unit-norm assumption.
* `LinearIsometryEquiv.eq_extendOrthogonalComplement_iff`: a linear isometry equals the
  extension if and only if it agrees with it on the unit vector and its orthogonal complement.
* `LinearIsometryEquiv.inner_toLinearEquiv_conj_apply`: the matrix entries of an operator
  conjugated by a linear isometry equivalence.
* `LinearIsometryEquiv.forall_orthonormal_iff`: a condition holds along all orthonormal families
  in the target of a linear isometry equivalence exactly when it holds for the images of all
  orthonormal families in its source.
* `LinearIsometryEquiv.forall_orthonormal_sum_inner_conj_iff`,
  `LinearIsometryEquiv.forall_orthonormal_sum_re_inner_conj_iff`: a condition on the diagonal sums
  `∑ᵢ ⟪T wᵢ, wᵢ⟫` (resp. on their real parts `∑ᵢ re ⟪T wᵢ, wᵢ⟫`) of an operator along all
  orthonormal families is invariant under conjugation by a linear isometry equivalence.
* `LinearIsometryEquiv.inner_map_left_eq_of_involutive`: an involutive linear isometry equivalence
  is self-adjoint.
* `ContDiff.linearIsometryEquiv_symm_apply`: the inverses along a smooth family of linear
  isometries of a finite-dimensional space form a smooth family.
-/

public section

noncomputable section

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {x : E} {y : F}

/-- Extend an isometry between the orthogonal complements of two unit vectors by sending
one unit vector to the other. The extension uses Mathlib's
`Submodule.orthogonalDecomposition` and `LinearIsometryEquiv.toSpanUnitSingleton`. -/
noncomputable def extendOrthogonalComplement
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    E ≃ₗᵢ[𝕜] F :=
  (𝕜 ∙ x).orthogonalDecomposition.trans
    (((toSpanUnitSingleton x hx).symm.trans (toSpanUnitSingleton y hy)).withLpProdCongr 2 e |>.trans
      (𝕜 ∙ y).orthogonalDecomposition.symm)

/-- On the orthogonal direct sum, the extension acts on the radial and transverse
components separately. -/
@[simp]
theorem extendOrthogonalComplement_apply_smul_add
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (r : 𝕜) (v : (𝕜 ∙ x)ᗮ) :
    e.extendOrthogonalComplement hx hy (r • x + v) = r • y + e v := by
  -- Write `r • x + v` as the image of its components under the orthogonal decomposition.
  have h : r • x + (v : E) =
      (𝕜 ∙ x).orthogonalDecomposition.symm (WithLp.toLp 2 (toSpanUnitSingleton x hx r, v)) := by
    simp
  simp only [h, extendOrthogonalComplement, trans_apply, apply_symm_apply, withLpProdCongr_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, symm_apply_apply]
  simp

/-- The extension sends the distinguished unit vector to the distinguished target vector. -/
@[simp]
theorem extendOrthogonalComplement_apply_self
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    e.extendOrthogonalComplement hx hy x = y := by
  simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 1 0

/-- The extension agrees with the original isometry on the orthogonal complement. -/
@[simp]
theorem extendOrthogonalComplement_apply_coe
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (v : (𝕜 ∙ x)ᗮ) : e.extendOrthogonalComplement hx hy v = e v := by
  simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 0 v

end LinearIsometryEquiv

/-! ### Smooth paths of linear isometries -/

