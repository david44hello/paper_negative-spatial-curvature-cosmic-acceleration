/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Diffeomorphism.Sphere. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The orthogonal group acts on the sphere by diffeomorphisms

A linear isometry equivalence of a real inner product space `E` preserves norms, so it restricts
to a self-map of the unit sphere; this file shows that restriction is a diffeomorphism of the
sphere as an analytic manifold, and assembles the restrictions into a group homomorphism
`(E ≃ₗᵢ[ℝ] E) →* Diff (𝓡 n) (sphere (0 : E) 1) m` into the self-diffeomorphism group of
`TauCeti.Geometry.Diffeomorphism.Group`. Taking `E = EuclideanSpace ℝ (Fin (n + 1))`, whose
linear isometry group is the orthogonal group `O(n + 1)`, this is the reference inclusion
`O(n + 1) → Diff(Sⁿ)`.

The inclusion is continuous for the subspace topology on `O(n + 1)` and the weak Whitney `C^m`
topology on the diffeomorphism group, from `TauCeti.Geometry.Diffeomorphism.Topology`. More
generally, restricting a continuous family of linear isometry equivalences to the unit sphere
gives a continuous family of `C^m` maps. This is the map whose source and target the Smale
conjecture `Diff(S³) ≃ O(4)` (`[Kir97, Problem 4.34]`, Hatcher) compares: the conjecture asserts
that `TauCeti.orthogonalToDiffSphere 3 ω` is a homotopy equivalence, a statement that needs the
continuity proved here.

## Main definitions

* `LinearIsometryEquiv.unitSphereEquiv`: the self-equivalence of the unit sphere
  obtained by restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereDiffeomorph`: that restriction as a `C^m`
  diffeomorphism of the unit sphere, viewed as a manifold modelled on `𝓡 n`.
* `LinearIsometryEquiv.unitSphereDiffHom`: the group homomorphism
  `(E ≃ₗᵢ[ℝ] E) →* Diff (𝓡 n) (sphere (0 : E) 1) m`.
* `TauCeti.orthogonalToDiffSphere`: the reference inclusion `O(n + 1) → Diff(Sⁿ)`, the case
  `E = EuclideanSpace ℝ (Fin (n + 1))` of `unitSphereDiffHom`.

## Main results

* `LinearIsometryEquiv.contMDiff_unitSphereEquiv`: the restriction to the unit sphere is
  `C^m` for every smoothness exponent, so the linear isometry group acts on the unit sphere by
  `C^m` maps (a `ContMDiffConstSMul` instance). So does the group of linear isometries over any
  scalar ring, such as the unitary group of a complex inner product space, since by the
  Mazur–Ulam theorem they are real linear.
* `LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv`: the differential of the restriction,
  read in the ambient spaces through the sphere inclusions, is the linear isometry itself.
* `LinearIsometryEquiv.isometry_unitSphereEquiv`: it is an isometry for the distance the
  sphere inherits from `E`, so the action is by isometries of the round sphere.
* `LinearIsometryEquiv.unitSphereDiffeomorph_neg_apply`: the diffeomorphism induced by
  `-1 ∈ O(n + 1)` is the antipodal map.
* `TauCeti.LinearMap.eq_of_eqOn_unitSphere`: a linear map is
  determined by its values on the unit sphere, whence
  `LinearIsometryEquiv.unitSphereDiffHom_injective` and
  `TauCeti.orthogonalToDiffSphere_injective`: the inclusion is injective, so `O(n + 1)` is
  realised as a subgroup of `Diff(Sⁿ)`.
* `Continuous.toContMDiffMap_unitSphereDiffeomorph`: the restriction to the unit sphere of a
  continuous family of linear isometry equivalences is continuous in the weak Whitney topology.
* `TauCeti.continuous_orthogonalToDiffSphere`: the reference inclusion `O(n + 1) → Diff(Sⁿ)` is
  continuous, and `TauCeti.isClosedEmbedding_orthogonalToDiffSphere`: it is a closed embedding.
* `TauCeti.continuousOrthogonalToDiffSphere`: the reference inclusion packaged as a continuous
  map.

## Implementation notes

The declarations extending `LinearIsometryEquiv` here and in
`TauCeti.Geometry.Sphere.LinearIsometry` live in the root-level `LinearIsometryEquiv` namespace,
allowing receiver notation. The reference inclusion remains project-owned top-level API in
`TauCeti`; the auxiliary linear-map lemma remains in `TauCeti.LinearMap` as explained in the
generic file.
-/

public section

open Metric Module
open scoped Manifold ContDiff

namespace LinearIsometryEquiv

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)] {m : ℕ∞ω}

/-- The restriction of a linear isometry equivalence to the unit sphere is `C^m`, for every
smoothness exponent `m`. -/
theorem contMDiff_unitSphereEquiv (e : E ≃ₗᵢ[ℝ] F) :
    ContMDiff (𝓡 n) (𝓡 k) m (unitSphereEquiv e) := by
  have h : ContMDiff (𝓡 n) 𝓘(ℝ, F) m fun x : sphere (0 : E) 1 => e (x : E) :=
    (e.toContinuousLinearEquiv : E →L[ℝ] F).contDiff.comp_contMDiff contMDiff_coe_sphere
  refine (h.codRestrict_sphere (n := k) fun x =>
    (map_mem_unitSphere_iff e _).2 x.property).congr fun x => ?_
  exact Subtype.ext (coe_unitSphereEquiv_apply e x)

/-- The differential of the restriction of a linear isometry to the unit spheres, read in the
ambient space through the inclusion of the target sphere, is the linear isometry applied to the
tangent vector read in the ambient space. -/
-- Compute the ambient derivative before exposing its tangent-space identification.
@[simp↓]
theorem mvfderiv_coe_sphere_unitSphereEquiv (e : E ≃ₗᵢ[ℝ] F) (x : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 k) ((↑) : sphere (0 : F) 1 → F) (unitSphereEquiv e x)
        (mfderiv (𝓡 n) (𝓡 k) (unitSphereEquiv e) x v) =
      e (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v) := by
  have hcomp : ((↑) : sphere (0 : F) 1 → F) ∘ unitSphereEquiv e =
      e ∘ ((↑) : sphere (0 : E) 1 → E) :=
    funext fun y ↦ coe_unitSphereEquiv_apply e y
  rw [← mvfderiv_comp_apply x (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
    ((contMDiff_unitSphereEquiv (m := 1) e).mdifferentiableAt one_ne_zero), hcomp,
    mvfderiv_comp_apply x ((e.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
      (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv, e.fderiv]
  simp [mvfderiv]

/-- The diffeomorphism between unit spheres induced by a linear isometry equivalence. -/
def unitSphereDiffeomorph (e : E ≃ₗᵢ[ℝ] F) (m : ℕ∞ω) :
    sphere (0 : E) 1 ≃ₘ^m⟮𝓡 n, 𝓡 k⟯ sphere (0 : F) 1 where
  toEquiv := unitSphereEquiv e
  contMDiff_toFun := contMDiff_unitSphereEquiv e
  contMDiff_invFun := by
    simpa only [unitSphereEquiv_symm] using
      (contMDiff_unitSphereEquiv (n := k) (k := n) e.symm)

@[simp]
theorem coe_unitSphereDiffeomorph_apply (e : E ≃ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) :
    ((unitSphereDiffeomorph (n := n) (k := k) e m x : sphere (0 : F) 1) : F) = e x :=
  coe_unitSphereEquiv_apply e x

@[simp]
theorem unitSphereDiffeomorph_toEquiv (e : E ≃ₗᵢ[ℝ] F) :
    (unitSphereDiffeomorph (n := n) (k := k) e m).toEquiv = unitSphereEquiv e :=
  (rfl)

end InnerProduct

end LinearIsometryEquiv

