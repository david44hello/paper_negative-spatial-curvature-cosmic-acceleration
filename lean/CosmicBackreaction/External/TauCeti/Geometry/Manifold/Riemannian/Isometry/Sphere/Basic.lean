/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Giada Franz
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Diffeomorphism.Sphere
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Riemannian isometries of the round sphere

A linear isometry `e : E ≃ₗᵢ[ℝ] F` restricts to a diffeomorphism between the unit spheres, and
since the round metric is induced by the inclusion into the ambient space, whose differential `e`
intertwines, this restriction is a Riemannian isometry for the round metrics. For `F = E` this gives
an injective homomorphism from the linear isometry group `O(E)` to the isometry group of the round
sphere.

The linear isometries already act transitively on the unit sphere
(`LinearIsometryEquiv.isPretransitive_unitSphere`), so the round sphere is a homogeneous Riemannian
manifold. With `E = EuclideanSpace ℝ (Fin 4)` this is the spherical model geometry
`(S³, Isom(S³))`, one of Thurston's eight three-dimensional geometries.

## Main definitions

* `LinearIsometryEquiv.unitSphereRiemannianIsometry`: the restriction of a linear isometry to the
  unit spheres, as a Riemannian isometry for the round metrics.
* `LinearIsometryEquiv.unitSphereIsomHom`: the injective homomorphism `O(E) →* Isom(S(E))`.

## Main statements

* `LinearIsometryEquiv.isLocalRiemannianIsometry_unitSphereEquiv`: the restriction is a local
  Riemannian isometry, the form taken by the gradient-flow symmetry arguments.
* `LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv`: the differential of the restriction
  to the spheres, read in the ambient space, is the linear isometry itself. Use
  `LinearIsometryEquiv.coe_unitSphereRiemannianIsometry` to apply it to the Riemannian isometry.
* `LinearIsometryEquiv.unitSphereIsomHom_injective`: the homomorphism `O(E) →* Isom(S(E))` is
  injective.
* `TauCeti.Sphere.inner_mfderiv_intUnits_smul`: the integer units act by the identity and
  antipodal maps, preserving the round tangent inner product.
* `TauCeti.isPretransitive_isom_sphere`: the isometry group of the round sphere acts transitively
  on it.
* `TauCeti.exists_linearIsometryEquiv_unitSphereEquiv_apply_eq_self_and_mfderiv_eq`: equal-norm
  tangent vectors at the same point are related by the differential of a sphere restriction fixing
  that point.

The tangent-vector transitivity of the point stabilizer is adapted from Giada Franz's local
formalization.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapters 2
  and 3 (the round sphere as a homogeneous Riemannian manifold, with isometries from `O(n + 1)`).
* W. P. Thurston, *Three-Dimensional Geometry and Topology, Vol. 1*, Princeton (1997), §3.8
  (the eight model geometries).
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace LinearIsometryEquiv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n k : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = k + 1)]

/-- The restriction of a linear isometry to the unit spheres is a Riemannian isometry for the round
metrics. -/
def unitSphereRiemannianIsometry (e : E ≃ₗᵢ[ℝ] F) :
    TauCeti.RiemannianIsometry (𝓡 n) (𝓡 k) (sphere (0 : E) 1) (sphere (0 : F) 1) where
  toDiffeomorph := unitSphereDiffeomorph (n := n) (k := k) e ∞
  inner_mfderiv' x v w := by
    have hcoe : ⇑(unitSphereDiffeomorph (n := n) (k := k) e ∞) = unitSphereEquiv e := by
      rw [← Diffeomorph.coe_toEquiv, unitSphereDiffeomorph_toEquiv]
    rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere, hcoe]
    exact (congrArg₂ (inner ℝ) (mvfderiv_coe_sphere_unitSphereEquiv (k := k) e x v)
      (mvfderiv_coe_sphere_unitSphereEquiv (k := k) e x w)).trans (e.inner_map_map _ _)

/-- The isometry sends a point of the sphere to its image under the linear isometry. -/
@[simp]
theorem coe_unitSphereRiemannianIsometry_apply (e : E ≃ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) :
    ((unitSphereRiemannianIsometry (n := n) (k := k) e x : sphere (0 : F) 1) : F) = e x :=
  coe_unitSphereDiffeomorph_apply e x

/-- The isometry induced by `e` has the underlying function `unitSphereEquiv e`. This is not a
simp lemma: the simp normal form of `unitSphereRiemannianIsometry e x` for `F = E` is `e • x`
(`unitSphereRiemannianIsometry_apply`). -/
theorem coe_unitSphereRiemannianIsometry (e : E ≃ₗᵢ[ℝ] F) :
    ⇑(unitSphereRiemannianIsometry (n := n) (k := k) e) = unitSphereEquiv e :=
  funext fun x ↦ Subtype.ext (by simp)

/-- For `F = E`, the isometry induced by `e` acts on the sphere as `e` does. -/
@[simp]
theorem unitSphereRiemannianIsometry_apply (e : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) :
    unitSphereRiemannianIsometry (n := n) (k := n) e x = e • x :=
  Subtype.ext (by simp)

/-- The homomorphism from the linear isometry group `O(E)` to the isometry group of the round unit
sphere of `E`, restricting a linear isometry to the sphere. -/
def unitSphereIsomHom : (E ≃ₗᵢ[ℝ] E) →* TauCeti.Isom (𝓡 n) (sphere (0 : E) 1) where
  toFun := unitSphereRiemannianIsometry
  map_one' := TauCeti.RiemannianIsometry.ext fun x ↦ Subtype.ext (by simp)
  map_mul' _ _ := TauCeti.RiemannianIsometry.ext fun x ↦ Subtype.ext (by simp)

/-- The homomorphism `O(E) →* Isom(S(E))` sends `e` to its restriction to the sphere. -/
@[simp]
theorem unitSphereIsomHom_apply (e : E ≃ₗᵢ[ℝ] E) :
    unitSphereIsomHom (n := n) e = unitSphereRiemannianIsometry e :=
  (rfl)

end LinearIsometryEquiv

