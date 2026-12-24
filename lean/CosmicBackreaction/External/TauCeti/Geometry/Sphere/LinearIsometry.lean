/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Sphere.LinearIsometry. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Linear isometries of the unit sphere

A linear isometry equivalence preserves norms, so it restricts to an equivalence of unit spheres.
This file develops that restriction independently of the manifold structure on spheres.

## Main definitions

* `LinearIsometry.unitSphereMap`: the map of unit spheres obtained by restricting a linear
  isometry.
* `LinearIsometryEquiv.unitSphereEquiv`: the equivalence of unit spheres obtained by
  restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereIsometryEquiv`: the isometry equivalence of unit spheres
  obtained by restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul`: the isometry equivalence of unit
  spheres is the action of the isometry.
* `LinearIsometryEquiv.instMulActionUnitSphere`: the action of the linear isometry group of `E`
  on the unit sphere of `E`, which is by isometries.
* `LinearIsometryEquiv.isPretransitive_unitSphere`: for an inner product space over `ℝ` or `ℂ`
  this action is transitive.
* `LinearIsometryEquiv.instSMulCommClassUnitSphere`: over a normed field `𝕜`, this action commutes
  with the action of the unit scalars of `𝕜` on the unit sphere.

## Main results

* `LinearIsometry.isometry_unitSphereMap`, `LinearIsometry.isEmbedding_unitSphereMap`: the
  restriction of a linear isometry is an isometry, hence (for a normed source) a topological
  embedding.
* `LinearIsometry.exists_unitSphereMap_eq_of_inner_eq_zero`: a linear isometry from an
  `n`-dimensional space into a hyperplane `u^⊥` of an `(n + 1)`-dimensional space maps the unit
  sphere onto the unit vectors orthogonal to `u`.
* `LinearIsometryEquiv.isometry_unitSphereEquiv`: the restriction is an isometry.
* `TauCeti.LinearMap.eq_of_eqOn_unitSphere`: a real linear map is determined by its
  values on the unit sphere.
* `TauCeti.Sphere.exists_homeomorph_apply_eq`: a homeomorphism of the unit sphere of a real
  inner product space moves any point to any other.

## Implementation notes

The declarations extending `LinearIsometry` and `LinearIsometryEquiv` live in the root-level
`LinearIsometry` and `LinearIsometryEquiv` namespaces, so receiver notation elaborates. The
separate linear-map lemma remains in `TauCeti.LinearMap`; it has no explicit `LinearMap` receiver
for dot notation. Likewise the homogeneity of the sphere, whose explicit arguments are points of
the sphere, lives in `TauCeti.Sphere`.
-/

public section

open Metric Module

namespace LinearIsometryEquiv

section Seminormed

variable {R E F G : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module R E] [Module R F] [Module R G]

/-- A linear isometry equivalence preserves the unit sphere: it maps unit vectors to unit vectors,
and nothing else to unit vectors. -/
theorem map_mem_unitSphere_iff (e : E ≃ₗᵢ[R] F) (x : E) :
    e x ∈ sphere (0 : F) 1 ↔ x ∈ sphere (0 : E) 1 := by
  simp

/-- A linear isometry equivalence restricts to an equivalence of the corresponding unit spheres. -/
def unitSphereEquiv (e : E ≃ₗᵢ[R] F) : sphere (0 : E) 1 ≃ sphere (0 : F) 1 :=
  e.toEquiv.subtypeEquiv fun x => (map_mem_unitSphere_iff e x).symm

@[simp]
theorem coe_unitSphereEquiv_apply (e : E ≃ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    (unitSphereEquiv e x : F) = e x :=
  (rfl)

@[simp]
theorem unitSphereEquiv_symm (e : E ≃ₗᵢ[R] F) : (unitSphereEquiv e).symm = unitSphereEquiv e.symm :=
  (rfl)

/-- A linear isometry equivalence of `E` acts on the unit sphere of `E` by restriction. -/
instance instSMulUnitSphere : SMul (E ≃ₗᵢ[R] E) (sphere (0 : E) 1) :=
  ⟨fun e => unitSphereEquiv e⟩

@[simp]
theorem coe_smul_unitSphere (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) 1) :
    ((e • x : sphere (0 : E) 1) : E) = e x :=
  coe_unitSphereEquiv_apply e x

/-- The group of linear isometry equivalences of `E` acts on the unit sphere of `E` by
restriction. -/
instance instMulActionUnitSphere : MulAction (E ≃ₗᵢ[R] E) (sphere (0 : E) 1) where
  one_smul x := Subtype.ext (by simp)
  mul_smul e e' x := Subtype.ext (by simp)

end Seminormed

end LinearIsometryEquiv

