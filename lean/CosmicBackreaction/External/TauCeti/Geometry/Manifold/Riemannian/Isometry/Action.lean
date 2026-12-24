/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Isometry.Action. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The action of the isometry group

The isometry group `Isom(M)` of a Riemannian manifold acts on `M` by evaluation: `Φ • x = Φ x`.
This file records that action, its faithfulness and the regularity of each element's action,
mirroring the action of the self-diffeomorphism group in `TauCeti.Geometry.Diffeomorphism.Action`.

A Riemannian manifold is *homogeneous* when its isometry group acts transitively, which is
`MulAction.IsPretransitive (Isom I M) M` for the action recorded here. The model spaces of
Thurston's eight three-dimensional geometries are homogeneous in this sense, and the model geometry
is the pair `(X, Isom(X))`.

Conversely, each element of a group acting on `M` by a smooth map preserving the metric is an
element of `Isom(M)`, and a group acting by such maps maps homomorphically to `Isom(M)`. The
tangent representation of the stabilizer of a point acts by linear isometries whenever the
differentials at that point preserve the metric.

## Main definitions

* `TauCeti.RiemannianIsometry.applyMulAction`: the action of `Isom I M` on `M` by evaluation.
* `TauCeti.RiemannianIsometry.applyFaithfulSMul`: the action is faithful.
* `TauCeti.RiemannianIsometry.applyContinuousConstSMul` and
  `TauCeti.RiemannianIsometry.applyContMDiffConstSMul`: each isometry acts by a smooth
  homeomorphism, so `Isom(M)` generates a structure groupoid on `M` and `(Isom M, M)`-manifolds are
  smooth manifolds.
* `TauCeti.RiemannianIsometry.constSMulHom`: a group acting by smooth maps preserving the metric,
  as a homomorphism to the isometry group.

## Main results

* `TauCeti.RiemannianIsometry.constSMul_inv`: the isometry
  `TauCeti.RiemannianIsometry.constSMul` given by an inverse is the inverse isometry.
* `TauCeti.inner_tangentRepresentation_apply`: inner products of vectors moved by the tangent
  representation of the stabilizer of a point are those of their images under the differentials.
* `TauCeti.inner_mfderiv_smul_of_smul_eq`: at a fixed point, a differential preserving the metric
  preserves the inner product of the tangent space at that point.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, Chapter 2
  (isometries and homogeneous Riemannian manifolds).
* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983) 401–487
  (model geometries as homogeneous spaces of their isometry groups).
-/

public section

open Bundle Manifold MulAction
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.RiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The isometry group acts on `M` by evaluation. -/
instance applyMulAction : MulAction (Isom I M) M where
  smul Φ x := Φ x
  one_smul := one_apply
  mul_smul := mul_apply

end TauCeti.RiemannianIsometry

end
