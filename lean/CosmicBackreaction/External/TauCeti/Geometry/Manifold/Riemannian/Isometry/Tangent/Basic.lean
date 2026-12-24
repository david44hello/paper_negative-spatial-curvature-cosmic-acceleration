/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Tangent maps of Riemannian isometries

The differential of a smooth Riemannian isometry at each point is a linear isometric equivalence
of tangent spaces. Its inverse is the differential of the inverse Riemannian isometry. Together
with the tangent-bundle diffeomorphism `Diffeomorph.tangent`, this is the tangent-level transport
used for initial velocities and velocity lifts of curves.

## Main definitions and results

* `TauCeti.RiemannianIsometry.mfderivToLinearIsometryEquiv`: the differential as a linear
  isometric equivalence between tangent spaces.
* `TauCeti.RiemannianIsometry.mfderivToLinearIsometryEquiv_symm_apply`: the inverse equivalence is
  the differential of the inverse isometry.
* `TauCeti.RiemannianIsometry.mfderivToLinearIsometryEquiv_refl_apply`,
  `TauCeti.RiemannianIsometry.mfderivToLinearIsometryEquiv_trans_apply`: the differential of the
  identity is the identity, and the chain rule for a composite of isometries.
* `TauCeti.RiemannianIsometry.continuousAt_inCoordinates_mfderivToLinearIsometryEquiv`: the
  differentials are continuous in tangent coordinates.
* `TauCeti.RiemannianIsometry.toDiffeomorph_tangent_apply`: the tangent-bundle lift has this
  fibrewise linear-isometry equivalence as its fibre map.
* `TauCeti.RiemannianIsometry.mfderiv_image_ball`: the differential maps each ball of `T_x M` onto
  the ball of the same radius about the image of its centre.
* `TauCeti.mfderiv_smul_image_ball`, `TauCeti.mfderiv_smul_image_ball_of_smul_eq`: the same for the
  action of a group element whose differential preserves the metric; at a fixed point `x` of the
  element, every ball about the origin of `T_x M` is invariant.
-/

public section

open Bundle Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.RiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The differential of a smooth Riemannian isometry at a point, as a linear isometric
equivalence of tangent spaces. Its underlying linear equivalence is Mathlib's
`Diffeomorph.mfderivToContinuousLinearEquiv`, bundled isometrically with Mathlib's
`LinearEquiv.isometryOfInner`. -/
def mfderivToLinearIsometryEquiv (Φ : RiemannianIsometry I J M N) (x : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace J (Φ x) :=
  LinearEquiv.isometryOfInner
    (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    fun v w ↦ by
      have he : (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x :
          TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) =
          mfderiv I J Φ.toDiffeomorph x :=
        Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ.toDiffeomorph (by simp)
      exact (congrArg₂ (inner ℝ) (DFunLike.congr_fun he v) (DFunLike.congr_fun he w)).trans
        (Φ.inner_mfderiv x v w)

/-- The underlying function of `mfderivToLinearIsometryEquiv` is the manifold differential. -/
@[simp]
theorem coe_mfderivToLinearIsometryEquiv (Φ : RiemannianIsometry I J M N) (x : M) :
    ⇑(Φ.mfderivToLinearIsometryEquiv x) = fun v ↦ mfderiv I J Φ x v := by
  ext v
  exact DFunLike.congr_fun
    (Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ.toDiffeomorph (by simp)) v

/-- Applying `mfderivToLinearIsometryEquiv` is the same as applying the manifold differential. -/
@[simp]
theorem mfderivToLinearIsometryEquiv_apply (Φ : RiemannianIsometry I J M N) (x : M)
    (v : TangentSpace I x) :
    Φ.mfderivToLinearIsometryEquiv x v = mfderiv I J Φ x v :=
  congrFun (coe_mfderivToLinearIsometryEquiv Φ x) v

end TauCeti.RiemannianIsometry

end
