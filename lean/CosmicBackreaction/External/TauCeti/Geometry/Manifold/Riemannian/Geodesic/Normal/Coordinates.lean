/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates. Shortened: declarations that are not needed here are left out.
module

public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Constant
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface

/-!
# Normal coordinates

Let `U` be a normal domain at a point `p` of a Riemannian manifold `M`.  The Riemannian logarithm
`log_p` identifies the normal neighbourhood `exp_p '' U` with the open subset `U` of the vector
space `T_p M`: these are *normal coordinates* centred at `p`, read without choosing a basis of
`T_p M`.  For `w ∈ T_p M`, the *normal coordinate field* `X_w` is the pullback by `log_p` of the
constant vector field `w`, so that at `exp_p v` it is `d(exp_p)_v w`.  Choosing a basis
`(e_i)` of `T_p M`, the fields `X_{e_i}` are the coordinate vector fields `∂_i` of the associated
normal coordinate chart.

The fields `X_w` depend linearly on `w`, are smooth on the normal neighbourhood, and take the
value `w` at the centre `p`.  Their characteristic property is that they are parallel at `p`:
`∇ X_w = 0` at `p` for the Levi-Civita connection.  In a basis, this is the classical statement
that **the Christoffel symbols of normal coordinates vanish at the centre**.  Two facts combine:

* the radial geodesic `t ↦ exp_p (t • w)` has velocity `X_w`, so `∇_w X_w = 0` at `p`;
* the parameter curves of the surface `(s, t) ↦ exp_p (s • w₁ + t • w₂)` have velocities `X_{w₁}`
  and `X_{w₂}`, so the symmetry lemma for the torsion-free Levi-Civita connection gives
  `∇_{w₁} X_{w₂} = ∇_{w₂} X_{w₁}` at `p`.

A symmetric bilinear form vanishing on the diagonal is zero.  By metric compatibility, the first
derivatives of the metric coefficients `⟪X_{w₁}, X_{w₂}⟫` vanish at `p` as well.

## Main definitions and results

* `TauCeti.Manifold.normalCoordinateField`: the normal coordinate field `X_w`.
* `TauCeti.Manifold.normalCoordinateField_add` and
  `TauCeti.Manifold.normalCoordinateField_smul`: `X_w` is linear in `w`.
* `TauCeti.Manifold.IsNormalDomain.normalCoordinateField_riemannianExp`: at `exp_p v`, the field
  `X_w` is `d(exp_p)_v w`.
* `TauCeti.Manifold.IsNormalDomain.normalCoordinateField_self`: at the centre, `X_w` is `w`.
* `TauCeti.Manifold.IsNormalDomain.contMDiffOn_normalCoordinateField`: `X_w` is smooth on the
  normal neighbourhood.
* `TauCeti.Manifold.IsNormalDomain.curveVelocity_riemannianExp_smul_eq_normalCoordinateField`: the
  radial geodesic in the direction `v` has velocity `X_v`.
* `TauCeti.Manifold.IsNormalDomain.leviCivitaConnection_normalCoordinateField_self`: the normal
  coordinate fields are parallel at the centre.
* `TauCeti.Manifold.IsNormalDomain.mfderiv_inner_normalCoordinateField_self`: the first
  derivatives of the metric coefficients in normal coordinates vanish at the centre.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Prop. 5.24.
-/

public section

open Bundle Manifold Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **normal coordinate field** `X_w` of a tangent vector `w ∈ T_p M`, relative to a set `U`
of tangent vectors at `p`: the pullback by the Riemannian logarithm `log_p` of the constant vector
field `TauCeti.constVectorField w` on `T_p M`.  When `U` is a normal domain, its value at
`exp_p v` for `v ∈ U` is `d(exp_p)_v w`; for a basis `(e_i)` of `T_p M`, the fields `X_{e_i}` are
the coordinate vector fields of the normal coordinates defined by that basis.  Outside the normal
neighbourhood the field carries the junk values of `VectorField.mpullback`. -/
def normalCoordinateField (p : M) (U : Set (TangentSpace I p)) (w : TangentSpace I p) :
    Π q : M, TangentSpace I q :=
  mpullback I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (constVectorField w)

variable {p : M} {U : Set (TangentSpace I p)} {v w w₁ w₂ : TangentSpace I p}

/-- The normal coordinate field of `w` is the pullback of the constant field `w` by the
logarithm. -/
theorem normalCoordinateField_def (p : M) (U : Set (TangentSpace I p)) (w : TangentSpace I p) :
    normalCoordinateField I M p U w =
      mpullback I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (constVectorField w) :=
  (rfl)

/-- The normal coordinate field is additive in the tangent vector. -/
theorem normalCoordinateField_add (w₁ w₂ : TangentSpace I p) :
    normalCoordinateField I M p U (w₁ + w₂) =
      normalCoordinateField I M p U w₁ + normalCoordinateField I M p U w₂ := by
  funext q
  simp [normalCoordinateField_def, mpullback_apply, constVectorField_apply]

/-- The normal coordinate field is homogeneous in the tangent vector. -/
theorem normalCoordinateField_smul (c : ℝ) (w : TangentSpace I p) :
    normalCoordinateField I M p U (c • w) = c • normalCoordinateField I M p U w := by
  funext q
  simp [normalCoordinateField_def, mpullback_apply, constVectorField_apply]

variable [I.Boundaryless] [T2Space M]

namespace IsNormalDomain

omit [I.Boundaryless] [T2Space M] in
/-- **The normal coordinate field at `exp_p v`** is the differential of the exponential map at `v`
applied to `w`. -/
@[simp] theorem normalCoordinateField_riemannianExp (h : IsNormalDomain I M p U) (hv : v ∈ U)
    (w : TangentSpace I p) :
    normalCoordinateField I M p U w (riemannianExp I M p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w := by
  rw [normalCoordinateField_def, mpullback_apply, constVectorField_apply]
  -- `fromTangentSpace` is the identity of `T_p M`, so the inverse of `d(log_p)` evaluated at the
  -- constant field is `d(exp_p)_v w`
  exact DFunLike.congr_fun (ContinuousLinearMap.inverse_eq
    (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv)
    (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv)) _

omit [I.Boundaryless] [T2Space M] in
/-- Normal coordinate fields associated to independent tangent vectors remain linearly independent
on the normal neighbourhood. -/
theorem linearIndependent_normalCoordinateField (h : IsNormalDomain I M p U)
    {ι : Type*} {v : ι → TangentSpace I p} (hv : LinearIndependent ℝ v)
    {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    LinearIndependent ℝ (fun i ↦ normalCoordinateField I M p U (v i) q) := by
  obtain ⟨w, hw, rfl⟩ := hq
  simp_rw [h.normalCoordinateField_riemannianExp hw]
  exact hv.map' _ (LinearMap.ker_eq_bot.mpr
    ((h.isLocalDiffeomorphOn ⟨w, hw⟩).isInvertible_mfderiv (by simp)).injective)

/-- **The normal coordinate field at the centre** `p` is the tangent vector it is defined by. -/
@[simp] theorem normalCoordinateField_self (h : IsNormalDomain I M p U) (w : TangentSpace I p) :
    normalCoordinateField I M p U w p = w := by
  have h0 := h.normalCoordinateField_riemannianExp h.zero_mem w
  rwa [mfderiv_riemannianExp_apply_zero, riemannianExp_zero] at h0

omit [I.Boundaryless] [T2Space M] in
/-- **The normal coordinate fields are smooth** on the normal neighbourhood. -/
theorem contMDiffOn_normalCoordinateField (h : IsNormalDomain I M p U) (w : TangentSpace I p) :
    CMDiff[riemannianExp I M p '' U] ∞ (T% (normalCoordinateField I M p U w)) := by
  intro q hq
  exact (ContMDiffAt.mpullback_vectorField_preimage (contMDiff_constVectorField w _)
    (h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq))
    (h.isInvertible_mfderiv_riemannianLog hq) (by simp)).contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] in
/-- **The coordinate lines of normal coordinates.**  The curve `s ↦ exp_p (v + s • w)` has the
normal coordinate field `X_w` as its velocity, as long as it stays in the normal domain. -/
theorem curveVelocity_riemannianExp_add_smul_eq_normalCoordinateField
    (h : IsNormalDomain I M p U) {u : ℝ} (hu : v + u • w ∈ U) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (v + s • w)) u =
      normalCoordinateField I M p U w (riemannianExp I M p (v + u • w)) := by
  have hg : HasDerivAt (fun s : ℝ ↦ v + s • w) w u := by
    simpa using (hasDerivAt_id u).smul_const w |>.const_add v
  rw [h.normalCoordinateField_riemannianExp hu]
  exact ((h.isLocalDiffeomorphOn ⟨_, hu⟩).mdifferentiableAt (by simp)).curveVelocity_comp_mfderiv hg

omit [I.Boundaryless] [T2Space M] in
/-- **Radial geodesics in normal coordinates.**  The radial geodesic `s ↦ exp_p (s • v)` has the
normal coordinate field `X_v` as its velocity, as long as it stays in the normal domain. -/
theorem curveVelocity_riemannianExp_smul_eq_normalCoordinateField
    (h : IsNormalDomain I M p U) {t : ℝ} (ht : t • v ∈ U) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      normalCoordinateField I M p U v (riemannianExp I M p (t • v)) := by
  have h' := h.curveVelocity_riemannianExp_add_smul_eq_normalCoordinateField (v := 0) (w := v)
    (u := t) (by simpa only [zero_add] using ht)
  have hcurve : (fun s : ℝ ↦ riemannianExp I M p (0 + s • v)) =
      fun s : ℝ ↦ riemannianExp I M p (s • v) := by
    funext s
    rw [zero_add]
  rwa [hcurve, zero_add] at h'

open CovariantDerivative

end IsNormalDomain

end TauCeti.Manifold

end
