/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.ContinuousMap.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Calculus on spaces of continuous maps

This file develops bounded pointwise operations and integration operators on continuous paths
for constructing and differentiating Picard residuals.

## Main results

* `ContinuousMap.applyContinuousLinearMap`: pointwise application of a continuous family of
  continuous linear maps, as a bounded bilinear operator.
* `ContinuousMap.smulContinuousLinearMap`: pointwise multiplication by a continuous scalar
  function, as a bounded bilinear operator.
* `ContinuousMap.intervalIntegralOperator` and `ContinuousMap.unitIntervalIntegral`: the Volterra
  integral operator on continuous paths over a compact real interval and over the unit interval.
* `ContinuousMap.hasFDerivAt_of_apply`: pointwise differentiation of a parameter family in
  the uniform norm, given continuity of its derivative family in that norm.
* `ContinuousMap.hasDerivAt_apply`: conversely, a parameter family differentiable in the uniform
  norm is differentiable at every point, and continuous
  (`ContinuousMap.continuous_of_forall_hasDerivAt`).
-/

public section

open scoped ContinuousMap ContDiff

noncomputable section

universe u v

namespace ContinuousMap

section Apply

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise application of a continuous family of continuous linear maps between seminormed
spaces to a continuous map, as a bounded bilinear operator. -/
def applyContinuousLinearMap :
    C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) := by
  let L : C(K, E →L[𝕜] F) →ₗ[𝕜] C(K, E) →ₗ[𝕜] C(K, F) :=
    { toFun := fun A =>
        { toFun := fun f => ⟨fun x => A x (f x), by fun_prop⟩
          map_add' := fun _ _ => by ext x; simp
          map_smul' := fun _ _ => by ext x; simp }
      map_add' := fun _ _ => by ext f x; simp
      map_smul' := fun _ _ => by ext f x; simp }
  exact LinearMap.mkContinuous₂ (𝕜 := 𝕜) (𝕜₂ := 𝕜) (𝕜₃ := 𝕜)
    (σ₁₃ := RingHom.id 𝕜) (σ₂₃ := RingHom.id 𝕜) L 1 fun
      (A : C(K, E →L[𝕜] F)) (f : C(K, E)) => by
      rw [one_mul]
      apply (norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg f))).2
      intro x
      exact (ContinuousLinearMap.le_opNorm (A x) (f x)).trans <|
        mul_le_mul (norm_coe_le_norm A x) (norm_coe_le_norm f x)
          (norm_nonneg _) (norm_nonneg _)

/-- Evaluating `applyContinuousLinearMap A f` at `x` applies `A x` to `f x`. -/
@[simp]
theorem applyContinuousLinearMap_apply (A : C(K, E →L[𝕜] F)) (f : C(K, E)) (x : K) :
    applyContinuousLinearMap A f x = A x (f x) := by
  simp [applyContinuousLinearMap]

end Apply

section IntervalIntegral

open MeasureTheory

section Extension

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant extension from a compact interval, bundled as a continuous linear map. -/
private def intervalExtension (a b : ℝ) [Fact (a ≤ b)] :
    C(Set.Icc a b, E) →L[ℝ] C(ℝ, E) :=
  (projIccCM (α := ℝ) (a := a) (b := b)).compCLM ℝ E

end Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primitive of a continuous path on a compact real interval, using constant extension before
integration. -/
private def intervalPrimitive (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) : C(Set.Icc a b, E) :=
  ⟨fun t ↦ ∫ s in a..t, intervalExtension a b f s,
    (intervalIntegral.continuous_primitive
      (fun x y ↦ (intervalExtension a b f).continuous.intervalIntegrable x y) a).comp
        continuous_subtype_val⟩

private theorem intervalPrimitive_apply (a b : ℝ) [Fact (a ≤ b)]
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalPrimitive a b f t = ∫ s in a..t, intervalExtension a b f s := rfl

/-- Volterra integration as a continuous linear operator on continuous paths over an arbitrary
compact real interval. The input is extended constantly outside the interval before integration. -/
def intervalIntegralOperator (a b : ℝ) (hab : a ≤ b) :
    C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  let L : C(Set.Icc a b, E) →ₗ[ℝ] C(Set.Icc a b, E) :=
    { toFun := intervalPrimitive a b
      map_add' := fun f g ↦ by
        ext t
        rw [intervalPrimitive_apply, add_apply, intervalPrimitive_apply,
          intervalPrimitive_apply, map_add]
        exact intervalIntegral.integral_add
          ((intervalExtension a b f).continuous.intervalIntegrable _ _)
          ((intervalExtension a b g).continuous.intervalIntegrable _ _)
      map_smul' := fun c f ↦ by
        ext t
        rw [intervalPrimitive_apply, smul_apply, intervalPrimitive_apply, map_smul]
        simpa only [smul_apply, RingHom.id_apply] using
          intervalIntegral.integral_smul c (intervalExtension a b f) }
  have L_apply (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
      L f t = intervalPrimitive a b f t := rfl
  exact LinearMap.mkContinuous L (b - a) fun f ↦ by
    apply (norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg f))).2
    intro t
    rw [L_apply, intervalPrimitive_apply]
    calc
      ‖∫ s in a..(t : ℝ), intervalExtension a b f s‖ ≤ ‖f‖ * |(t : ℝ) - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
          norm_coe_le_norm f (projIccCM s)
      _ ≤ (b - a) * ‖f‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) (norm_nonneg f)

/-- Evaluating the Volterra operator at `t` integrates the input's constant extension from the left
endpoint to `t`. -/
@[simp]
theorem intervalIntegralOperator_apply (a b : ℝ) (hab : a ≤ b)
    (f : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    intervalIntegralOperator a b hab f t =
      ∫ s in a..t, f (Set.projIcc a b hab s) := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  rw [intervalIntegralOperator, LinearMap.mkContinuous_apply]
  simpa [intervalExtension, projIccCM] using intervalPrimitive_apply a b f t

/-- Volterra integration on the unit interval, obtained from the general compact-interval
operator. -/
def unitIntervalIntegral :
    C(Set.Icc (0 : ℝ) 1, E) →L[ℝ] C(Set.Icc (0 : ℝ) 1, E) :=
  intervalIntegralOperator 0 1 zero_le_one

/-- Evaluating the Volterra operator at `t` integrates the input's constant extension from zero
to `t`. -/
@[simp]
theorem unitIntervalIntegral_apply (f : C(Set.Icc (0 : ℝ) 1, E))
    (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalIntegral f t =
      ∫ s in (0 : ℝ)..t, f (Set.projIcc 0 1 zero_le_one s) := by
  simpa only [unitIntervalIntegral] using intervalIntegralOperator_apply 0 1 zero_le_one f t

end IntervalIntegral

end ContinuousMap
