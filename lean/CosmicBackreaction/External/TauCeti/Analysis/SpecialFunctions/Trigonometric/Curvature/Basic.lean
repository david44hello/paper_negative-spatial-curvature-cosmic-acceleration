/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Slope
import CosmicBackreaction.External.TauCeti.Analysis.ODE.Wronskian

/-!
# The sine and cosine of a constant-curvature model

`TauCeti.curvatureSine κ` and `TauCeti.curvatureCosine κ` are the fundamental solutions of
`y'' + κ y = 0`, with initial data `(0, 1)` and `(1, 0)`, respectively. They give the radial
Jacobi coefficients in the constant-curvature models, including the flat model. The sine is
positive at positive times before the first spherical zero `π / √κ`, and at every positive time
in nonpositive curvature, where it vanishes only at the origin; the cosine is positive before the
spherical half-radius. Near the origin the sine has unit first-order scale,
`curvatureSine κ t / t → 1`. Rescaling time by `c` rescales the curvature parameter by `c⁻²`:
`curvatureSine (κ / c ^ 2) (c * t) = c * curvatureSine κ t`.

The parameter is the coefficient in the scalar ODE; for a geodesic of speed `c` in curvature
`κ`, use the parameter `κ * c ^ 2`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Chapter 10.
-/

public section

noncomputable section

namespace TauCeti

open Filter Real
open scoped ContDiff Topology

/-- The solution of `y'' + κ y = 0` with `y(0) = 0` and `y'(0) = 1`. -/
def curvatureSine (κ t : ℝ) : ℝ :=
  if 0 < κ then sin (√κ * t) / √κ
  else if κ = 0 then t else sinh (√(-κ) * t) / √(-κ)

/-- The solution of `y'' + κ y = 0` with `y(0) = 1` and `y'(0) = 0`. -/
def curvatureCosine (κ t : ℝ) : ℝ :=
  if 0 < κ then cos (√κ * t)
  else if κ = 0 then 1 else cosh (√(-κ) * t)

/-- In positive curvature the model sine is a rescaled sine. -/
theorem curvatureSine_of_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    curvatureSine κ t = sin (√κ * t) / √κ := by
  simp [curvatureSine, hκ]

@[simp] theorem curvatureSine_zero_left (t : ℝ) : curvatureSine 0 t = t := by
  simp [curvatureSine]

/-- In negative curvature the model sine is a rescaled hyperbolic sine. -/
theorem curvatureSine_of_neg {κ : ℝ} (hκ : κ < 0) (t : ℝ) :
    curvatureSine κ t = sinh (√(-κ) * t) / √(-κ) := by
  simp [curvatureSine, hκ.not_gt, hκ.ne]

@[simp] theorem curvatureSine_zero_right (κ : ℝ) : curvatureSine κ 0 = 0 := by
  simp [curvatureSine]

@[simp] theorem curvatureCosine_zero_right (κ : ℝ) : curvatureCosine κ 0 = 1 := by
  simp [curvatureCosine]

/-- The derivative of the model sine is the model cosine, for every curvature parameter. -/
theorem hasDerivAt_curvatureSine (κ t : ℝ) :
    HasDerivAt (curvatureSine κ) (curvatureCosine κ t) t := by
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · unfold curvatureSine curvatureCosine
    simp only [ite_eq_left hκ]
    convert (((hasDerivAt_id' t).const_mul (√κ)).sin.div_const (√κ)) using 1
    simp [(sqrt_pos.2 hκ).ne']
  · unfold curvatureSine curvatureCosine
    simpa using hasDerivAt_id' t
  · unfold curvatureSine curvatureCosine
    simp only [ite_eq_right hκ.not_gt, ite_eq_right hκ.ne]
    convert (((hasDerivAt_id' t).const_mul (√(-κ))).sinh.div_const (√(-κ))) using 1
    simp [(sqrt_pos.2 (neg_pos.2 hκ)).ne']

/-- The derivative of the model cosine is `-κ` times the model sine. -/
theorem hasDerivAt_curvatureCosine (κ t : ℝ) :
    HasDerivAt (curvatureCosine κ) (-κ * curvatureSine κ t) t := by
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · unfold curvatureSine curvatureCosine
    simp only [ite_eq_left hκ]
    refine (((hasDerivAt_id' t).const_mul (√κ)).cos).congr_deriv ?_
    have hsq := sq_sqrt hκ.le
    simp only [mul_one]
    field_simp [(sqrt_pos.2 hκ).ne']
    rw [hsq]
    ring
  · unfold curvatureSine curvatureCosine
    simpa using hasDerivAt_const t (1 : ℝ)
  · unfold curvatureSine curvatureCosine
    simp only [ite_eq_right hκ.not_gt, ite_eq_right hκ.ne]
    refine (((hasDerivAt_id' t).const_mul (√(-κ))).cosh).congr_deriv ?_
    have hsq := sq_sqrt (neg_nonneg.2 hκ.le)
    simp only [mul_one]
    field_simp [(sqrt_pos.2 (neg_pos.2 hκ)).ne']
    rw [hsq]
    ring

/-- The model sine is positive before the first positive spherical zero. -/
theorem curvatureSine_pos {κ t : ℝ} (ht : 0 < t)
    (hbound : 0 < κ → t < π / √κ) : 0 < curvatureSine κ t := by
  rcases lt_trichotomy 0 κ with hκ | rfl | hκ
  · rw [curvatureSine_of_pos hκ]
    exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos (sqrt_pos.2 hκ) ht)
      ((lt_div_iff₀' (sqrt_pos.2 hκ)).1 (hbound hκ))) (sqrt_pos.2 hκ)
  · simpa using ht
  · rw [curvatureSine_of_neg hκ]
    exact div_pos (sinh_pos_iff.2 (mul_pos (sqrt_pos.2 (neg_pos.2 hκ)) ht))
      (sqrt_pos.2 (neg_pos.2 hκ))

end TauCeti
