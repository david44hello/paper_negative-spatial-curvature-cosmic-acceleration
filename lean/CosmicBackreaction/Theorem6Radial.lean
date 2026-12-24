-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Defs

@[expose] public section

/-!
# Theorem 6: regular radial flow in a flat ball has no backreaction
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Radial

/-! ### Points on a ray and on a great circle -/

lemma e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e]

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

lemma norm_smul_e {r : ℝ} (hr : 0 ≤ r) (i : Fin 3) : ‖r • e i‖ = r := by
  rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hr]

lemma smul_e_ne_zero {r : ℝ} (hr : 0 < r) (i : Fin 3) : r • e i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_smul_e hr.le]
  exact hr.ne'

/-- The circle of radius `r` through `r e₀` in the direction `eⱼ`. -/
def circle (r : ℝ) (j : Fin 3) (φ : ℝ) : Coord3 := (r * Real.cos φ) • e 0 + (r * Real.sin φ) • e j

lemma circle_zero (r : ℝ) (j : Fin 3) : circle r j 0 = r • e 0 := by
  simp [circle]

lemma circle_apply_zero (r : ℝ) {j : Fin 3} (hj : j ≠ 0) (φ : ℝ) : circle r j φ 0 = r * Real.cos φ := by
  simp [circle, e_apply, hj.symm]

lemma circle_apply_self (r : ℝ) {j : Fin 3} (hj : j ≠ 0) (φ : ℝ) : circle r j φ j = r * Real.sin φ := by
  simp [circle, e_apply, hj]

lemma norm_circle {r : ℝ} (hr : 0 ≤ r) {j : Fin 3} (hj : j ≠ 0) (φ : ℝ) : ‖circle r j φ‖ = r := by
  have key : ‖circle r j φ‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have trig := Real.sin_sq_add_cos_sq φ
    fin_cases j
    · exact absurd rfl hj
    · simp [circle, e_apply]
      linear_combination r ^ 2 * trig
    · simp [circle, e_apply]
      linear_combination r ^ 2 * trig
  exact (sq_eq_sq₀ (norm_nonneg _) hr).1 key

lemma hasDerivAt_circle (r : ℝ) (j : Fin 3) : HasDerivAt (circle r j) (r • e j) 0 := by
  have hc := ((Real.hasDerivAt_cos 0).const_mul r).smul_const (e 0)
  have hs := ((Real.hasDerivAt_sin 0).const_mul r).smul_const (e j)
  have h := hc.add hs
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, zero_smul, zero_add, mul_one] at h
  exact h

lemma hasDerivAt_ray (r : ℝ) : HasDerivAt (fun x : ℝ ↦ x • e 0) (e 0) r := by
  simpa using (hasDerivAt_id r).smul_const (e 0)

/-- The derivative of a function along the ray is the coordinate derivative `∂₀`. -/
lemma hasDerivAt_along_ray {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ f (x • e 0)) (partialCoord 0 f (r • e 0)) r :=
  ((hf.differentiable (by simp)) (r • e 0)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_ray r)

/-- The derivative of a function along the circle is `r ∂ⱼ`. -/
lemma hasDerivAt_along_circle {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (j : Fin 3) :
    HasDerivAt (fun φ : ℝ ↦ f (circle r j φ)) (r * partialCoord j f (r • e 0)) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f (r • e 0)) (circle r j 0) := by
    rw [circle_zero]
    exact ((hf.differentiable (by simp)) (r • e 0)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 (hasDerivAt_circle r j)
  rw [map_smul, smul_eq_mul] at h
  exact h

/-! ### The radial form of the shear -/

section Shear

variable {R : ℝ} {σ : Coord3 → Mat3} {s : ℝ → ℝ}

/-- On the ray, `σ₀₀ = ⅔ s`. -/
lemma shear_ray
    (hσr : ∀ y, y ≠ 0 → ‖y‖ ≤ R → ∀ i j, σ y i j = s ‖y‖ * (y i * y j / ‖y‖ ^ 2 - if i = j then 1 / 3 else 0))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : 3 / 2 * σ (r • e 0) 0 0 = s r := by
  have hn := norm_smul_e hr.le 0
  rw [hσr _ (smul_e_ne_zero hr 0) (hn.trans_le hrR) 0 0, hn]
  have h0 : (r • e 0) 0 = r := by simp [e_apply]
  rw [h0, ite_eq_left rfl]
  field_simp
  ring

/-- The transverse derivative `∂ⱼσ₀ⱼ = s/r` for `j ≠ 0` at the point `r e₀`. -/
lemma shear_transverse (hσ : ∀ i j, ContDiff ℝ ∞ fun y ↦ σ y i j)
    (hσr : ∀ y, y ≠ 0 → ‖y‖ ≤ R → ∀ i j, σ y i j = s ‖y‖ * (y i * y j / ‖y‖ ^ 2 - if i = j then 1 / 3 else 0))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {j : Fin 3} (hj : j ≠ 0) :
    r * partialCoord j (fun z ↦ σ z 0 j) (r • e 0) = s r := by
  have h1 := hasDerivAt_along_circle (hσ 0 j) r j
  have hval : (fun φ : ℝ ↦ σ (circle r j φ) 0 j) = fun φ ↦ s r * (Real.cos φ * Real.sin φ) := by
    funext φ
    have hn := norm_circle hr.le hj φ
    have hne : circle r j φ ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]
      exact hr.ne'
    rw [hσr _ hne (hn.trans_le hrR) 0 j, hn, circle_apply_zero r hj, circle_apply_self r hj, ite_eq_right hj.symm]
    field_simp
    ring
  have h2 : HasDerivAt (fun φ : ℝ ↦ s r * (Real.cos φ * Real.sin φ)) (s r) 0 := by
    have h := ((Real.hasDerivAt_cos 0).mul (Real.hasDerivAt_sin 0)).const_mul (s r)
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, zero_add, mul_one] at h
    exact h
  rw [hval] at h1
  exact h1.unique h2

/-- `|σ|² = ⅔ s²` away from the origin. -/
lemma shear_sq
    (hσr : ∀ y, y ≠ 0 → ‖y‖ ≤ R → ∀ i j, σ y i j = s ‖y‖ * (y i * y j / ‖y‖ ^ 2 - if i = j then 1 / 3 else 0))
    {y : Coord3} (hy : y ≠ 0) (hyR : ‖y‖ ≤ R) : ∑ i, ∑ j, σ y i j ^ 2 = 2 / 3 * s ‖y‖ ^ 2 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [hσr y hy hyR, Fin.sum_univ_three]
  generalize ‖y‖ = ρ at *
  generalize s ρ = v
  generalize y 0 = a at *
  generalize y 1 = b at *
  generalize y 2 = c at *
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false,zero_ne_one, one_ne_zero, sub_zero]
  have expand : (v * (a * a / ρ ^ 2 - 1 / 3)) ^ 2 + (v * (a * b / ρ ^ 2)) ^ 2 + (v * (a * c / ρ ^ 2)) ^ 2 +
      ((v * (b * a / ρ ^ 2)) ^ 2 + (v * (b * b / ρ ^ 2 - 1 / 3)) ^ 2 + (v * (b * c / ρ ^ 2)) ^ 2) +
      ((v * (c * a / ρ ^ 2)) ^ 2 + (v * (c * b / ρ ^ 2)) ^ 2 + (v * (c * c / ρ ^ 2 - 1 / 3)) ^ 2) =
      v ^ 2 * (((a ^ 2 + b ^ 2 + c ^ 2) / ρ ^ 2) ^ 2 - 2 / 3 * ((a ^ 2 + b ^ 2 + c ^ 2) / ρ ^ 2) + 1 / 3) := by
    ring
  rw [expand, hsum, div_self (pow_ne_zero 2 hn)]
  ring

end Shear

/-! ### Means of radial functions over a ball -/

/-- The integral of a radial function over the ball. -/
lemma integral_ball_radial {R : ℝ} (hR : 0 < R) {u : Coord3 → ℝ} {f : ℝ → ℝ}
    (huf : ∀ y, y ≠ 0 → ‖y‖ ≤ R → u y = f ‖y‖) :
    ∫ y in Metric.ball (0 : Coord3) R, u y =
      3 * (volume.real (Metric.ball (0 : Coord3) 1) * ∫ r in (0 : ℝ)..R, r ^ 2 * f r) := by
  have hdim : Module.finrank ℝ Coord3 = 3 := by simp
  have h1 : ∫ y in Metric.ball (0 : Coord3) R, u y = ∫ y : Coord3, (Iio R).indicator f ‖y‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ y : Coord3, y ≠ 0 := by
      simp [ae_iff]
    filter_upwards [hae] with y hy
    by_cases hyR : ‖y‖ < R
    · rw [indicator_of_mem (by simpa using hyR), indicator_of_mem (by simpa using hyR), huf y hy hyR.le]
    · rw [indicator_of_notMem (by simpa using hyR), indicator_of_notMem (by simpa using hyR)]
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ 2 * (Iio R).indicator f r = ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
    have hmul : (fun r : ℝ ↦ r ^ 2 * (Iio R).indicator f r) = (Iio R).indicator fun r ↦ r ^ 2 * f r := by
      funext r
      by_cases hr : r ∈ Iio R
      · rw [indicator_of_mem hr, indicator_of_mem hr]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
    rw [hmul, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo]
  rw [h1, integral_fun_norm_addHaar volume, hdim]
  simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h2]

/-- The mean of a radial function over the ball is `(3/R³) ∫₀ᴿ r² f(r) dr`. -/
lemma mean_ball_radial {R : ℝ} (hR : 0 < R) {u : Coord3 → ℝ} {f : ℝ → ℝ}
    (huf : ∀ y, y ≠ 0 → ‖y‖ ≤ R → u y = f ‖y‖) :
    ⨍ y in Metric.ball (0 : Coord3) R, u y = 3 / R ^ 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  have hdim : Module.finrank ℝ Coord3 = 3 := by simp
  have hpos : 0 < volume.real (Metric.ball (0 : Coord3) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : volume.real (Metric.ball (0 : Coord3) R) = R ^ 3 * volume.real (Metric.ball (0 : Coord3) 1) := by
    rw [measureReal_def, Measure.addHaar_ball volume _ hR.le, hdim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le 3), measureReal_def]
  rw [setAverage_eq, integral_ball_radial hR huf, hvol, smul_eq_mul]
  field_simp

/-! ### The two identities on the interval -/

section Interval

variable {R : ℝ} {T S T' S' : ℝ → ℝ}

/-- `∫₀ᴿ 3r² T dr = R³ (T(R) - S(R))` if `r S' + 3 S = r T'`. -/
lemma integral_weight (hR : 0 < R) (hT : ∀ r, HasDerivAt T (T' r) r) (hS : ∀ r, HasDerivAt S (S' r) r)
    (hode : ∀ r, 0 < r → r ≤ R → r * S' r + 3 * S r = r * T' r) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * T r = R ^ 3 / 3 * (T R - S R) := by
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun r ↦ (hT r).continuousAt
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun r ↦ (hS r).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r ↦ r ^ 3 / 3 * (T r - S r))
    (f' := fun r ↦ r ^ 2 * T r) hR.le (by fun_prop) (fun r hr ↦ ?_)
    ((by fun_prop : Continuous fun r ↦ r ^ 2 * T r).intervalIntegrable _ _)
  · simpa using h
  · have hd := ((hasDerivAt_pow 3 r).div_const 3).mul ((hT r).sub (hS r))
    refine hd.congr_deriv ?_
    have ho := hode r hr.1 hr.2.le
    push_cast
    simp only [Pi.sub_apply]
    linear_combination -(r ^ 2 / 3) * ho

/-- `∫₀ᴿ r² (T - a)² dr = ∫₀ᴿ r² S² dr` for `a = T(R) - S(R)` if `r S' + 3 S = r T'`. The primitive of the
difference is `r³ (T - S - a)² / 3`. -/
lemma integral_square (hR : 0 < R) (hT : ∀ r, HasDerivAt T (T' r) r) (hS : ∀ r, HasDerivAt S (S' r) r)
    (hode : ∀ r, 0 < r → r ≤ R → r * S' r + 3 * S r = r * T' r) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * (T r - (T R - S R)) ^ 2 = ∫ r in (0 : ℝ)..R, r ^ 2 * S r ^ 2 := by
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun r ↦ (hT r).continuousAt
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun r ↦ (hS r).continuousAt
  generalize ha : T R - S R = a
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r ↦ r ^ 3 / 3 * (T r - S r - a) ^ 2)
    (f' := fun r ↦ r ^ 2 * (T r - a) ^ 2 - r ^ 2 * S r ^ 2) hR.le (by fun_prop) (fun r hr ↦ ?_)
    ((by fun_prop : Continuous fun r ↦ r ^ 2 * (T r - a) ^ 2 - r ^ 2 * S r ^ 2).intervalIntegrable _ _)
  · rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r ↦ r ^ 2 * (T r - a) ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r ↦ r ^ 2 * S r ^ 2).intervalIntegrable _ _)] at h
    have hz : R ^ 3 / 3 * (T R - S R - a) ^ 2 - 0 ^ 3 / 3 * (T 0 - S 0 - a) ^ 2 = 0 := by
      rw [ha]
      ring
    exact sub_eq_zero.1 (h.trans hz)
  · have hd := ((hasDerivAt_pow 3 r).div_const 3).mul ((((hT r).sub (hS r)).sub_const a).pow 2)
    refine hd.congr_deriv ?_
    have ho := hode r hr.1 hr.2.le
    push_cast
    simp only [Pi.sub_apply, Pi.pow_apply, pow_one]
    linear_combination -(2 / 3 * r ^ 2 * (T r - S r - a)) * ho

end Interval

end Radial

open Radial in
/-- **Theorem 6, radial flow in a flat ball.** Let `θ` be radial and smooth, and let `σ` be a smooth radial trace-free
solution of the momentum constraint `∂ⱼσᵢⱼ = ⅔ ∂ᵢθ` on the closed ball of radius `R > 0` in `ℝ³`, `σᵢⱼ(y) = s(|y|) (yᵢyⱼ/|y|² - δᵢⱼ/3)`
for `y ≠ 0`. Then `Q = ⅔ Var(θ) - ⟨|σ|²⟩ = 0`. -/
theorem theorem_6_radial {R : ℝ} (hR : 0 < R) {θ : Coord3 → ℝ} {σ : Coord3 → Mat3} (hθ : ContDiff ℝ ∞ θ)
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y ↦ σ y i j) {t s : ℝ → ℝ} (hθr : ∀ y, ‖y‖ ≤ R → θ y = t ‖y‖)
    (hσr : ∀ y, y ≠ 0 → ‖y‖ ≤ R → ∀ i j, σ y i j = s ‖y‖ * (y i * y j / ‖y‖ ^ 2 - if i = j then 1 / 3 else 0))
    (hmom : ∀ y, ‖y‖ ≤ R → ∀ i, ∑ j, partialCoord j (fun z ↦ σ z i j) y = 2 / 3 * partialCoord i θ y) :
    let mean : (Coord3 → ℝ) → ℝ := fun u ↦ ⨍ y in Metric.ball (0 : Coord3) R, u y
    2 / 3 * mean (fun y ↦ (θ y - mean θ) ^ 2) - mean (fun y ↦ ∑ i, ∑ j, σ y i j ^ 2) = 0 := by
  intro mean
  -- the profiles of `θ` and `s` on the ray through `e₀`, smooth on all of `ℝ`
  let T : ℝ → ℝ := fun r ↦ θ (r • e 0)
  let S : ℝ → ℝ := fun r ↦ 3 / 2 * σ (r • e 0) 0 0
  have hT : ∀ r, HasDerivAt T (partialCoord 0 θ (r • e 0)) r := hasDerivAt_along_ray hθ
  have hS : ∀ r, HasDerivAt S (3 / 2 * partialCoord 0 (fun z ↦ σ z 0 0) (r • e 0)) r := fun r ↦
    (hasDerivAt_along_ray (hσ 0 0) r).const_mul _
  have hSs : ∀ r, 0 < r → r ≤ R → S r = s r := fun r hr hrR ↦ shear_ray hσr hr hrR
  -- the momentum constraint on the ray: `r S' + 3 S = r T'`
  have hode : ∀ r, 0 < r → r ≤ R → r * (3 / 2 * partialCoord 0 (fun z ↦ σ z 0 0) (r • e 0)) + 3 * S r =
      r * partialCoord 0 θ (r • e 0) := by
    intro r hr hrR
    have hm := hmom (r • e 0) ((norm_smul_e hr.le 0).trans_le hrR) 0
    rw [Fin.sum_univ_three] at hm
    have h1 := shear_transverse hσ hσr hr hrR (j := 1) (by decide)
    have h2 := shear_transverse hσ hσr hr hrR (j := 2) (by decide)
    rw [hSs r hr hrR]
    linear_combination 3 / 2 * r * hm - 3 / 2 * h1 - 3 / 2 * h2
  have hθT : ∀ y : Coord3, y ≠ 0 → ‖y‖ ≤ R → θ y = T ‖y‖ := by
    intro y _ hyR
    have hn := norm_smul_e (norm_nonneg y) 0
    change θ y = θ (‖y‖ • e 0)
    rw [hθr y hyR, hθr (‖y‖ • e 0) (hn.trans_le hyR), hn]
  have hmean : mean θ = T R - S R := by
    change ⨍ y in Metric.ball (0 : Coord3) R, θ y = _
    rw [mean_ball_radial hR hθT, integral_weight hR hT hS hode]
    field_simp
  have hvar : mean (fun y ↦ (θ y - mean θ) ^ 2) =
      3 / R ^ 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * (T r - (T R - S R)) ^ 2 := by
    rw [hmean]
    exact mean_ball_radial (f := fun r ↦ (T r - (T R - S R)) ^ 2) hR fun y hy hyR ↦ by rw [hθT y hy hyR]
  have hshear : mean (fun y ↦ ∑ i, ∑ j, σ y i j ^ 2) =
      3 / R ^ 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * (2 / 3 * S r ^ 2) :=
    mean_ball_radial (f := fun r ↦ 2 / 3 * S r ^ 2) hR fun y hy hyR ↦ by
      rw [shear_sq hσr hy hyR, hSs _ (norm_pos_iff.2 hy) hyR]
  have hconst : ∫ r in (0 : ℝ)..R, r ^ 2 * (2 / 3 * S r ^ 2) = 2 / 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * S r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext r
    ring
  rw [hvar, hshear, hconst, integral_square hR hT hS hode]
  ring

end CosmicBackreaction

end
