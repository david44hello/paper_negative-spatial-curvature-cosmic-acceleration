/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.ODE.DysonSeries. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Bilinear

/-!
# The Dyson series of a continuous path in a Banach algebra

For a continuous path `p : ℝ → B` in a real Banach algebra, the time-ordered exponential
`Γ t` is the solution of the linear equation `Γ' t = Γ t * p t` with `Γ 0 = 1`. It is given by
the norm-convergent Dyson series of iterated integrals

`Γ t = 1 + ∫₀ᵗ p s₁ ds₁ + ∫₀ᵗ ∫₀^{s₂} p s₁ * p s₂ ds₁ ds₂ + ⋯`,

whose `n`-th term is bounded by `‖1‖ (C |t|)ⁿ / n!` whenever `‖p s‖ ≤ C` for `|s| ≤ |t|`.
The coefficient `p` need not be bounded on the whole line.

Existence on the whole line cannot be taken from `TauCeti.timeDependentFlow`, whose suspended
field must be globally Lipschitz, nor from the Carathéodory solutions of
`TauCeti.exists_continuousOn_forall_mem_Icc_eq_picard`, which live on one compact interval;
the series also supplies the explicit expansion. Uniqueness is
`Continuous.eq_of_hasDerivAt_clm_apply`.

Applied in the opposite algebra, the same series solves the left equation `Γ' t = p t * Γ t`.
For a path of bounded operators `M` on a Banach space this left series is the propagator of the
time-dependent linear equation `w' t = M t (w t)`: every solution is `w t = Γ t (w 0)`.

If `p` takes skew-adjoint values in a star algebra, then `Γ t` is unitary. This is the
mechanism producing the unitary cocycles which implement bounded perturbations of
one-parameter automorphism groups of C⋆-algebras.

## Main declarations

* `TauCeti.dysonTerm`: the `n`-fold iterated integral of the path.
* `TauCeti.norm_dysonTerm_le`: the factorial bound on the iterated integrals.
* `TauCeti.dysonSeries`: the sum of the iterated integrals.
* `TauCeti.hasDerivAt_dysonSeries`: the series solves `Γ' t = Γ t * p t`.
* `TauCeti.eq_mul_dysonSeries`: every solution of this equation is `f 0 * Γ t`.
* `TauCeti.dysonSeries_mem_unitary`: for skew-adjoint `p` the series is unitary.
* `TauCeti.continuous_parametric_dysonSeries`: the series of a jointly continuous family of paths
  depends continuously on the parameter, jointly with the time.
* `TauCeti.dysonSeriesLeft`: the Dyson series in the opposite algebra, solving
  `Γ' t = p t * Γ t` (`TauCeti.hasDerivAt_dysonSeriesLeft`), and factoring as
  `Γ (t + d) = Γ t * Γ d` for a path of period `d` (`TauCeti.dysonSeriesLeft_add_of_periodic`),
  hence `Γ (n d) = Γ d ^ n` (`TauCeti.dysonSeriesLeft_natCast_mul_of_periodic`).
* `TauCeti.dysonSeriesLeft_neg_comp_neg`: the left series of the reflected path `s ↦ -p (-s)` is
  `t ↦ Γ (-t)`; for a path of period `d` it satisfies `Γ∨ t * Γ d = Γ (d - t)`
  (`TauCeti.dysonSeriesLeft_neg_comp_neg_mul_of_periodic`).
* `TauCeti.exists_isInvertible_hasDerivAt_clm_Icc`: an invertible fundamental solution on a
  closed interval, initialized at any included time.
* `TauCeti.dysonSeriesLeft_mul_sub_mul_mul_eq`: rotating the left equation by a path `J` of
  square roots of `-1` conjugates its series by `J`. For a loop `J` of bounded operators, the
  rotated return map then has the same `det (1 - ·)`
  (`TauCeti.det_one_sub_dysonSeriesLeft_mul_sub_mul_mul`).
* `TauCeti.eq_dysonSeriesLeft_apply`: for a path of bounded operators, every solution of the
  time-dependent linear equation `w' t = M t (w t)` is `w t = dysonSeriesLeft M t (w 0)`.
* `TauCeti.periodic_dysonSeriesLeft_apply_iff`: for a periodic path of bounded operators, such a
  solution is periodic exactly when its initial value is fixed by the propagator over one period.
* `TauCeti.dysonSeriesLeft_add_natCast_mul_apply_of_eq_smul`: more generally, if the initial
  value lies in the `ε`-eigenspace of `Γ d ^ n`, the solution is twisted by `ε` along `n d`.
* `TauCeti.apply_dysonSeriesLeft_apply_dysonSeriesLeft`: the propagator of a continuous path
  that is skew for a continuous bilinear map `B` preserves `B`.
* `TauCeti.apply_dysonSeries_neg_apply`: the inverse of such a propagator is its adjoint for
  `B`.
* `TauCeti.contDiff_dysonSeriesLeft`: the left series of a `Cⁿ` path is `Cⁿ⁺¹`.
* `TauCeti.dysonSeriesLeft_const`: the left series of a constant path `a` is `t ↦ exp (t • a)`.
* `TauCeti.dysonSeriesLeft_add`: `Γ (a + t) = Γₐ t * Γ a` for the left series `Γₐ` of the
  translated path `s ↦ p (a + s)`.
* `TauCeti.dysonSeriesLeft_comp_const_add`: `Γₐ t = Γ (a + t) * Γ(a)⁻¹`, with the inverse given
  by the Dyson series of `-p`.
* `TauCeti.star_dysonSeriesLeft`, `TauCeti.dysonSeriesLeft_mem_unitary`: the adjoint of the left
  series of `p` is the series of `s ↦ star (p s)`, and the left series of a skew-adjoint path is
  unitary.
* `TauCeti.norm_dysonSeriesLeft_sub_le`: in a C⋆-ring, the left series of two skew-adjoint paths
  differ at time `t` by at most `|∫₀ᵗ ‖p - q‖|`.
* `TauCeti.dysonSeries_neg_mul_dysonSeriesLeft`, `TauCeti.dysonSeriesLeft_mul_dysonSeries_neg`:
  the Dyson series of `-p` is the inverse of the left Dyson series of `p`.
* `TauCeti.commute_dysonSeries`, `TauCeti.commute_dysonSeriesLeft`: an element commuting with
  every value of `p` commutes with both Dyson series of `p`.
* `TauCeti.dysonSeriesLeft_apply_I_smul`, `TauCeti.dysonSeries_neg_apply_I_smul`: the propagator
  of a path of complex-linear maps and its inverse are complex linear.
* `TauCeti.dysonSeriesLeft_apply_of_rotate`: read in the frame rotating by a phase `e^(θ t i)`, a
  path of real-linear maps of a complex space has the propagator followed by the rotation.
* `TauCeti.eq_dysonSeriesLeft_apply_add_integral`: variation of constants, every solution of
  `w' t = M t (w t) + f t` is `w t = Γ t (w 0 + ∫₀ᵗ Γ(s)⁻¹ (f s) ds)`.
* `TauCeti.exists_forall_norm_sub_dysonSeriesLeft_apply_le_mul_integral_norm`,
  `TauCeti.exists_forall_norm_le_mul_norm_add_integral_norm`: on `[0, d]` such a solution stays
  within `C ∫₀ᵈ ‖f‖` of `t ↦ Γ t (w 0)`, hence `‖w t‖ ≤ C (‖w 0‖ + ∫₀ᵈ ‖f‖)`.
* `TauCeti.exists_forall_norm_le_mul_integral_norm_of_norm_le`: if `w 0` is bounded by the
  deviation `w d - Γ d (w 0)`, then `‖w t‖ ≤ C ∫₀ᵈ ‖f‖` on `[0, d]`; boundary value problems and
  twisted periodic problems both reduce to this.
* `TauCeti.norm_sub_dysonSeriesLeft_apply_le_add_mul_integral`: Volterra integral error estimate
  for a continuous curve solving a forced linear integral equation relative to `dysonSeriesLeft`.

## References

* Bratteli--Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, second edition,
  Theorem 3.1.33, for bounded perturbations and their Dyson expansions.
* Bratteli--Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second edition,
  Section 5.4.1, for the unitary cocycles of perturbed C⋆-dynamics.
* Formalization references: https://github.com/frenzymath/lean-eval-submissions and
  https://github.com/frenzymath/PoincareConjecture.
-/

public section

noncomputable section

open Set intervalIntegral
open scoped Nat Interval Topology

namespace TauCeti

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {p : ℝ → B}

/-- The `n`-th term of the Dyson series of `p`: `dysonTerm p 0 t = 1` and
`dysonTerm p (n + 1) t = ∫ s in 0..t, dysonTerm p n s * p s`. It is the iterated integral of
`p s₁ * ⋯ * p sₙ` over the simplex `0 ≤ s₁ ≤ ⋯ ≤ sₙ ≤ t` when `t ≥ 0`; when `t < 0` it is
`(-1)ⁿ` times the integral over the reversed simplex `t ≤ sₙ ≤ ⋯ ≤ s₁ ≤ 0`. -/
def dysonTerm (p : ℝ → B) : ℕ → ℝ → B
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in 0..t, dysonTerm p n s * p s

@[simp]
theorem dysonTerm_zero (p : ℝ → B) (t : ℝ) : dysonTerm p 0 t = 1 := by
  simp [dysonTerm]

/-- The recursion defining the iterated integrals. -/
theorem dysonTerm_succ (p : ℝ → B) (n : ℕ) (t : ℝ) :
    dysonTerm p (n + 1) t = ∫ s in 0..t, dysonTerm p n s * p s := by
  simp [dysonTerm]

@[simp]
theorem dysonTerm_succ_zero (p : ℝ → B) (n : ℕ) : dysonTerm p (n + 1) 0 = 0 := by
  simp [dysonTerm_succ]

/-- The iterated integrals of a continuous path are continuous. -/
theorem continuous_dysonTerm (hp : Continuous p) (n : ℕ) : Continuous (dysonTerm p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [funext (dysonTerm_succ p n)]
    exact continuous_primitive (fun _ _ => (ih.mul hp).intervalIntegrable _ _) 0

/-- The factorial bound on the iterated integrals: if `‖p s‖ ≤ C` for `|s| ≤ R`, then
`‖dysonTerm p n t‖ ≤ ‖1‖ * (C * |t|) ^ n / n!` for `|t| ≤ R`. -/
theorem norm_dysonTerm_le {R C : ℝ} (hC : ∀ s, |s| ≤ R → ‖p s‖ ≤ C)
    (n : ℕ) {t : ℝ} (ht : |t| ≤ R) :
    ‖dysonTerm p n t‖ ≤ ‖(1 : B)‖ * (C * |t|) ^ n / n ! := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simpa using (abs_nonneg t).trans ht))
    set K := ‖(1 : B)‖ * C ^ (n + 1) / (n ! : ℝ)
    have hbound : ∀ s ∈ Ι (0 : ℝ) t, ‖dysonTerm p n s * p s‖ ≤ K * |s| ^ n := by
      intro s hs
      have hst : |s| ≤ |t| := by
        rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hs) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t],
            by linarith [le_abs_self t, abs_nonneg t]⟩
      calc ‖dysonTerm p n s * p s‖ ≤ ‖dysonTerm p n s‖ * ‖p s‖ := norm_mul_le _ _
        _ ≤ (‖(1 : B)‖ * (C * |s|) ^ n / n !) * C :=
          mul_le_mul (ih (hst.trans ht)) (hC s (hst.trans ht)) (norm_nonneg _)
            (by positivity)
        _ = K * |s| ^ n := by simp only [K]; ring
    rw [dysonTerm_succ]
    refine (norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((by fun_prop : Continuous fun s : ℝ => K * |s| ^ n).intervalIntegrable _ _)).trans_eq ?_
    have hint : |∫ s in 0..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1) := by
      have h := integral_pow_abs_sub_uIoc (a := 0) (b := t) (n := n)
      simp only [sub_zero] at h
      rw [abs_intervalIntegral_eq, h, abs_of_nonneg (by positivity)]
    rw [integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    simp only [K]
    push_cast
    field_simp
    ring

/-- The Dyson series, or time-ordered exponential, of `p`: the sum of the iterated integrals
`dysonTerm p n t`. For continuous `p` it is the solution of `Γ' t = Γ t * p t` with `Γ 0 = 1`
(`hasDerivAt_dysonSeries`, `eq_mul_dysonSeries`). -/
def dysonSeries (p : ℝ → B) (t : ℝ) : B :=
  ∑' n, dysonTerm p n t

@[simp]
theorem dysonSeries_zero (p : ℝ → B) : dysonSeries p 0 = 1 := by
  rw [dysonSeries, tsum_eq_single 0 fun n hn => ?_]
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact dysonTerm_succ_zero p n

/-- The Dyson series of `p` for the left equation `Γ' t = p t * Γ t`: the Dyson series of `p` in
the opposite algebra. For a path of bounded operators it is the propagator of the time-dependent
linear equation `w' t = p t (w t)` (`eq_dysonSeriesLeft_apply`). -/
def dysonSeriesLeft (p : ℝ → B) (t : ℝ) : B :=
  MulOpposite.unop (dysonSeries (fun s => MulOpposite.op (p s)) t)

@[simp]
theorem dysonSeriesLeft_zero (p : ℝ → B) : dysonSeriesLeft p 0 = 1 := by
  simp [dysonSeriesLeft]

variable [CompleteSpace B]

/-- Each iterated integral is the primitive of the previous one multiplied by `p`. -/
theorem hasDerivAt_dysonTerm_succ (hp : Continuous p) (n : ℕ) (t : ℝ) :
    HasDerivAt (dysonTerm p (n + 1)) (dysonTerm p n t * p t) t := by
  rw [funext (dysonTerm_succ p n)]
  exact ((continuous_dysonTerm hp n).mul hp).integral_hasStrictDerivAt 0 t |>.hasDerivAt

/-- The iterated integrals are summable at every time. -/
theorem summable_dysonTerm (hp : Continuous p) (t : ℝ) : Summable fun n => dysonTerm p n t := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hp.continuousOn (s := Icc (-|t|) |t|))
  refine .of_norm_bounded ((Real.summable_pow_div_factorial (C * |t|)).mul_left ‖(1 : B)‖)
    fun n => (norm_dysonTerm_le (fun s hs => hC s (abs_le.1 hs)) n le_rfl).trans_eq ?_
  ring

/-- The Dyson series solves the linear equation `Γ' t = Γ t * p t`. -/
theorem hasDerivAt_dysonSeries (hp : Continuous p) (t : ℝ) :
    HasDerivAt (dysonSeries p) (dysonSeries p t * p t) t := by
  -- Split off the constant term and differentiate the tail termwise on the ball `|s| < R`,
  -- where `‖p‖ ≤ C`.
  have hsplit : dysonSeries p = fun s => 1 + ∑' n, dysonTerm p (n + 1) s :=
    funext fun s => by rw [dysonSeries, (summable_dysonTerm hp s).tsum_eq_zero_add, dysonTerm_zero]
  set R := |t| + 1
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hp.continuousOn (s := Icc (-R) R))
  have hC' : ∀ s, |s| ≤ R → ‖p s‖ ≤ C := fun s hs => hC s (abs_le.1 hs)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 (by simp only [abs_zero, R]; positivity))
  have hbound : ∀ n s, s ∈ Metric.ball (0 : ℝ) R →
      ‖dysonTerm p n s * p s‖ ≤ ‖(1 : B)‖ * (C * R) ^ n / n ! * C := by
    intro n s hs
    have hs : |s| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hs).le
    calc ‖dysonTerm p n s * p s‖ ≤ ‖dysonTerm p n s‖ * ‖p s‖ := norm_mul_le _ _
      _ ≤ ‖(1 : B)‖ * (C * |s|) ^ n / n ! * C :=
        mul_le_mul (norm_dysonTerm_le hC' n hs) (hC' s hs) (norm_nonneg _) (by positivity)
      _ ≤ ‖(1 : B)‖ * (C * R) ^ n / n ! * C := by gcongr
  have ht : t ∈ Metric.ball (0 : ℝ) R := by simp [R]
  have h := hasDerivAt_tsum_of_isPreconnected
    (((Real.summable_pow_div_factorial (C * R)).mul_left ‖(1 : B)‖).mul_right C |>.congr
      fun n => by ring)
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun n s _ => hasDerivAt_dysonTerm_succ hp n s) hbound ht
    ((summable_nat_add_iff 1).2 (summable_dysonTerm hp t)) ht
  rw [dysonSeries, ← (summable_dysonTerm hp t).tsum_mul_right, hsplit]
  exact h.const_add 1

/-! ### The left equation and the propagator of a linear equation -/

section Left

/-- The left Dyson series solves the linear equation `Γ' t = p t * Γ t`. -/
theorem hasDerivAt_dysonSeriesLeft (hp : Continuous p) (t : ℝ) :
    HasDerivAt (dysonSeriesLeft p) (p t * dysonSeriesLeft p t) t := by
  have h := hasDerivAt_dysonSeries (MulOpposite.continuous_op.comp hp) t
  exact (MulOpposite.opContinuousLinearEquiv ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The left Dyson series of a continuous path is continuous. -/
theorem continuous_dysonSeriesLeft (hp : Continuous p) : Continuous (dysonSeriesLeft p) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_dysonSeriesLeft hp t).continuousAt

/-- The left Dyson series of a `Cⁿ` path is `Cⁿ⁺¹`. -/
theorem contDiff_dysonSeriesLeft {n : ℕ} (hp : ContDiff ℝ n p) :
    ContDiff ℝ (n + 1) (dysonSeriesLeft p) := by
  have hderiv : deriv (dysonSeriesLeft p) = fun t => p t * dysonSeriesLeft p t :=
    funext fun t => (hasDerivAt_dysonSeriesLeft hp.continuous t).deriv
  induction n with
  | zero =>
    refine contDiff_succ_iff_deriv.2
      ⟨fun t => (hasDerivAt_dysonSeriesLeft hp.continuous t).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact contDiff_zero.2 (hp.continuous.mul (continuous_dysonSeriesLeft hp.continuous))
  | succ n ih =>
    have hU := ih (hp.of_le (by exact_mod_cast Nat.le_succ n))
    refine contDiff_succ_iff_deriv.2
      ⟨fun t => (hasDerivAt_dysonSeriesLeft hp.continuous t).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact_mod_cast hp.mul hU

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The propagator applied to a fixed vector solves `w' t = M t (w t)`. -/
theorem hasDerivAt_dysonSeriesLeft_apply {M : ℝ → X →L[ℝ] X} (hM : Continuous M) (x : X)
    (t : ℝ) :
    HasDerivAt (fun t => dysonSeriesLeft M t x) (M t (dysonSeriesLeft M t x)) t := by
  simpa using (hasDerivAt_dysonSeriesLeft hM t).clm_apply (hasDerivAt_const t x)

end Left

end TauCeti
