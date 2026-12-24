/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.ODE.GlobalSolution. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.ODE.Transform
import CosmicBackreaction.External.TauCeti.Analysis.ODE.Nonautonomous

/-!
# The global solution of a globally Lipschitz autonomous ODE

Picard--Lindelöf solves `γ' = v ∘ γ` only on a small time interval, because a solution can escape
to infinity in finite time. When the vector field is *globally* Lipschitz no such escape happens,
and through every initial point there is exactly one solution defined on all of `ℝ`. This file
presents it as `ODE.globalSolution`, specialized at initial time `0` from the nonautonomous
weighted Picard contraction in `TauCeti.Analysis.ODE.Nonautonomous`.

## Main declarations

* `ODE.globalSolution`: the solution of `γ' = v ∘ γ` with `γ 0 = x` on all of `ℝ`.
* `ODE.globalSolution_eq_integral`: it satisfies the integral equation of the initial value
  problem.
* `ODE.globalSolution_zero` and `ODE.hasDerivAt_globalSolution`: it is a solution.
* `ODE.eq_globalSolution`: every global solution with the same initial value is equal to it.
* `ODE.globalSolution_congr`: it does not depend on the chosen Lipschitz bound.
* `ODE.globalSolution_add`: the flow law, following the solution for two successive times.
* `ODE.globalSolution_neg`: reversing time solves the negated field.
* `ODE.dist_globalSolution_le`: two solutions drift apart at most exponentially.
* `ODE.continuous_globalSolution`: joint continuity in time and initial condition.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press, 1969, Chapter X.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The global solution of a globally Lipschitz autonomous ODE.** For a Lipschitz vector field
`v` on a Banach space, `ODE.globalSolution v hv x` is the unique curve `γ : ℝ → E` defined on the
whole line with `γ 0 = x` and `γ' t = v (γ t)` for every `t`. -/
noncomputable def globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) : ℝ → E :=
  nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) 0 x

/-- The global solution starts at the prescribed initial point. -/
@[simp]
theorem globalSolution_zero (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    globalSolution v hv x 0 = x :=
  nonautonomousSolution_self (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) 0 x

/-- The global solution is continuous. -/
theorem continuous_globalSolution_apply (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    Continuous (globalSolution v hv x) :=
  continuous_nonautonomousSolution_apply (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) 0 x

/-- **The global solution solves the differential equation** at every time. -/
theorem hasDerivAt_globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) (t : ℝ) :
    HasDerivAt (globalSolution v hv x) (v (globalSolution v hv x t)) t :=
  hasDerivAt_nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) 0 x t

/-- The global solution is an integral curve of `v`, read as a time-independent vector field. -/
theorem isIntegralCurve_globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    IsIntegralCurve (globalSolution v hv x) fun _ y ↦ v y :=
  isIntegralCurve_nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) 0 x

/-- **Uniqueness.** Any curve defined on the whole line that solves `γ' = v ∘ γ` is the global
solution through its own initial value. -/
theorem eq_globalSolution (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) : γ = globalSolution v hv (γ 0) :=
  eq_nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) hγ 0

/-- **The flow law.** Following the global solution from `x` for the time `t + s` is the same as
following it from `x` for the time `t` and then, from where it has arrived, for the time `s`: both
curves solve the equation on the whole line and start at the same point. -/
theorem globalSolution_add (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) (t s : ℝ) :
    globalSolution v hv x (t + s) = globalSolution v hv (globalSolution v hv x t) s := by
  have hγ : IsIntegralCurve (fun r : ℝ ↦ globalSolution v hv x (t + r)) fun _ y ↦ v y := by
    simpa [Function.comp_def, add_comm] using (isIntegralCurve_globalSolution v hv x).comp_add t
  simpa using congrFun (eq_globalSolution v hv hγ) s

end ODE
