/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.ODE.InitialCondition. Shortened: declarations that are not needed here are left out.
module

import Mathlib.Analysis.ODE.ExistUnique
public import CosmicBackreaction.External.TauCeti.Analysis.ODE.GlobalSolution
public import CosmicBackreaction.External.TauCeti.Analysis.ODE.SmoothParameter

/-!
# Smooth dependence of an ODE solution on its initial condition

Picard iteration produces a solution of `γ' = v ∘ γ` continuously, indeed Lipschitzly, in the
initial condition. It says nothing about differentiability: the contraction argument is metric.
This file upgrades continuity to smoothness of the same order as the field, jointly in the initial
condition and in time. The local argument first gives this near time `0`. The flow law then
propagates the result to every time, at every finite order: for a fixed initial condition, the set
of times where the solution is smooth is both open and closed.

The mechanism is a change of variables that turns the initial condition into a *parameter* of a
new equation, so that `ODE.exists_contDiffOn_picard_solution` applies. Writing a
solution through `x` as `t ↦ x + u (t / ε)`, the curve `u` solves

`u' s = ε • v (x + u s)`, `u 0 = 0`

on the fixed time interval `[0, 1]`, with `(x, ε)` a parameter and the initial state `0` fixed.
At `ε = 0` that field vanishes identically, which is exactly the degeneracy hypothesis of the
parameterized Picard theorem, and the solution at the base parameter is the constant curve `0`.
Evaluating the resulting smooth family of paths at the endpoint `s = 1` — a continuous linear
map on the path space — produces `x + u 1`, which `ODE_solution_unique` identifies with
the value of the global solution at time `ε`. Both the initial condition and the time are
therefore smooth directions.

## Main results

* `ODE.exists_contDiffOn_globalSolution`: the global solution of a globally Lipschitz field that is
  locally `C^(n+1)` is jointly `C^(n+1)` on an open neighbourhood of time `0`, for `n` finite or
  infinite.
* `ODE.contDiff_globalSolution`: the global solution is `C^(n+1)` jointly in its initial condition
  and time, for `n` finite or infinite.
* `ODE.contDiff_globalSolution_apply`: every time-`t` map is `C^(n+1)`.

The local smoothness theorem needs smoothness of the field only near the initial point.
It therefore also applies to globally Lipschitz extensions that are not smooth away from that
point. This is the input to local flows of locally smooth fields on Banach spaces.

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press, 1969, Chapter X.
-/

public section

open Filter Set Topology
open scoped ContDiff NNReal

noncomputable section

universe u

namespace ODE

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Time rescaling.** A curve solving the field `v` sped up by the factor `ε` on the unit
interval reaches, at time `1`, the value of the global solution at time `ε`. Only right
derivatives are required, which is the form in which the parameterized Picard theorem delivers
its solutions. -/
private theorem eq_globalSolution_of_smul [CompleteSpace E] (v : E → E) {K : ℝ≥0}
    (hv : LipschitzWith K v) (x : E) (ε : ℝ) {u : ℝ → E} (hu₀ : u 0 = x)
    (hu : ContinuousOn u (Icc 0 1))
    (hu' : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (ε • v (u s)) (Ici s) s) :
    u 1 = globalSolution v hv x ε := by
  have hflow : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ globalSolution v hv x (ε * r))
      (ε • v (globalSolution v hv x (ε * s))) s := fun s ↦ by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_globalSolution v hv x (ε * s)).scomp s ((hasDerivAt_id s).const_mul ε)
  have heq := ODE_solution_unique (v := fun _ z ↦ ε • v z) (K := ‖ε‖₊ * K)
    (a := 0) (b := 1) (f := u) (g := fun r ↦ globalSolution v hv x (ε * r))
    (fun _ ↦ (lipschitzWith_smul ε).comp hv) hu hu'
    (((continuous_globalSolution_apply v hv x).comp
      (continuous_const.mul continuous_id)).continuousOn)
    (fun s _ ↦ (hflow s).hasDerivWithinAt)
    (by simp [hu₀])
  simpa using heq (right_mem_Icc.2 zero_le_one)

section

variable [CompleteSpace E]

/-- **The global solution of a globally Lipschitz field depends smoothly on time and on its
initial condition** near time `0`, provided the field is smooth near the initial point.
No smoothness of the field away from that neighbourhood is required. -/
theorem exists_contDiffOn_globalSolution {n : ℕ∞} (v : E → E) {K : ℝ≥0}
    (hv : LipschitzWith K v)
    {a : E} {s : Set E} (hvs : ContDiffOn ℝ (n + 1) v s) (hs : s ∈ nhds a) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (a, 0) ∈ U ∧
      ContDiffOn ℝ (n + 1) (fun p : E × ℝ ↦ globalSolution v hv p.1 p.2) U := by
  -- Keep every Picard path in the local smoothness domain of the field.
  let S : Set ((E × ℝ) × E) := (fun q ↦ q.1.1 + q.2) ⁻¹' interior s
  have hS : IsOpen S := isOpen_interior.preimage (by fun_prop)
  have hbase : ((a, (0 : ℝ)), (0 : E)) ∈ S := by
    simpa [S] using mem_interior_iff_mem_nhds.mpr hs
  have hf : ContDiffOn ℝ (n + 1)
      (fun q : (E × ℝ) × E ↦ q.1.2 • v (q.1.1 + q.2)) S :=
    contDiff_fst.snd.contDiffOn.smul
      (hvs.comp (contDiff_fst.fst.add contDiff_snd).contDiffOn
        (fun _ hq ↦ interior_subset hq))
  have hzero : ∀ᶠ y in nhds (0 : E),
      (fun q : (E × ℝ) × E ↦ q.1.2 • v (q.1.1 + q.2)) (((a, (0 : ℝ))), y) = 0 :=
    .of_forall fun y ↦ zero_smul ℝ _
  obtain ⟨γ, U, hU, hp₀U, hγU, -, hprop⟩ :=
    exists_contDiffOn_picard_solution
      (fun q : (E × ℝ) × E ↦ q.1.2 • v (q.1.1 + q.2)) (a, (0 : ℝ)) (0 : E)
      hS hbase hf hzero
  have hsmooth : ContDiffOn ℝ (n + 1)
      (fun p : E × ℝ ↦ p.1 + γ p ⟨1, by norm_num⟩) U := by
    have := ((ContinuousMap.evalCLM (R := ℝ) (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)).contDiff
      (n := n + 1)).comp_contDiffOn hγU
    exact contDiffOn_fst.add (by simpa [Function.comp_def] using this)
  refine ⟨U, hU, hp₀U, hsmooth.congr ?_⟩
  intro p hpU
  have hp := (hprop p hpU).2
  obtain ⟨hpicard, -, hright⟩ := hp
  -- The rescaled solution starts at `p.1` and moves with speed `p.2 • v`.
  have hbase : γ p ⟨0, by norm_num⟩ = 0 := by simpa using hpicard ⟨0, by norm_num⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ p.1 + γ p (projIcc 0 1 zero_le_one s)) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have hderiv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ ↦ p.1 + γ p (projIcc 0 1 zero_le_one r))
        (p.2 • v (p.1 + γ p (projIcc 0 1 zero_le_one s))) (Ici s) s :=
    fun s hs ↦ (hright s hs).const_add p.1
  have := eq_globalSolution_of_smul v hv p.1 p.2
    (u := fun s : ℝ ↦ p.1 + γ p (projIcc 0 1 zero_le_one s))
    (by simpa [projIcc_left] using congrArg (fun w : E ↦ p.1 + w) hbase) hcont hderiv
  simpa [projIcc_right] using this.symm

end

end ODE

end
