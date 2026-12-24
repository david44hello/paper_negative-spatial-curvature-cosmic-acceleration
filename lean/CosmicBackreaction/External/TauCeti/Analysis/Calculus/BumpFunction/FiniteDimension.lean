/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Extending finite-dimensional smooth germs

A function smooth on an open set has a globally smooth, compactly supported representative
which agrees with it near a prescribed compact subset, has topological support in that open set,
and vanishes wherever the original function does. This allows local smooth fields to be used in
global integral identities, and lets cut-off vector fields keep the rest points of the original.
The same holds near a closed rather than compact subset, except that the representative need not
be compactly supported (`ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed`).

A function which is smooth, of finite or infinite order, on a neighbourhood of a point of a
finite-dimensional real normed space agrees near that point with a globally smooth function of
the same order, and a function of finite order `n` which is `C^n` at every point of a compact set
agrees near that set with a globally `C^n` function (`IsCompact.exists_contDiff_eventuallyEq`).
A smooth bump function performs the extension while preserving the original
function near the base point. Since the bump is compactly supported, so is the representative,
and a representative of order at least one is moreover globally Lipschitz.

Dually, a function smooth outside a compact set agrees near every point outside a larger compact
set with a globally smooth function, obtained by cutting it off near the origin
(`TauCeti.exists_contDiff_eventually_eventuallyEq`). This lets estimates at infinity be proved for
globally smooth functions only. The same holds for a family of functions on a product `P × E`
which is smooth where `‖p‖ < r₁` and `‖z‖ > R₀`: it agrees near every point of a smaller such
region with a globally smooth family (`TauCeti.exists_contDiff_forall_eventuallyEq_prod`).

A function which is `C^n` at every point of a sphere can be filled in across the open ball it
bounds: it agrees near every point outside the ball with a function which is `C^n` at every point
of the closed ball (`TauCeti.exists_contDiffAt_closedBall_eventuallyEq`).

A family `f p` of functions which is `C^n`, `n ≠ 0`, in `(p, x)` near `{p₀} × closedBall x₀ R`
agrees near `{p₀} × closedBall x₀ R'`, for `R' < R`, with a compactly supported, globally `C^n` and
Lipschitz function with bounded derivatives (`TauCeti.exists_lipschitzWith_contDiff_eq_prod`).

These general calculus lemmas are used by the parameter-dependent ODE construction for the
Lie-group exponential, and by the construction of a local flow out of the global solution of a
globally Lipschitz field. Filling in a hole reduces Stokes' formula on a disc with
holes to Stokes' formula on a closed disc.
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function smooth on an open set has a globally smooth representative, with topological
support in that set, agreeing with it near every point of any prescribed closed subset of that set.
The representative vanishes wherever the function does. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed [FiniteDimensional ℝ E]
    {n : ℕ∞} {f : E → F} {K U : Set E} (hf : ContDiffOn ℝ n f U)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ tsupport g ⊆ U ∧
      Function.support g ⊆ Function.support f ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  -- A cutoff `ψ`, equal to `1` on `cl O₁ ⊇ K` and to `0` off `O₂`, with `cl O₂ ⊆ U`.
  obtain ⟨O₁, hO₁, hKO₁, hO₁U⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨O₂, hO₂, hO₁O₂, hO₂U⟩ := normal_exists_closure_subset isClosed_closure hU hO₁U
  obtain ⟨ψ, hψ, -, hψ0, hψ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := n)
    hO₂.isClosed_compl isClosed_closure (Set.disjoint_compl_left_iff_subset.2 hO₁O₂)
  have hψsupp : tsupport ψ ⊆ U := (closure_mono fun x hx ↦ by
    by_contra h
    exact hx ((hψ0 x).1 h)).trans hO₂U
  refine ⟨fun x ↦ ψ x • f x, hf.contDiff_smul_of_tsupport_subset hU hψ.contDiffOn hψsupp,
    (tsupport_smul_subset_left ψ f).trans hψsupp,
    Function.support_smul_subset_right ψ f, fun x hx ↦ ?_⟩
  filter_upwards [hO₁.mem_nhds (hKO₁ hx)] with y hy
  simp only [(hψ1 y).1 (subset_closure hy), one_smul]

/-- A function smooth on an open set has a globally smooth, compactly supported representative
agreeing with it near every point of any prescribed compact subset of that set. The representative
vanishes wherever the function does. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact [FiniteDimensional ℝ E]
    {n : ℕ∞} {f : E → F} {K U : Set E} (hf : ContDiffOn ℝ n f U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      Function.support g ⊆ Function.support f ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  -- Cut off inside the bounded open set `U ∩ thickening 1 K`; closed and bounded is compact.
  obtain ⟨g, hg, hgU, hgf, hgK⟩ :=
    (hf.mono Set.inter_subset_left).exists_contDiff_eventuallyEq_on_isClosed hK.isClosed
      (hU.inter Metric.isOpen_thickening)
      (Set.subset_inter hKU (Metric.self_subset_thickening one_pos K))
  have : ProperSpace E := FiniteDimensional.proper_real E
  exact ⟨g, hg, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport g)
    (hK.isBounded.thickening.subset fun _ hx ↦ (hgU hx).2), fun _ hx ↦ (hgU hx).1, hgf, hgK⟩


