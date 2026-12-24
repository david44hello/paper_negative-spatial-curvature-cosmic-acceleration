/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.ODE.Regularity. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.DifferentialEquation

/-!
# Regularity of solutions to first-order ODEs

This file contains the basic regularity theorem that a solution of a first-order equation gains one
derivative over a right-hand side that is already differentiable on its range. The parameter
set is arbitrary, so the result also applies at closed interval endpoints. It holds over any
nontrivially normed field and for finite or infinite order of differentiability.
A solution of a time-dependent equation `x' = X(t, x)` with a jointly `C^n` right-hand side is
`C^(n + 1)` (`TauCeti.contDiff_succ_of_hasDerivAt`); in particular it is `C¹` when the right-hand
side is jointly continuous (`TauCeti.contDiff_one_of_hasDerivAt`).
The same holds for a linear equation `f' = A_t f` whose coefficient `A` is `C^n` in `t`
(`TauCeti.contDiff_succ_of_hasDerivAt_clm_apply`).
For a field that is Lipschitz in time and state, a bound on the speed of a solution gives
a Lipschitz constant for its velocity (`IsIntegralCurveOn.lipschitzOnWith_velocity`).
-/

public section

open Set
open scoped ContDiff NNReal

namespace TauCeti

/-- A solution of a first-order equation with a `C^n` right-hand side is `C^(n + 1)`
within any parameter set. The order `n` may be infinite: a solution of an equation with a
smooth right-hand side is smooth. -/
theorem contDiffOn_succ_of_hasDerivWithinAt_comp {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞} {f : 𝕜 → F} {v : F → F} {s : Set 𝕜}
    {u : Set F} (hv : ContDiffOn 𝕜 n v u) (hfu : MapsTo f s u)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (v (f t)) s t) :
    ContDiffOn 𝕜 (n + 1) f s := by
  apply contDiffOn_succ_of_hasFDerivWithinAt_comp
    (V := fun p : 𝕜 × F ↦ (1 : 𝕜 →L[𝕜] 𝕜).smulRight (v p.2))
    (S := univ ×ˢ u)
  · exact contDiffOn_const.smulRight (hv.comp contDiffOn_snd fun _ hx ↦ hx.2)
  · exact fun t ht ↦ ⟨mem_univ t, hfu ht⟩
  · exact fun t ht ↦ (hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hf t ht))

end TauCeti

end
