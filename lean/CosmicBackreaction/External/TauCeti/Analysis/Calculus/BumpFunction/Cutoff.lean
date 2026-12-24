/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.BumpFunction.Cutoff. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.Cutoff
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Gradient
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Smooth cutoffs for compact subsets

This module provides smooth, compactly supported cutoffs for compact subsets of a
finite-dimensional real normed space. The cutoff is equal to one on a neighborhood of the compact
set and has topological support in a prescribed open set, which is the localization step used for
compact exhaustions in domain arguments; between the sublevel sets `{ν ≤ a}` and `{ν ≥ b}` of a
continuous function with compact sublevel set `{ν ≤ a}` it gives a cutoff whose derivative vanishes
where `ν > b` (`IsCompact.exists_contDiff_cutoff_sublevel`), and its complement `1 - ψ` is a
cutoff onto `{ν ≥ b}` vanishing near `{ν ≤ a}` (`IsCompact.exists_contDiff_cutoff_superlevel`).
A compact set covered by open sets
carries a finite smooth partition of unity by nonnegative compactly supported functions, each with
topological support in a member of the cover, whose sum is at most one everywhere and one on the
compact set (`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`). Taking differences of
consecutive cutoffs along a compact exhaustion gives a nonnegative decomposition of unity of an
open set by compactly supported smooth functions, with partial sums at most one, together with
cutoffs equal to one on their supports which are locally finite in the open set
(`IsOpen.exists_contDiff_decomposition_cutoff`); this is the gluing device for global
approximation on a domain. Multiplying by a cutoff turns a
function which is `C^k` on an open set containing its support into a `C^k` function on the whole
space (`ContDiffOn.contDiff_smul_of_tsupport_subset`). In particular a function `C^k` on `U × G`
agrees, at positions near a compact subset of `U`, with a function `C^k` on the whole product
which keeps its periods in the second coordinate
(`ContDiffOn.exists_contDiff_eventually_eq_prod_univ`). On a set where the cutoff is one nearby the
`Lᵖ` norm of the derivative of a function is at most that of its cut-off version
(`TauCeti.eLpNorm_fderiv_restrict_le_of_subset_interior`), and a `C¹` cutoff supported in `P`
multiplies a map dominated with its derivative by a jet `J` into a map whose derivative is bounded
in `Lᵖ` by `J` on `P` (`TauCeti.eLpNorm_fderiv_smul_le_of_tsupport_subset`). Locally finite sums
of smooth functions are smooth (`Finset.contDiffAt_tsum_of_eventually_eq_zero`). In particular the
integer translates `(x, t) ↦ f (x, t + n)` of a compactly supported map are locally finite
(`TauCeti.exists_finset_eventually_eq_zero_add_intCast`), so its periodization `Σₙ f (x, t + n)`
is `C^k` when `f` is (`TauCeti.contDiff_tsum_add_intCast`); it has period one in `t`
(`TauCeti.periodic_tsum_add_intCast`), and when `f` is supported in `E × (0, 1)` it vanishes for
`x` outside a compact set and agrees with `f` near `E × (0, 1)`
(`TauCeti.exists_contDiff_periodic_eventuallyEq`). A compactly supported `C¹`
function is bounded and Hölder continuous with every exponent at most one
(`ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport`); for a `C³` function one constant
bounds it, its first two derivatives and their Hölder constants uniformly over all translates
(`ContDiff.exists_forall_holderWith_translate_and_norm_le_of_hasCompactSupport`). In particular,
for radii `ρ < R` the translates of one cutoff give cutoffs between `closedBall x₀ ρ` and
`ball x₀ R` about every centre `x₀` with such a common constant
(`TauCeti.exists_forall_contDiff_cutoff_holderWith_and_norm_le`).

The cutoff of a compact set also comes in a form that is eventually equal to one near every point
of the set (`IsCompact.exists_contDiff_cutoff_eventuallyEq_one`) and in a form whose value and
gradient are bounded by a common constant (`IsCompact.exists_contDiff_cutoff_with_bounds`; for a
given compactly supported `C¹` function, `ContDiff.exists_abs_le_and_norm_gradient_le`). Through a
continuous map `κ`, a compactly supported `φ` has such a cutoff `θ` with `θ ∘ κ = 1` near the
support of `φ` (`HasCompactSupport.exists_contDiff_eventually_comp_eq_one`). A bilinear
product `L (f x) (g x)` is globally `C^k` when `g` is supported inside an open set on which `f` and
`g` are `C^k` (`ContinuousLinearMap.contDiff_of_tsupport_subset_right`), and satisfies the usual
derivative rule when `g` is differentiable and `f` is differentiable on that set
(`ContinuousLinearMap.fderiv_of_tsupport_subset_right`). A compact set disjoint from a closed set
has a smooth compactly supported Urysohn function, equal to one exactly on the compact set and
vanishing on the closed one (`IsCompact.exists_contDiff_hasCompactSupport_eq_one_iff`).

It also provides radial cutoffs between two concentric closed balls of radii `r < R` whose gradient
is at most `c / (R - r)` and whose second derivative is at most `c / (R - r)²` for a universal
constant `c`, the quantitative form needed by iteration arguments over families of balls with
shrinking gaps; on a proper space the outer closed ball can be replaced by an open one, with compact
support (`TauCeti.exists_forall_contDiff_cutoff_ball`). With such a cutoff of small gradient, an
angle `θ` rising from `0` to `π / 2` across an annulus gives the IMS-type partition
`cos² θ + sin² θ = 1` with gradients at most a prescribed `ε`
(`TauCeti.exists_contDiff_angle_cutoff`). On the line, a smooth cutoff of the identity equals `s` on
`[-r, r]` and vanishes outside `(-R, R)` (`TauCeti.exists_contDiff_cutoff_id`); in any normed space
with smooth bumps, a smooth map into `ball x ε` is the identity on `closedBall x r` and constant
outside `ball x ε` (`TauCeti.exists_contDiff_cutoff_self`). On an inner product
space, a smooth, even, compactly supported cutoff equals one on the annulus `r ≤ ‖ξ‖ ≤ R` and
vanishes on the ball of radius `r / 2` (`TauCeti.exists_contDiff_cutoff_annulus`). Smooth plateaus
supported in `[c - r - 1, c + r + 1]` have `L²` mass at least `2 r` and derivative energy bounded
independently of `c` and `r` (`TauCeti.exists_forall_contDiff_plateau`). The squared gradient of a
function supported in a closed ball with bounded gradient there has integral at most the squared
bound times the volume of the ball
(`TauCeti.setIntegral_norm_gradient_sq_le_of_tsupport_subset_closedBall`).

On a finite-dimensional real normed space, for a constant `C` depending only on the space, every
ball of radius `r` has a cutoff that is one on it and zero beyond radius `2 r`, with derivative of
norm at most `C r⁻¹` (`TauCeti.exists_cutoff_fderiv_bound`); on the balls of radius `n + 1` these
form smooth compactly supported cutoffs tending to one pointwise with derivatives of norm
`O(1 / n)` (`TauCeti.exists_expanding_cutoff`). For a cutoff `χ` equal to one on the
closed ball of radius `R` and zero beyond radius `2 R`, with `‖Dχ‖ ≤ A` everywhere, and data `u`
with `‖x‖ ‖u x‖ ≤ M` for `R ≤ ‖x‖ ≤ 2 R` and `0 ≤ M`, the product `‖Dχ x‖ ‖u x‖` is at most
`A (M / R)` on the closed ball of radius `2 R` and vanishes outside it
(`TauCeti.norm_fderiv_mul_norm_le_indicator`).

Finally, the space-time cut-offs `(t, x) ↦ χ (s • x) * φ (t, x)` of a function `φ` vanishing outside
a time interval, for a bump `χ` and a small scale `s`, have compact support
(`ContDiffBump.hasCompactSupport_cutoff_mul`). Where `φ` is differentiable at `q`, the derivative
at `q` applied to `(1, w)` is `χ (s • q.2) * φ' (1, w) + φ q * χ' (s • w)`
(`ContDiffBump.fderiv_cutoff_mul_apply`), where `φ'` and `χ'` are the derivatives at `q` and at
`s • q.2`. For `‖s‖ ≤ 1` and bounds `C`, `B`, `D` on `‖φ'‖`, `‖φ q‖` and `‖χ'‖`, this expression,
which is defined without any differentiability, has norm at most `(C + B * D) * (1 + ‖w‖)`
(`ContDiffBump.norm_cutoff_fderiv_le`). With `φ' (1, w)` and `φ q` replaced by arbitrary reals
`c` and `d`, it tends to `c` as `s → 0` (`ContDiffBump.tendsto_cutoff_fderiv_add`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- A product `ψ • g` is `C^k` on the whole space when `ψ` and `g` are `C^k` on an open set `s`
containing the topological support of `ψ`: this is how a cutoff `ψ` globalizes a function given
on `s`. -/
theorem _root_.ContDiffOn.contDiff_smul_of_tsupport_subset {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {k : WithTop ℕ∞} {ψ : E → 𝕜} {g : E → F} {s : Set E}
    (hg : ContDiffOn 𝕜 k g s) (hs : IsOpen s) (hψ : ContDiffOn 𝕜 k ψ s)
    (hψs : tsupport ψ ⊆ s) : ContDiff 𝕜 k (fun x => ψ x • g x) :=
  contDiffOn_univ.1 <| TauCeti.contDiffOn_smul_of_tsupport_subset hψ
    (hg.mono Set.inter_subset_right) hs hψs

end TauCeti

