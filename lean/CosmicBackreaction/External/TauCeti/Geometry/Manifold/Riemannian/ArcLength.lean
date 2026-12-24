/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.ArcLength. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Arc-length reparametrization of regular Riemannian curves

Every regular `C¹` curve on a compact interval admits a unit-speed forward reparametrization,
whether it is `C¹` on an open parameter set containing the interval or only within the interval
itself. The new parameter is the accumulated Riemannian speed

`s(t) = ∫ r in a..t, ‖γ'(r)‖`.

Extending the speed by constants outside `[a, b]` makes `s` a `C¹` increasing bijection of `ℝ`
with positive derivative. Its inverse `ψ` is `C¹`, with derivative the reciprocal speed, and
the chain rule then gives `‖(γ ∘ ψ)'‖ = 1`. Besides unit speed, the theorems record the inverse
identities, endpoint values, monotonicity, and invariance of `Manifold.pathELength`, making the
results usable without unfolding their construction.

The first part of the file computes lengths from speeds: the length of a `C¹` curve is the integral
of its speed, a curve of constant speed `C` on `(a, b)` has length `C * (b - a)`, and the length
`L` and energy `E` over `[a, b]` satisfy the Cauchy–Schwarz bound `L ^ 2 ≤ 2 * (b - a) * E`, so
that energy less than `(b - a) / 2` forces length less than `b - a`.

## Main results

* `TauCeti.Manifold.pathELength_eq_setLIntegral_enorm_curveVelocity_Icc` and its `Ioo` variant:
  the Riemannian length of any curve is the integral of its speed.
* `ContMDiffOn.continuousOn_norm_curveVelocityWithin`: the speed of a `C¹` curve is continuous on
  a parameter set with unique derivatives, and `ContMDiffOn.continuousOn_norm_curveVelocity` is
  its open-set case.
* `ContMDiffAt.continuousAt_norm_curveVelocity`: speed is continuous at each `C¹` parameter.
* `TauCeti.Manifold.norm_curveVelocity_eq_Icc_of_Ioo` and
  `TauCeti.Manifold.norm_curveVelocity_eq_Icc_of_totalSpaceMk_eq`: a curve that is `C¹` at every
  point of `[a, b]` (`a < b`) and has constant speed `C` on `(a, b)` has constant speed `C` on
  `[a, b]`, and the same transfers to any `C^k` (`1 ≤ k`) extension agreeing in the tangent bundle.
* `ContMDiffOn.setLIntegral_enorm_curveVelocity_lt_top`: a `C¹` curve on an open parameter set
  has finite length on every compact subset of it.
* `TauCeti.Manifold.eventually_pathELength_ne_top_of_contMDiffAt`: a jointly `C¹` family
  along a compact interval has finite length for all nearby parameters.
* `ContMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin`: the Riemannian length of a
  `C¹` curve over a compact interval is the integral of its speed.
* `ContMDiff.integral_eq_intervalIntegral_norm_curveVelocity_smul`: integrals against the image of
  the speed-weighted Lebesgue measure on `(a, b]` under a `C¹` curve `γ` are integrals over
  `[a, b]` of the composite with `γ`, weighted by the speed.
* `TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq`: a curve of constant speed `C` on
  `(a, b)` has length `C * (b - a)`.
* `TauCeti.Manifold.pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable`: the length `L` and
  the energy `E` of a curve with square-integrable speed over `[a, b]` satisfy
  `L ^ 2 ≤ 2 * (b - a) * E`; `ContMDiffOn.pathELength_le_ofReal_sqrt_energy` is the `C¹` case.
* `TauCeti.Manifold.pathELength_lt_of_energy_lt_of_intervalIntegrable`: energy less than
  `(b - a) * v ^ 2 / 2` forces length less than `v * (b - a)` for a nonnegative speed `v`.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.intervalIntegrable_norm_curveVelocity_sq`,
  `TauCeti.Manifold.IsPiecewiseContMDiffOn.pathELength_le_ofReal_sqrt_energy`, and
  `TauCeti.Manifold.IsPiecewiseContMDiffOn.pathELength_lt_of_energy_lt` apply the speed and
  energy estimates to piecewise `C¹` paths.
* `TauCeti.Manifold.exists_unit_speed_reparametrization`: a regular curve, `C¹` on an open set
  containing `[a, b]`, has a `C¹`, unit-speed reparametrization on the interval from zero to its
  length.
* `TauCeti.Manifold.exists_unit_speed_reparametrization_Icc`: the same for a curve which is only
  `C¹` within `[a, b]`, with velocities read within the parameter intervals.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Proposition 2.49(a).
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §12, for the
  comparison of length and energy.
* The proof is adapted from `LeeLib/Ch02/ArcLengthReparametrization.lean` in the Apache-2.0
  [`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture)
  repository, revision `24f32e4d600878bfaac6bc2f2f9324175571c321`. This version works at the
  `C¹` regularity of the theorem and uses Mathlib's Riemannian bundle and path-length APIs.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Length as the integral of speed -/

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A curve whose Riemannian speed is `C` on the open interval `(a, b)` has length `C * (b - a)`
from `a` to `b`. No regularity of the curve is assumed, and its velocities at `a` and `b` play no
role. -/
theorem pathELength_eq_of_norm_curveVelocity_eq {γ : ℝ → M} {a b C : ℝ}
    (h : ∀ t ∈ Ioo a b, ‖curveVelocity I γ t‖ = C) :
    Manifold.pathELength I γ a b = ENNReal.ofReal C * ENNReal.ofReal (b - a) := by
  have key : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ = ENNReal.ofReal C := fun t ht ↦ by
    rw [← h t ht, ofReal_norm, curveVelocity_apply]
    rfl
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, setLIntegral_congr_fun measurableSet_Ioo key,
    setLIntegral_const, Real.volume_Ioo]

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A curve with unit Riemannian speed on the open interval `(a, b)` has length `b - a` from `a`
to `b`. -/
theorem pathELength_eq_of_norm_curveVelocity_eq_one {γ : ℝ → M} {a b : ℝ}
    (h : ∀ t ∈ Ioo a b, ‖curveVelocity I γ t‖ = 1) :
    Manifold.pathELength I γ a b = ENNReal.ofReal (b - a) := by
  simpa only [ENNReal.ofReal_one, one_mul] using pathELength_eq_of_norm_curveVelocity_eq h

/-! ### Length and energy -/

/-! ### Unit-speed reparametrization -/

end TauCeti.Manifold

end
