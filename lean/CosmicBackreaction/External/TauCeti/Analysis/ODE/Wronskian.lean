/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.ODE.Wronskian. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# The Wronskian of a scalar second-order linear equation

For two solutions `φ`, `ψ` of the equation `f'' = q f` on a preconnected open subset of `ℝ` or
`ℂ`, with values in a normed commutative algebra and without a first-order term, the Wronskian
`ψ φ' - φ ψ'` has derivative `ψ q φ - φ q ψ = 0`, so it is constant. For the fundamental pair of
global solutions with `φ(a) = 0`, `φ'(a) = 1` and `ψ(a) = 1` it is identically one.

For an equation in Sturm–Liouville form `(p f')' + q f = 0`, written out as
`p f'' + p' f' + q f = 0`, the product `p (f g' - f' g)` of `p` with the Wronskian of two
solutions has derivative `(q₁ - q₂) f g` when `f` solves the equation with `q₁` and `g` with
`q₂` (Lagrange's identity). For a common `q` this is Abel's identity: `p (f g' - f' g)` is
constant on every open preconnected set where both solve the equation. Only the values of `p'` and
`q` at the points of the set enter, so no regularity of `q` is needed, and `p` may vanish.

With a first-order term, Abel's identity holds pointwise over any nontrivially normed field: if
`f` and `g` satisfy `y'' + p y' + q y = 0` at a point `t`, the Wronskian `f g' - f' g` has
derivative `-p (f g' - f' g)` at `t`. For `P y'' + Q y' + R y = 0` at a point `t`, where the
scalars `P`, `Q`, `R` are the coefficients evaluated at `t` and `P ≠ 0`, this gives
`-(Q / P) (f g' - f' g)`.

## Main results

* `DifferentiableAt.eq_and_eq_of_wronskian_ne_zero`: coefficient uniqueness for constant
  linear combinations agreeing near a point with nonzero Wronskian.
* `TauCeti.wronskian_eq_of_hasDerivAt`: the Wronskian of two solutions of `f'' = q f` on a
  preconnected open set is constant.
* `TauCeti.wronskian_eq_of_iteratedDeriv_eq_mul`: the same for `C²` solutions, with the equation
  written with `iteratedDeriv 2` and the Wronskian with `deriv`.
* `TauCeti.wronskian_eq_one_of_hasDerivAt`: the Wronskian of the fundamental pair is one.
* `TauCeti.hasDerivAt_mul_wronskian_of_sturmLiouville`: Lagrange's identity
  `(p (f g' - f' g))' = (q₁ - q₂) f g` for the expanded Sturm–Liouville equation.
* `TauCeti.mul_wronskian_eq_of_sturmLiouville`: Abel's identity, `p (f g' - f' g)` is constant on
  an open preconnected set.
* `TauCeti.wronskian_ne_zero_of_sturmLiouville`: if `p (f g' - f' g)` is nonzero at one point of
  such a set, the Wronskian `f g' - f' g` vanishes nowhere on it.
* `HasDerivAt.wronskian_of_secondOrderLinearEquation`: Abel's identity at a point, for
  `y'' + p y' + q y = 0`.
* `DifferentiableAt.hasDerivAt_wronskian_of_secondOrderLinearEquation`: Abel's identity at a
  point `t` for `P y'' + Q y' + R y = 0` with scalar coefficients `P ≠ 0`, `Q`, `R` (the
  coefficients evaluated at `t`), written with `deriv`.

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §3.7 (Abel's identity)
  and Ch. 5 (Sturm–Liouville equations and Lagrange's identity).
-/

public section

open Set Topology

namespace TauCeti

variable {𝕜 : Type*}

section RCLike

variable {𝔸 : Type*} [RCLike 𝕜] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
  {q φ φ' ψ ψ' u w : 𝕜 → 𝔸} {s : Set 𝕜}

/-- The Wronskian `ψ φ' - φ ψ'` of two solutions of `f'' = q f` on a preconnected open set `s`
of `ℝ` or `ℂ` is constant on `s`. -/
theorem wronskian_eq_of_hasDerivAt (hs : IsOpen s) (hs' : IsPreconnected s)
    (hφ : ∀ t ∈ s, HasDerivAt φ (φ' t) t) (hφ' : ∀ t ∈ s, HasDerivAt φ' (q t * φ t) t)
    (hψ : ∀ t ∈ s, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t ∈ s, HasDerivAt ψ' (q t * ψ t) t)
    {t a : 𝕜} (ht : t ∈ s) (ha : a ∈ s) :
    ψ t * φ' t - φ t * ψ' t = ψ a * φ' a - φ a * ψ' a := by
  have hderiv (r : 𝕜) (hr : r ∈ s) : HasDerivAt (fun r ↦ ψ r * φ' r - φ r * ψ' r) 0 r :=
    (((hψ r hr).mul (hφ' r hr)).sub ((hφ r hr).mul (hψ' r hr))).congr_deriv (by ring)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hderiv r hr).deriv) ht ha

/-- The Wronskian `ψ φ' - φ ψ'` of the fundamental pair of solutions of `f'' = q f` at `a`, with
`φ(a) = 0`, `φ'(a) = 1` and `ψ(a) = 1`, is identically one. The value `ψ'(a)` is irrelevant,
since it is multiplied by `φ(a) = 0`. -/
theorem wronskian_eq_one_of_hasDerivAt {a : 𝕜}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (q t * φ t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t, HasDerivAt ψ' (q t * ψ t) t)
    (hφa : φ a = 0) (hφ'a : φ' a = 1) (hψa : ψ a = 1) (t : 𝕜) :
    ψ t * φ' t - φ t * ψ' t = 1 := by
  rw [wronskian_eq_of_hasDerivAt isOpen_univ isPreconnected_univ (fun t _ ↦ hφ t)
    (fun t _ ↦ hφ' t) (fun t _ ↦ hψ t) (fun t _ ↦ hψ' t) (mem_univ t) (mem_univ a), hφa, hφ'a,
    hψa]
  ring

end RCLike

end TauCeti
