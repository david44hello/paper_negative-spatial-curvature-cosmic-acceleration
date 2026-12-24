/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.LinearAlgebra.SesquilinearForm.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Symmetry, alternating properties, and diagonal vanishing of sesquilinear maps

Mathlib's `LinearMap.IsAlt.neg` says that an alternating sesquilinear map `ω` is skew-symmetric:
`-ω x y = ω y x`. Conversely, skew symmetry at `y = x` gives `ω x x + ω x x = 0`, so a
skew-symmetric map is alternating as soon as doubling is injective on its values. Nothing else is
asked of the scalars or of the values, so this holds over commutative semirings and for values in
any module that is an additive group. It is a module-valued, semiring form of the reverse
direction of `LinearMap.isAlt_iff_eq_neg_flip`, which is stated for scalar-valued forms over a
`CharZero` integral domain.

For a star-sesquilinear form `a : V →ₗ⋆[R] V →ₗ[R] R` over a commutative star semiring, Mathlib's
`LinearMap.IsSymm` (`∀ u v, starRingEnd R (a u v) = a v u`) is equivalent to the Hermitian
identity `∀ u v, a u v = star (a v u)` (`LinearMap.isSymm_iff_eq_star`).

A sesquilinear form `B` with `B x x = 0` for every `x` is skew-symmetric. If moreover the
involution `σ` moves some `z` with `z - σ z` cancellable, then `B` is zero: the skew symmetry for
`x` and `z • y` gives `(z - σ z) B x y = 0`. This needs no hypothesis on `2`, so in characteristic
two it replaces polarization.

A nonzero `σ`-Hermitian form over a commutative semiring without zero divisors forces `σ` to be
involutive: `σ (σ (B x y)) = B x y` for all `x` and `y`, and scaling `y` by `a` cancels a nonzero
value `B x y`.

## Main results

* `LinearMap.isSymm_iff_eq_star`: `a.IsSymm` holds if and only if `∀ u v, a u v = star (a v u)`.
* `LinearMap.IsAlt.of_neg_eq_flip`: a skew-symmetric sesquilinear map is alternating when doubling
  is injective on its values.
* `LinearMap.IsSymm.involutive_of_ne_zero`: a nonzero `σ`-Hermitian form forces `σ` to be
  involutive.
* `LinearMap.eq_zero_of_forall_apply_self_eq_zero`: over a commutative ring with an involution
  moving some `z` with `z - σ z` cancellable, a sesquilinear form vanishing on the diagonal is
  zero.
-/

public section

namespace LinearMap

namespace IsAlt

/-- A skew-symmetric sesquilinear map is alternating when doubling is injective on its values.
This is the converse of `LinearMap.IsAlt.neg`, and a module-valued, semiring form of the reverse
direction of `LinearMap.isAlt_iff_eq_neg_flip`. -/
theorem of_neg_eq_flip {R R₁ M N : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M]
    [Module R₁ M] [AddCommGroup N] [Module R N] {I₁ I₂ : R₁ →+* R}
    {ω : M →ₛₗ[I₁] M →ₛₗ[I₂] N} (h2 : IsSMulRegular N (2 : ℕ))
    (h : ∀ x y, -ω x y = ω y x) : ω.IsAlt := fun x ↦ by
  apply h2
  simpa only [two_nsmul, smul_zero, h x x] using neg_add_cancel (ω x x)

end IsAlt

end LinearMap
