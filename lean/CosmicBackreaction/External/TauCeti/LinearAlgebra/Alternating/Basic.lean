/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.LinearAlgebra.Alternating.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Coefficient extraction, cyclic invariance and adjacent exchanges for alternating maps

Putting a linear combination `∑ j ∈ s, e j • v j` in place of the `i`-th argument `v i` of an
alternating map, for `i ∈ s`, multiplies its value on `v` by `e i`: every other term of the sum
repeats an argument, so its contribution vanishes. Over a basis, this reads off the `i`-th
coordinate of a vector put in place of the `i`-th basis vector.

An alternating map is unchanged by a permutation of its arguments of sign `1`; in particular, an
alternating map of four arguments is unchanged by a cyclic permutation of its last three
arguments. Conversely, when `2` is invertible, a function of `n + 1` arguments that changes sign
under each exchange of two adjacent arguments vanishes when two of its arguments agree.

## Main results

* `AlternatingMap.map_update_sum_smul`: putting `∑ j ∈ s, e j • v j` in place of `v i`, for
  `i ∈ s`, multiplies the value of an alternating map by `e i`.
* `AlternatingMap.map_perm_of_sign_eq_one`: an alternating map is invariant under a permutation of
  its arguments of sign `1`.
* `AlternatingMap.map_fin_four_cycle`: an alternating map of four arguments is invariant under a
  cyclic permutation of its last three arguments.
* `AlternatingMap.exists_map_eq_units_smul`: if every vector of an injective family `w` is a vector
  of a family `v` indexed by the same finite type, an alternating map takes the same value on `v`
  and on `w` up to sign.
* `TauCeti.apply_eq_zero_of_comp_swap_castSucc_succ_eq_neg`: when `2` is invertible, a function of
  `n + 1` arguments that changes sign under adjacent exchanges vanishes when two arguments agree.
* `AlternatingMap.constLinearEquivOfIsEmpty_symm_apply_nil`: the inverse constant-map equivalence
  evaluates an alternating map indexed by `Fin 0` on the empty tuple.
-/

public section

namespace AlternatingMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Putting the linear combination `∑ j ∈ s, e j • v j` in place of `v i`, for `i ∈ s`, multiplies
the value of an alternating map by `e i`: every other term repeats an argument. -/
@[simp]
theorem map_update_sum_smul [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) {s : Finset ι}
    {i : ι} (hi : i ∈ s) (e : ι → R) :
    f (Function.update v i (∑ j ∈ s, e j • v j)) = e i • f v := by
  rw [f.map_update_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
    rw [f.map_update_smul, f.map_update_self _ hji.symm, smul_zero], f.map_update_smul,
    Function.update_eq_self]

end AlternatingMap

