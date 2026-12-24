/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.ContDiff.Cutoff. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Cutting off a map that is smooth on an open set

Multiplying a map `u` that is `C^n` on an open set `W` by a scalar cutoff `g` that is `C^n` near
every point of a set `U` and vanishes near every point of `U` outside `W` gives a map that is
`C^n` on all of `U` (`TauCeti.contDiffOn_smul_of_eventuallyEq_zero`). This is how a map defined
on a punctured domain is extended across a puncture by a cutoff vanishing near it. The same holds
for a map `C^n` only on a set that is not open, on the part of the domain covered by open sets
where the cutoff vanishes or where the map's domain of smoothness is met
(`TauCeti.contDiffOn_smul_of_eqOn_zero`), in particular when the cutoff is smooth on an open set
containing its closed support (`TauCeti.contDiffOn_smul_of_tsupport_subset`). On a space with smooth
bump functions, a map `C^n` on `W ×ˢ univ` agrees near `x₀ ∈ W` in the first coordinate with a map
`C^n` on the whole product (`ContDiffOn.exists_contDiff_eqOn_ball_prod_univ`). Every derivative
within a set vanishes off the closed support of the function
(`TauCeti.iteratedFDerivWithin_of_notMem_tsupport`). Similarly, if
`φ` is nonzero and `C^n` at every point of the closed support of a `C^n` function `χ`, then
`χ / φ` is `C^n` everywhere (`ContDiff.mul_inv_of_forall_notMem_tsupport`).
A real cutoff vanishing near `0` and equal to `1` on `(c, ∞)` has `c ≥ 0`
(`TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one`).

The cutoff perturbation `x ↦ x + χ x • (f x - x)` is `C^n` when `f` is `C^n` near
`tsupport χ`. Its derivative error is controlled by the value and derivative errors of `f`.

For a cut-off in one linear coordinate `ℓ` of norm at most `1`, the straightening
`p ↦ p + (1 - t χ(ℓ p / ε)) (h p - p)` of a map `h` towards the identity has a derivative term of
order `1 / ε`, coming from the derivative of the weight. When `h` moves `p` by at most `κ |ℓ p|`,
as it does when `h` fixes the hyperplane `ℓ = 0` and has derivative within `κ` of the identity,
this term is at most `κ |u χ'(u)|` with `u = ℓ p / ε`, bounded independently of `ε`. So the
derivative of the straightening is within `κ (1 + B)` of the identity, where `B` bounds
`|u χ'(u)|` (`TauCeti.norm_fderiv_cutoff_perturbation_comp_div_sub_id_le`). When `κ ≤ 1`, moving
`p` by `w (h p - p)` with `|w| ≤ 1` at most doubles `|ℓ p|`
(`TauCeti.abs_apply_add_smul_le_two_mul`).

A `C¹` profile `χ : ℝ → ℝ` with compact support has `|u| |χ'(u)|` bounded and vanishes outside an
interval `(-R, R)` (`TauCeti.exists_abs_mul_abs_deriv_le_and_eq_zero_of_le_abs`), and a profile
vanishing outside `(-R, R)` vanishes at `x / ε` once `R ε ≤ |x|`
(`TauCeti.comp_div_eq_zero_of_mul_le_abs`).

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- A cut-off map `χ • f` is `C^n` on `t` if `t` is covered by an open set `U` on which the cutoff
`χ` vanishes and an open set `V` on which `χ` is `C^n` and whose trace on `t` lies in a set on
which `f` is `C^n`. Unlike `TauCeti.contDiffOn_smul_of_eventuallyEq_zero`, `f` need only be `C^n`
on a set that is not open, such as a closed slab. -/
theorem contDiffOn_smul_of_eqOn_zero {χ : E → 𝕜} {f : E → F} {s t U V : Set E}
    (hχ : ContDiffOn 𝕜 n χ V) (hf : ContDiffOn 𝕜 n f s) (hU : IsOpen U) (hV : IsOpen V)
    (hχU : Set.EqOn χ 0 U) (htV : t ∩ V ⊆ s) (ht : t ⊆ U ∪ V) :
    ContDiffOn 𝕜 n (fun z ↦ χ z • f z) t := by
  refine contDiffOn_of_locally_contDiffOn fun z hz ↦ (ht hz).elim (fun hzU ↦ ?_) fun hzV ↦ ?_
  · refine ⟨U, hU, hzU, (contDiffOn_const (c := (0 : F))).congr fun w hw ↦ ?_⟩
    rw [hχU hw.2, Pi.zero_apply, zero_smul]
  · exact ⟨V, hV, hzV, (hχ.mono Set.inter_subset_right).smul (hf.mono htV)⟩

/-- A cut-off map `χ • f` is `C^n` on `t` when the cutoff is `C^n` on an open set `U` containing
its closed support and `f` is `C^n` on `t ∩ U`. -/
theorem contDiffOn_smul_of_tsupport_subset {χ : E → 𝕜} {f : E → F} {t U : Set E}
    (hχ : ContDiffOn 𝕜 n χ U) (hf : ContDiffOn 𝕜 n f (t ∩ U)) (hU : IsOpen U)
    (hχU : tsupport χ ⊆ U) : ContDiffOn 𝕜 n (fun z ↦ χ z • f z) t :=
  contDiffOn_smul_of_eqOn_zero hχ hf (isClosed_tsupport χ).isOpen_compl hU
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz) subset_rfl
    fun z _ ↦ (em (z ∈ tsupport χ)).elim (fun h ↦ Or.inr (hχU h)) Or.inl

end TauCeti
