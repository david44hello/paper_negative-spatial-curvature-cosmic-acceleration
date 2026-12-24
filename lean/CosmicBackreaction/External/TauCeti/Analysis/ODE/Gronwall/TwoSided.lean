/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.ODE.Gronwall.TwoSided. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.ODE.Gronwall

/-!
# Grönwall bounds in both time directions

Mathlib's `gronwallBound` controls a curve forward from the left endpoint. Here the initial
point may be anywhere in a closed interval: an affine time change gives the exact same bound
with elapsed time `|t - t₀|`. The derivative may be taken within the closed interval, so no
extension beyond its endpoints is required. There are no completeness or sign assumptions.

## Main results

* `TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le`: a norm bound from any reference time.
* `TauCeti.norm_sub_le_gronwallBound_of_linearODE`: comparison of two linear trajectories.
* `TauCeti.gronwallBound_zero_le_mul_exp`: an explicit zero-initial-value estimate.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public section

open Set Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative norm bound on `[a,b]` controls the curve from any initial point
`t₀ ∈ [a,b]` in both time directions. No sign assumptions on the three constants
are needed for the exact Grönwall bound. -/
theorem norm_le_gronwallBound_of_norm_derivWithin_le
    {f f' : ℝ → E} {a b t₀ δ K ε : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hinit : ‖f t₀‖ ≤ δ)
    (hbound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ gronwallBound δ K ε |t - t₀| := by
  intro t ht
  let r := |t - t₀|
  obtain ⟨σ, hσ, hend, hmap⟩ : ∃ σ : ℝ, |σ| = 1 ∧ t₀ + σ * r = t ∧
      MapsTo (fun s ↦ t₀ + σ * s) (Icc 0 r) (Icc a b) := by
    rcases le_total t₀ t with h | h
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · dsimp [r]; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · intro s hs
        dsimp [r] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
        constructor <;> dsimp <;> linarith [ht₀.1, ht.2, hs.1, hs.2]
    · refine ⟨-1, by norm_num, ?_, ?_⟩
      · dsimp [r]; rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · intro s hs
        dsimp [r] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs
        constructor <;> dsimp <;> linarith [ht.1, ht₀.2, hs.1, hs.2]
  let φ : ℝ → ℝ := fun s ↦ t₀ + σ * s
  have hφ : ∀ s, HasDerivAt φ σ s := fun s ↦ by
    simpa [φ] using ((hasDerivAt_id s).const_mul σ).const_add t₀
  have hd : ∀ s ∈ Icc 0 r,
      HasDerivWithinAt (f ∘ φ) (σ • f' (φ s)) (Icc 0 r) s :=
    fun s hs ↦ (hf' (φ s) (hmap hs)).scomp s (hφ s).hasDerivWithinAt hmap
  have hr : ∀ s ∈ Ico 0 r,
      HasDerivWithinAt (f ∘ φ) (σ • f' (φ s)) (Ici s) s := by
    intro s hs
    exact (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hb : ∀ s ∈ Ico 0 r, ‖σ • f' (φ s)‖ ≤ K * ‖(f ∘ φ) s‖ + ε := by
    intro s hs
    simpa only [norm_smul, Real.norm_eq_abs, hσ, one_mul, Function.comp_apply] using
      hbound (φ s) (hmap ⟨hs.1, hs.2.le⟩)
  have hi : ‖(f ∘ φ) 0‖ ≤ δ := by simpa [φ] using hinit
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs ↦ (hd s hs).continuousWithinAt) hr hi hb r ⟨abs_nonneg _, le_rfl⟩
  simpa only [Function.comp_apply, φ, hend, sub_zero] using hg

end TauCeti
