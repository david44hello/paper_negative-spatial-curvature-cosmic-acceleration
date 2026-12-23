-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Assembly

@[expose] public section

/-!
# The clauses of Theorem 1 for a metric with an intrinsic partner

Everything here is stated for a Mathlib metric `g` and the intrinsic metric `G` that agrees with it. The last
section removes `G`.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

section Closed

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] [ConnectedSpace X] {g : Metric3 X} {G : Riemannian X} {θ φ : X → ℝ}

theorem variance_pos_iff_aux (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) :
    0 < g.variance θ ↔ ∃ x y, θ x ≠ θ y := by
  have hc : Continuous fun x ↦ (θ x - g.mean θ) ^ 2 := (hθ.continuous.sub continuous_const).pow 2
  have h0 : ∀ x, 0 ≤ (θ x - g.mean θ) ^ 2 := fun x ↦ sq_nonneg _
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hθc : θ = fun _ ↦ θ x₀ := funext fun x ↦ hne x x₀
    rw [Metric3.variance, hθc, mean_const hg] at h
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mean_const hg,
      lt_self_iff_false] at h
  · rintro ⟨x, y, hxy⟩
    refine lt_of_le_of_ne (mean_nonneg hg h0) fun h ↦ hxy ?_
    have hz := eq_zero_of_mean_eq_zero hg hc h0 h.symm
    have hx := pow_eq_zero_iff (two_ne_zero) |>.mp (hz x)
    have hy := pow_eq_zero_iff (two_ne_zero) |>.mp (hz y)
    linarith

/-- The components of the gradient vanish at `x` if and only if `dφ = 0` there. -/
theorem gradient_eq_zero_iff (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) :
    (∀ i, g.gradient φ x i = 0) ↔ gradient G φ x = 0 := by
  rw [← gradient_eq hg hφ x]
  constructor
  · intro h; simp [h]
  · intro h i
    obtain ⟨A, hA⟩ := invertible_here x
    rw [← hA] at h
    have h' : ∑ i, g.gradient φ x i • e i = 0 := (map_eq_zero_iff A A.injective).mp h
    have := congrArg (coordProjection i) h'
    simpa [coordProjection, e, Finset.sum_apply, Pi.single_apply] using this

/-- A potential of a function with positive variance has a non-zero gradient somewhere. -/
theorem exists_gradient_ne_zero (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hφ : g.IsPotential θ φ)
    (hvar : 0 < g.variance θ) : ∃ x i, g.gradient φ x i ≠ 0 := by
  have hs := Smooth.of_contMDiff hφ.1
  by_contra h
  push Not at h
  have hz : ∀ x, gradient G φ x = 0 := fun x ↦ (gradient_eq_zero_iff hg hs x).mp (h x)
  have hL : ∀ x, laplacian G φ x = 0 := by
    -- the gradient vanishes identically, so its derivative does
    intro x
    rw [← trace_gradD hg.smooth hs x]
    have : gradient G φ = 0 := funext hz
    have hD : gradD G φ x = 0 := by
      unfold gradD
      rw [this]
      exact congrFun Bundle.covariantDerivativeWithin_zero x
    rw [hD]; simp
  have : g.variance θ = 0 := by
    rw [variance_eq hg hφ]
    simp only [hL, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mean_const hg]
  exact hvar.ne' this

theorem alignment_eq_iff_gap : g.alignment θ φ = 2 / 3 ↔ g.gap θ φ = 0 := by
  unfold Metric3.gap; constructor <;> intro h <;> linarith

theorem theorem_1_1_aux (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) :
    g.alignment θ φ ≤ 2 / 3 ∧ 0 ≤ g.gap θ φ ∧
    (g.alignment θ φ = 2 / 3 ↔ ∀ x, g.shearPotential φ x (here x) = 0) ∧
    (g.alignment θ φ = 2 / 3 ↔
      (∃ x i, g.gradient φ x i ≠ 0) ∧
        ∀ x, g.hessian φ x (here x) = (1 / 3 * g.laplacian φ x) • g.coeff x (here x)) := by
  have hs := Smooth.of_contMDiff hφ.1
  have hd := gap_nonneg hg hφ hvar
  have hS : g.alignment θ φ = 2 / 3 ↔ ∀ x, g.shearPotential φ x (here x) = 0 := by
    rw [alignment_eq_iff_gap, gap_eq_zero_iff hg hφ hvar]
    exact forall_congr' fun x ↦ ((agrees_shear hg hs).eq_zero_iff x).symm
  refine ⟨by unfold Metric3.gap at hd; linarith, hd, hS, hS.trans ?_⟩
  refine ⟨fun h ↦ ⟨exists_gradient_ne_zero hg hθ hφ hvar, fun x ↦ ?_⟩, fun h x ↦ ?_⟩
  · have := h x
    unfold Metric3.shearPotential at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  · unfold Metric3.shearPotential
    have := h.2 x
    unfold Metric3.laplacian at this
    rw [this, sub_self, smul_zero]

theorem theorem_1_2_strict_aux (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) {σ : SymTensor X} (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) :
    g.alignment θ φ < 2 / 3 ∧ 0 < g.gap θ φ ∧ ∃ x, g.shearPotential φ x (here x) ≠ 0 := by
  have hs := Smooth.of_contMDiff hφ.1
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  have hp := mean_form_shear hg hθ hφ hτ ((traceZero_iff hg hA).mp htr) ((momentum_iff hg hθ hτ hA).mp hmom)
  have hne : ¬ ∀ x, shearField G φ x = 0 := by
    intro h
    have hz : formInner G τ (shearField G φ) = fun _ ↦ 0 := funext fun x ↦ by simp [formInner, h x]
    rw [hz, mean_const hg] at hp
    linarith
  have hd : 0 < g.gap θ φ :=
    lt_of_le_of_ne (gap_nonneg hg hφ hvar) fun h ↦ hne ((gap_eq_zero_iff hg hφ hvar).mp h.symm)
  refine ⟨by unfold Metric3.gap at hd; linarith, hd, ?_⟩
  push Not at hne
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun h ↦ hx (((agrees_shear hg hs).eq_zero_iff x).mp h)⟩

/-- The intrinsic form of a York decomposition. -/
theorem york_forms (hg : Agreement3 g G) {σ σL σT : SymTensor X} {τ τL τT : X → Gram Coord3}
    (hτT : SmoothSym τT) (hA : Agrees σ.comp τ) (hL : Agrees σL.comp τL) (hT : Agrees σT.comp τT)
    (hY : g.IsYork σ σL σT) :
    (∀ x, τ x = τL x + τT x) ∧ (∀ x, divTensor G τT x = 0) ∧ TraceZero G τT ∧
      ∃ w : X → Coord3, (tangentBundle X).SmoothSection ⊤ w ∧ ∀ x, τL x = killingField G w x := by
  refine ⟨fun x ↦ (hA.eq_iff (hL.add hT) x).mp (hY.sum x), fun x ↦ linear_ext_here (x := x) fun i ↦ ?_,
    (traceZero_iff hg hT).mp hY.traceFree, ?_⟩
  · rw [← divergence_eq hg hτT hT, hY.transverse]; rfl
  · obtain ⟨W, hW⟩ := hY.longitudinal
    obtain ⟨w, hw, hWw⟩ := exists_field W
    exact ⟨w, hw, fun x ↦ (hL.eq_iff (agrees_killing hg hw hWw) x).mp (hW x)⟩

/-- A divergence-free trace-free form is orthogonal to every `Lw`. -/
theorem mean_transverse_killing (hg : Agreement3 g G) {τ : X → Gram Coord3} (hτ : SmoothSym τ)
    (h0 : TraceZero G τ) (hdiv : ∀ x, divTensor G τ x = 0) {w : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) : g.mean (formInner G τ (killingField G w)) = 0 := by
  rw [mean_eq hg, integral_formInner_killing hg.smooth hτ h0 hw]
  simp [hdiv]

omit [CompactSpace X] [ConnectedSpace X] in
/-- `|a - c b|² = |a|² - 2c a·b + c² |b|²`. -/
theorem formInner_sub_smul (hG : G.SmoothMetric ⊤) (a b : X → Gram Coord3) (c : ℝ) (x : X) :
    formInner G (fun x ↦ a x - c • b x) (fun x ↦ a x - c • b x) x =
      formInner G a a x - 2 * c * formInner G a b x + c ^ 2 * formInner G b b x := by
  have hcomm := formInner_comm hG b a x
  simp only [formInner, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at hcomm ⊢
  rw [hcomm]; ring

/-- `|a + b|² = |a|² + 2 a·b + |b|²`. -/
theorem formInner_add_self (hG : G.SmoothMetric ⊤) (a b : X → Gram Coord3) (x : X) :
    formInner G (fun x ↦ a x + b x) (fun x ↦ a x + b x) x =
      formInner G a a x + 2 * formInner G a b x + formInner G b b x := by
  have hcomm := formInner_comm hG b a x
  simp only [formInner, map_add, add_apply] at hcomm ⊢
  rw [hcomm]; ring

theorem theorem_1_2_aux (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) {σ σL σT : SymTensor X} (htr : g.TraceFree σ)
    (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.mean (g.pairing σL.comp σT.comp) = 0 ∧
    g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) -
      g.mean (g.normSq fun x y ↦ σL.comp x y - (1 / (2 * g.gap θ φ)) • g.shearPotential φ x y) ∧
    2 / 3 * (g.variance θ / (1 - 3 / 2 * g.alignment θ φ)) ≤ g.mean (g.normSq σL.comp) ∧
    g.backreaction θ σ ≤ g.ceiling θ φ - g.mean (g.normSq σT.comp) ∧
    g.ceiling θ φ - g.mean (g.normSq σT.comp) ≤ g.ceiling θ φ ∧
    (g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) ↔
      ∀ x, σL.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
    (g.backreaction θ σ = g.ceiling θ φ ↔
      (∀ x, σL.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
        ∀ x, σT.comp x (here x) = 0) := by
  have hs := Smooth.of_contMDiff hφ.1
  have hd := (theorem_1_2_strict_aux hg hθ hvar hφ htr hmom).2.1
  set d := g.gap θ φ with hd_def
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  obtain ⟨τL, hτL, hL⟩ := exists_form σL
  obtain ⟨τT, hτT, hT⟩ := exists_form σT
  obtain ⟨hsum, hdivT, htrT, w, hw, hLw⟩ := york_forms hg hτT hA hL hT hY
  have hSs := smoothSym_shear hg.smooth hs
  have hLw' : τL = killingField G w := funext hLw
  -- the pairings
  have hTL : g.mean (formInner G τT τL) = 0 := by
    rw [hLw']; exact mean_transverse_killing hg hτT htrT hdivT hw
  have hLT : formInner G τL τT = formInner G τT τL := funext fun x ↦ formInner_comm hg.smooth τL τT x
  have hTS : g.mean (formInner G τT (shearField G φ)) = 0 := by
    rw [← killingField_gradient hg.smooth hs]
    exact mean_transverse_killing hg hτT htrT hdivT (smooth_gradient hg.smooth hs)
  have hS := mean_form_shear hg hθ hφ hτ ((traceZero_iff hg hA).mp htr) ((momentum_iff hg hθ hτ hA).mp hmom)
  have hp : g.mean (formInner G τL (shearField G φ)) = 4 / 3 * g.variance θ := by
    have e1 : formInner G τ (shearField G φ) =
        fun x ↦ formInner G τL (shearField G φ) x + formInner G τT (shearField G φ) x := by
      funext x; simp only [formInner, hsum x, map_add, add_apply]
    rw [e1, mean_add hg (continuous_formInner hg hτL hSs) (continuous_formInner hg hτT hSs), hTS,
      add_zero] at hS
    exact hS
  have hsq := mean_shear_sq hg hφ hvar.ne'
  -- the square of `σ`
  have hsig : g.mean (g.normSq σ.comp) = g.mean (formInner G τL τL) + g.mean (formInner G τT τT) := by
    have e1 : formInner G τ τ = fun x ↦
        (formInner G τL τL x + 2 * formInner G τL τT x) + formInner G τT τT x := by
      funext x
      rw [← formInner_add_self hg.smooth τL τT x]
      simp only [formInner, hsum x]
    rw [normSq_eq hg hA, e1, mean_add hg (f := fun x ↦ formInner G τL τL x + 2 * formInner G τL τT x)
      ((continuous_formInner hg hτL hτL).add (continuous_const.mul (continuous_formInner hg hτL hτT)))
      (continuous_formInner hg hτT hτT), mean_add hg (f' := fun x ↦ 2 * formInner G τL τT x)
      (continuous_formInner hg hτL hτL) (continuous_const.mul (continuous_formInner hg hτL hτT)),
      mean_const_mul hg, hLT, hTL]
    ring
  -- the remainder
  have hR : Agrees (fun x y ↦ σL.comp x y - (1 / (2 * d)) • g.shearPotential φ x y)
      (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x) := hL.sub ((agrees_shear hg hs).smul _)
  have hRs : SmoothSym fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x := hτL.sub (hSs.const_smul _)
  have hr : g.mean (formInner G (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x)
      (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x)) =
      g.mean (formInner G τL τL) - 2 * (1 / (2 * d)) * g.mean (formInner G τL (shearField G φ)) +
        (1 / (2 * d)) ^ 2 * g.mean (formInner G (shearField G φ) (shearField G φ)) := by
    rw [show formInner G (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x)
        (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x) = fun x ↦
        (formInner G τL τL x - 2 * (1 / (2 * d)) * formInner G τL (shearField G φ) x) +
          (1 / (2 * d)) ^ 2 * formInner G (shearField G φ) (shearField G φ) x from
      funext fun x ↦ formInner_sub_smul hg.smooth τL (shearField G φ) _ x,
      mean_add hg (f := fun x ↦ formInner G τL τL x - 2 * (1 / (2 * d)) * formInner G τL (shearField G φ) x)
        (f' := fun x ↦ (1 / (2 * d)) ^ 2 * formInner G (shearField G φ) (shearField G φ) x)
        ((continuous_formInner hg hτL hτL).sub (continuous_const.mul (continuous_formInner hg hτL hSs)))
        (continuous_const.mul (continuous_formInner hg hSs hSs)),
      mean_sub hg (f' := fun x ↦ 2 * (1 / (2 * d)) * formInner G τL (shearField G φ) x)
        (continuous_formInner hg hτL hτL) (continuous_const.mul (continuous_formInner hg hτL hSs)),
      mean_const_mul hg, mean_const_mul hg]
  obtain ⟨hl, hq⟩ := remainder_algebra (t := g.mean (formInner G τT τT)) (K := g.alignment θ φ) rfl hd hsq hp hr
  have hr0 : 0 ≤ g.mean (formInner G (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x)
      (fun x ↦ τL x - (1 / (2 * d)) • shearField G φ x)) := mean_nonneg hg (formInner_nonneg hg.smooth _)
  have ht0 : 0 ≤ g.mean (formInner G τT τT) := mean_nonneg hg (formInner_nonneg hg.smooth _)
  have hid : g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) -
      g.mean (g.normSq fun x y ↦ σL.comp x y - (1 / (2 * d)) • g.shearPotential φ x y) := by
    rw [Metric3.backreaction, Metric3.ceiling, hsig, normSq_eq hg hT, normSq_eq hg hR]
    exact hq
  have hrz : g.mean (g.normSq fun x y ↦ σL.comp x y - (1 / (2 * d)) • g.shearPotential φ x y) = 0 ↔
      ∀ x, σL.comp x (here x) = (1 / (2 * d)) • g.shearPotential φ x (here x) := by
    rw [normSq_eq hg hR, mean_formInner_self_eq_zero hg hRs]
    exact forall_congr' fun x ↦ ((hR.eq_zero_iff x).symm.trans sub_eq_zero)
  have htz : g.mean (g.normSq σT.comp) = 0 ↔ ∀ x, σT.comp x (here x) = 0 := by
    rw [normSq_eq hg hT, mean_formInner_self_eq_zero hg hτT]
    exact forall_congr' fun x ↦ (hT.eq_zero_iff x).symm
  have hr0' : 0 ≤ g.mean (g.normSq fun x y ↦ σL.comp x y - (1 / (2 * d)) • g.shearPotential φ x y) := by
    rw [normSq_eq hg hR]; exact hr0
  have ht0' : 0 ≤ g.mean (g.normSq σT.comp) := by rw [normSq_eq hg hT]; exact ht0
  refine ⟨?_, hid, ?_, by linarith, by linarith, ?_, ?_⟩
  · rw [pairing_eq hg hL hT, hLT, hTL]
  · rw [normSq_eq hg hL]
    change 2 / 3 * (g.variance θ / d) ≤ _
    rw [hl]
    exact le_add_of_nonneg_right hr0
  · rw [← hrz]; constructor <;> intro h <;> linarith
  · rw [← hrz, ← htz]
    constructor
    · intro h; constructor <;> linarith
    · rintro ⟨h1, h2⟩; linarith

theorem theorem_1_3_aux (hg : Agreement3 g G) (hvar : g.variance θ = 0) (σ : SymTensor X) :
    g.backreaction θ σ = -g.mean (g.normSq σ.comp) ∧ -g.mean (g.normSq σ.comp) ≤ 0 := by
  obtain ⟨τ, -, hA⟩ := exists_form σ
  refine ⟨by rw [Metric3.backreaction, hvar]; ring, ?_⟩
  rw [normSq_eq hg hA, neg_nonpos]
  exact mean_nonneg hg (formInner_nonneg hg.smooth τ)

end Closed

end CosmicBackreaction

end
