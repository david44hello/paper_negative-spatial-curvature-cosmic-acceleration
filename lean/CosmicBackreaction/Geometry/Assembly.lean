-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.TensorBridge
public import CosmicBackreaction.Geometry.York

@[expose] public section

/-!
# Theorem 1 from the integral identities

Averages over the closed manifold, the three numbers `⟨|S|²⟩ = (8/3) Var d`, `⟨σ·S⟩ = (4/3) Var` and
`⟨σT·LW⟩ = 0`, and the algebra of the exact remainder.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

theorem symm_here {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] (x : X) :
    (chartAt Coord3 x).symm (here x) = x :=
  (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)

/-! ### Closure properties of smooth symmetric forms -/

section Forms

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] {τ τ' : X → Gram Coord3}

theorem SmoothSym.sub (h : SmoothSym τ) (h' : SmoothSym τ') : SmoothSym fun x ↦ τ x - τ' x where
  smooth := h.smooth.sub h'.smooth
  symm x u v := by simp only [sub_apply, h.symm x u v, h'.symm x u v]

theorem SmoothSym.const_smul (c : ℝ) (h : SmoothSym τ) : SmoothSym fun x ↦ c • τ x where
  smooth := h.smooth.const_smul c
  symm x u v := by simp only [smul_apply, h.symm x u v]

end Forms

/-! ### The algebra of the exact remainder -/

section Algebra

/-- With `s = (8/3) v d`, `p = (4/3) v` and `r = l - p/d + s/(4d²)` one has `l = (2/3) v/d + r`. -/
theorem remainder_algebra {v K d l t s p r : ℝ} (hd : d = 1 - 3 / 2 * K) (hd0 : 0 < d)
    (hs : s = 8 / 3 * v * d) (hp : p = 4 / 3 * v)
    (hr : r = l - 2 * (1 / (2 * d)) * p + (1 / (2 * d)) ^ 2 * s) :
    l = 2 / 3 * (v / d) + r ∧ 2 / 3 * v - (l + t) = -K / d * v - t - r := by
  have hK : K = 2 / 3 * (1 - d) := by linarith
  have h1 : l = 2 / 3 * (v / d) + r := by
    rw [hr, hs, hp]
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hK]
  field_simp
  ring

end Algebra

section Closed

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] [ConnectedSpace X] {g : Metric3 X} {G : Riemannian X}

/-! ### Averages -/

theorem volume_real_pos (hg : Agreement3 g G) : 0 < G.volumeMeasure.real univ := by
  have := finite_volume hg.smooth
  have : G.volumeMeasure.IsOpenPosMeasure := hg.smooth.isOpenPosMeasure
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)

theorem mean_eq (hg : Agreement3 g G) (f : X → ℝ) :
    g.mean f = (G.volumeMeasure.real univ)⁻¹ * ∫ x, f x ∂G.volumeMeasure := by
  rw [Metric3.mean, hg.vol, average_eq, smul_eq_mul]

theorem integral_eq_mean (hg : Agreement3 g G) (f : X → ℝ) :
    ∫ x, f x ∂G.volumeMeasure = G.volumeMeasure.real univ * g.mean f := by
  rw [mean_eq hg, mul_inv_cancel_left₀ (volume_real_pos hg).ne']

theorem integrable_of_continuous (hg : Agreement3 g G) {f : X → ℝ} (hf : Continuous f) :
    Integrable f G.volumeMeasure := by
  have := finite_volume hg.smooth
  exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_add (hg : Agreement3 g G) {f f' : X → ℝ} (hf : Continuous f) (hf' : Continuous f') :
    g.mean (fun x ↦ f x + f' x) = g.mean f + g.mean f' := by
  rw [mean_eq hg, mean_eq hg, mean_eq hg, integral_add (integrable_of_continuous hg hf)
    (integrable_of_continuous hg hf'), mul_add]

theorem mean_sub (hg : Agreement3 g G) {f f' : X → ℝ} (hf : Continuous f) (hf' : Continuous f') :
    g.mean (fun x ↦ f x - f' x) = g.mean f - g.mean f' := by
  rw [mean_eq hg, mean_eq hg, mean_eq hg, integral_sub (integrable_of_continuous hg hf)
    (integrable_of_continuous hg hf'), mul_sub]

theorem mean_const_mul (hg : Agreement3 g G) (c : ℝ) (f : X → ℝ) :
    g.mean (fun x ↦ c * f x) = c * g.mean f := by
  rw [mean_eq hg, mean_eq hg, integral_const_mul]; ring

theorem mean_const (hg : Agreement3 g G) (c : ℝ) : g.mean (fun _ ↦ c) = c := by
  rw [mean_eq hg, integral_const, smul_eq_mul, inv_mul_cancel_left₀ (volume_real_pos hg).ne']

theorem mean_nonneg (hg : Agreement3 g G) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ g.mean f := by
  rw [mean_eq hg]
  exact mul_nonneg (inv_nonneg.mpr (volume_real_pos hg).le) (integral_nonneg hf)

theorem eq_zero_of_mean_eq_zero (hg : Agreement3 g G) {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (h : g.mean f = 0) : ∀ x, f x = 0 :=
  eq_zero_of_integral_eq_zero hg.smooth hf h0 (by rw [integral_eq_mean hg, h, mul_zero])

/-! ### Forms in the averages -/

theorem continuous_formInner (hg : Agreement3 g G) {τ τ' : X → Gram Coord3} (hτ : SmoothSym τ)
    (hτ' : SmoothSym τ') : Continuous (formInner G τ τ') :=
  (smooth_formInner hg.smooth hτ hτ').continuous

theorem mean_formInner_self_eq_zero (hg : Agreement3 g G) {τ : X → Gram Coord3} (hτ : SmoothSym τ) :
    g.mean (formInner G τ τ) = 0 ↔ ∀ x, τ x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · exact (formInner_self_eq_zero hg.smooth τ x).mp
      (eq_zero_of_mean_eq_zero hg (continuous_formInner hg hτ hτ) (formInner_nonneg hg.smooth τ) h x)
  · have : formInner G τ τ = fun _ ↦ 0 := funext fun x ↦ (formInner_self_eq_zero hg.smooth τ x).mpr (h x)
    rw [this, mean_const hg]

omit [CompactSpace X] [ConnectedSpace X] in
theorem normSq_eq (hg : Agreement3 g G) {T : Components X} {τ : X → Gram Coord3} (h : Agrees T τ) :
    g.normSq T = formInner G τ τ := funext fun x ↦ h.pairing hg h x

omit [CompactSpace X] [ConnectedSpace X] in
theorem pairing_eq (hg : Agreement3 g G) {T T' : Components X} {τ τ' : X → Gram Coord3} (h : Agrees T τ)
    (h' : Agrees T' τ') : g.pairing T T' = formInner G τ τ' := funext fun x ↦ h.pairing hg h' x

omit [CompactSpace X] [ConnectedSpace X] in
/-- Two linear forms that agree on the coordinate vectors at `x` are equal. -/
theorem linear_ext_here {x : X} {α β : Coord3 →L[ℝ] ℝ}
    (h : ∀ i, α (diff (chartAt Coord3 x).symm (here x) (e i)) =
      β (diff (chartAt Coord3 x).symm (here x) (e i))) : α = β := by
  obtain ⟨A, hA⟩ := invertible_here x
  have key : α ∘L diff (chartAt Coord3 x).symm (here x) = β ∘L diff (chartAt Coord3 x).symm (here x) := by
    ext v
    rw [apply_sum_coords, apply_sum_coords (β ∘L _)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (coordProjection i v * ·) (h i)
  ext v
  have := DFunLike.congr_fun key (A.symm v)
  rw [← hA] at this
  simpa using this

theorem traceZero_iff (hg : Agreement3 g G) {σ : SymTensor X} {τ : X → Gram Coord3} (h : Agrees σ.comp τ) :
    g.TraceFree σ ↔ TraceZero G τ := by
  refine forall_congr' fun x ↦ ?_
  rw [h.trace hg (here_mem_target x), symm_here]

theorem momentum_iff (hg : Agreement3 g G) {θ : X → ℝ} (hθ : Smooth ⊤ θ) {σ : SymTensor X}
    {τ : X → Gram Coord3} (hτ : SmoothSym τ) (h : Agrees σ.comp τ) :
    g.MomentumConstraint θ σ ↔ ∀ x, divTensor G τ x = (2 / 3 : ℝ) • diff θ x := by
  refine forall_congr' fun x ↦ ⟨fun H ↦ linear_ext_here (x := x) fun i ↦ ?_, fun H i ↦ ?_⟩
  · rw [← divergence_eq hg hτ h, H i, partial_eq_diff hθ]; rfl
  · rw [divergence_eq hg hτ h, H, partial_eq_diff hθ]; rfl

/-! ### The potential -/

section Potential

variable {θ φ : X → ℝ}

theorem mean_laplacian (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) : g.mean (laplacian G φ) = 0 := by
  rw [mean_eq hg, integral_laplacian_eq_zero (hg.smooth.of_le le_top) (hφ.of_le le_top), mul_zero]

theorem continuous_laplacian (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) : Continuous (laplacian G φ) := by
  have h : Smooth ⊤ (laplacian G φ) := fun x ↦
    SmoothWithin.laplacian (n := ⊤) uniqueDiffOnLeaves_univ (mem_univ x) (hg.smooth x) (hφ x)
  exact h.continuous

/-- For a potential `φ` of `θ`: `Δφ = θ - ⟨θ⟩` for the intrinsic Laplacian. -/
theorem potential_eq (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) (x : X) :
    laplacian G φ x = θ x - g.mean θ := by
  rw [← laplacian_eq hg (Smooth.of_contMDiff hφ.1)]
  exact hφ.2 x

theorem variance_eq (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) :
    g.variance θ = g.mean fun x ↦ laplacian G φ x ^ 2 := by
  rw [Metric3.variance]
  exact congrArg g.mean (funext fun x ↦ by rw [potential_eq hg hφ])

/-- `⟨|S|²⟩ = (8/3) Var(θ) d`. -/
theorem mean_shear_sq (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) (hvar : g.variance θ ≠ 0) :
    g.mean (formInner G (shearField G φ) (shearField G φ)) = 8 / 3 * g.variance θ * g.gap θ φ := by
  have hs := Smooth.of_contMDiff hφ.1
  have h1 : g.mean (g.ricciGradient φ) = g.alignment θ φ * g.variance θ := by
    rw [Metric3.alignment, div_mul_cancel₀ _ hvar]
  have h2 : g.ricciGradient φ = fun x ↦ G.ricci x (gradient G φ x) (gradient G φ x) :=
    funext fun x ↦ ricciGradient_eq hg hs x
  rw [mean_eq hg, integral_shear_sq hg.smooth hs, integral_eq_mean hg, integral_eq_mean hg, ← variance_eq hg hφ,
    ← h2, h1, Metric3.gap]
  have := (volume_real_pos hg).ne'
  field_simp
  ring

/-- `⟨τ·S⟩ = (4/3) Var(θ)` for every smooth symmetric trace-free `τ` with `div τ = ⅔ dθ`. -/
theorem mean_form_shear (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hφ : g.IsPotential θ φ)
    {τ : X → Gram Coord3} (hτ : SmoothSym τ) (h0 : TraceZero G τ)
    (hdiv : ∀ x, divTensor G τ x = (2 / 3 : ℝ) • diff θ x) :
    g.mean (formInner G τ (shearField G φ)) = 4 / 3 * g.variance θ := by
  have hs := Smooth.of_contMDiff hφ.1
  have h1 : g.mean (fun x ↦ θ x * laplacian G φ x) = g.variance θ := by
    have e1 : (fun x ↦ θ x * laplacian G φ x) =
        fun x ↦ laplacian G φ x ^ 2 + g.mean θ * laplacian G φ x := by
      funext x
      have := potential_eq hg hφ x
      rw [this]; ring
    have hc := continuous_laplacian hg hs
    rw [e1, mean_add hg (f := fun x ↦ laplacian G φ x ^ 2) (f' := fun x ↦ g.mean θ * laplacian G φ x)
      (hc.pow 2) (continuous_const.mul hc), mean_const_mul hg, mean_laplacian hg hs, ← variance_eq hg hφ]
    ring
  have h2 : ∀ x, divTensor G τ x (gradient G φ x) = 2 / 3 * diff θ x (gradient G φ x) := fun x ↦ by
    rw [hdiv]; rfl
  rw [mean_eq hg, ← killingField_gradient hg.smooth hs,
    integral_formInner_killing hg.smooth hτ h0 (smooth_gradient hg.smooth hs)]
  simp_rw [h2]
  rw [integral_const_mul, integral_diff_gradient hg.smooth hθ hs, integral_eq_mean hg, h1]
  have := (volume_real_pos hg).ne'
  field_simp
  ring

theorem gap_nonneg (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) (hvar : 0 < g.variance θ) :
    0 ≤ g.gap θ φ := by
  have h := mean_nonneg hg (formInner_nonneg hg.smooth (shearField G φ))
  rw [mean_shear_sq hg hφ hvar.ne'] at h
  by_contra hneg
  have := mul_neg_of_pos_of_neg (by positivity : 0 < 8 / 3 * g.variance θ) (not_le.mp hneg)
  linarith

theorem gap_eq_zero_iff (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) (hvar : 0 < g.variance θ) :
    g.gap θ φ = 0 ↔ ∀ x, shearField G φ x = 0 := by
  rw [← mean_formInner_self_eq_zero hg (smoothSym_shear hg.smooth (Smooth.of_contMDiff hφ.1)),
    mean_shear_sq hg hφ hvar.ne']
  constructor
  · intro h; rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)

end Potential

end Closed

end CosmicBackreaction

end
