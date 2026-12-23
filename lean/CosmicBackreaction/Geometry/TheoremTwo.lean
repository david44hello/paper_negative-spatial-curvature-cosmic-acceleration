-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Divergence

@[expose] public section

/-!
# Theorems 2, 3 and 7 for a metric with an intrinsic partner
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

/-! ### Numbers -/

/-- `x ↦ x/(1 + (3/2) x)` is monotone, in the form used for the spectral-gap ceiling. -/
theorem ceiling_mono {K x v : ℝ} (hv : 0 ≤ v) (hK : 0 < 1 - 3 / 2 * K) (hx : -K ≤ x) (hx0 : 0 ≤ x) :
    -K / (1 - 3 / 2 * K) * v ≤ x / (1 + 3 / 2 * x) * v := by
  refine mul_le_mul_of_nonneg_right ?_ hv
  rw [div_le_div_iff₀ hK (by positivity)]
  nlinarith

/-- **The threshold of Theorem 5 (1), an equivalence of numbers.** -/
theorem threshold_iff {K V M : ℝ} (hK : K < 2 / 3) (hM : M < 2 / 3 * V) :
    M < -K / (1 - 3 / 2 * K) * V ↔ M / (V - 3 / 2 * M) < -K := by
  have h1 : 0 < 1 - 3 / 2 * K := by linarith
  have h2 : 0 < V - 3 / 2 * M := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1, div_lt_iff₀ h2]
  constructor <;> intro h <;> linarith

/-- From `0 ≤ l - 2c p + c² s` with `s = (8/3) v d`, `p = (4/3) v (1 + J)`: the bound of Theorem 7. -/
theorem sourced_algebra {v d J l t s p : ℝ} (hv : 0 < v) (hd : 0 < d) (hs : s = 8 / 3 * v * d)
    (hp : p = 4 / 3 * v * (1 + J)) (h : ∀ c : ℝ, 0 ≤ l - 2 * c * p + c ^ 2 * s) :
    2 / 3 * v - (l + t) ≤ 2 / 3 * (1 - (1 + J) ^ 2 / d) * v - t := by
  have h1 := h ((1 + J) / (2 * d))
  have h2 : l - 2 * ((1 + J) / (2 * d)) * p + ((1 + J) / (2 * d)) ^ 2 * s = l - 2 / 3 * ((1 + J) ^ 2 / d) * v := by
    rw [hs, hp]; field_simp; ring
  rw [h2] at h1
  linarith

section Closed

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] [ConnectedSpace X] {g : Metric3 X} {G : Riemannian X} {θ φ : X → ℝ}

theorem mean_mono (hg : Agreement3 g G) {f f' : X → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ x, f x ≤ f' x) : g.mean f ≤ g.mean f' := by
  have := mean_nonneg hg (f := fun x ↦ f' x - f x) fun x ↦ sub_nonneg.mpr (h x)
  rw [mean_sub hg hf' hf] at this
  linarith

theorem continuous_diff_gradient (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hφ : Smooth ⊤ φ) :
    Continuous fun x ↦ diff θ x (gradient G φ x) :=
  Smooth.continuous (n := ⊤) fun x ↦ Bundle.smoothSectionWithin_one.mp
    ((SmoothWithin.smoothSectionWithin_dual_diffWithin (n := ⊤) (hθ x) uniqueDiffOnLeaves_univ
      (mem_univ x)).clm_apply (smooth_gradient hg.smooth hφ x))

omit [CompactSpace X] [ConnectedSpace X] in
theorem continuous_ricciGradient (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) : Continuous (g.ricciGradient φ) := by
  rw [show g.ricciGradient φ = fun x ↦ G.ricci x (gradient G φ x) (gradient G φ x) from
    funext fun x ↦ ricciGradient_eq hg hφ x]
  exact Smooth.continuous (n := 0) fun x ↦ Bundle.smoothSectionWithin_one.mp
    ((((Bundle.SmoothFiberMetricWithin.smoothSectionWithin_ricciWithin 0 ((hg.smooth x).of_le le_top)
      (mem_univ x) uniqueDiffOnLeaves_univ).clm_apply ((smooth_gradient hg.smooth hφ x).of_le le_top)).clm_apply
      ((smooth_gradient hg.smooth hφ x).of_le le_top)))

/-- `⟨dφ(∇φ)⟩ = -⟨φ Δφ⟩`. -/
theorem mean_diff_gradient (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hφ : Smooth ⊤ φ) :
    g.mean (fun x ↦ diff θ x (gradient G φ x)) = -g.mean fun x ↦ θ x * laplacian G φ x := by
  rw [mean_eq hg, mean_eq hg, integral_diff_gradient hg.smooth hθ hφ, mul_neg]

/-- `⟨|S|²⟩ = (8/3) Var(θ) - 4 ⟨Ric(∇φ, ∇φ)⟩`, also for `Var(θ) = 0`. -/
theorem mean_shear_sq' (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) :
    g.mean (formInner G (shearField G φ) (shearField G φ)) =
      8 / 3 * g.variance θ - 4 * g.mean (g.ricciGradient φ) := by
  have hs := Smooth.of_contMDiff hφ.1
  have h2 : g.ricciGradient φ = fun x ↦ G.ricci x (gradient G φ x) (gradient G φ x) :=
    funext fun x ↦ ricciGradient_eq hg hs x
  rw [mean_eq hg, integral_shear_sq hg.smooth hs, integral_eq_mean hg, integral_eq_mean hg, ← variance_eq hg hφ,
    ← h2]
  have := (volume_real_pos hg).ne'
  field_simp

/-- The averages behind every bound for the shear: for a York decomposition `τ = τL + τT` one has
`⟨|τ|²⟩ = ⟨|τL|²⟩ + ⟨|τT|²⟩`, `⟨τL·S⟩ = ⟨τ·S⟩` and `0 ≤ ⟨|τL - c S|²⟩`. -/
theorem york_averages (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {τ τL τT : X → Gram Coord3}
    (hτL : SmoothSym τL) (hτT : SmoothSym τT) (hsum : ∀ x, τ x = τL x + τT x)
    (hdivT : ∀ x, divTensor G τT x = 0) (htrT : TraceZero G τT) {w : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) (hLw : ∀ x, τL x = killingField G w x) :
    g.mean (formInner G τ τ) = g.mean (formInner G τL τL) + g.mean (formInner G τT τT) ∧
    g.mean (formInner G τL (shearField G φ)) = g.mean (formInner G τ (shearField G φ)) ∧
    ∀ c : ℝ, 0 ≤ g.mean (formInner G τL τL) - 2 * c * g.mean (formInner G τL (shearField G φ)) +
      c ^ 2 * g.mean (formInner G (shearField G φ) (shearField G φ)) := by
  have hSs := smoothSym_shear hg.smooth hφ
  have hTL : g.mean (formInner G τT τL) = 0 := by
    rw [show τL = killingField G w from funext hLw]
    exact mean_transverse_killing hg hτT htrT hdivT hw
  have hLT : formInner G τL τT = formInner G τT τL := funext fun x ↦ formInner_comm hg.smooth τL τT x
  have hTS : g.mean (formInner G τT (shearField G φ)) = 0 := by
    rw [← killingField_gradient hg.smooth hφ]
    exact mean_transverse_killing hg hτT htrT hdivT (smooth_gradient hg.smooth hφ)
  have cLL := continuous_formInner hg hτL hτL
  have cLT := continuous_formInner hg hτL hτT
  have cTT := continuous_formInner hg hτT hτT
  have cLS := continuous_formInner hg hτL hSs
  have cTS := continuous_formInner hg hτT hSs
  have cSS := continuous_formInner hg hSs hSs
  refine ⟨?_, ?_, fun c ↦ ?_⟩
  · have e1 : formInner G τ τ = fun x ↦
        (formInner G τL τL x + 2 * formInner G τL τT x) + formInner G τT τT x := by
      funext x
      rw [← formInner_add_self hg.smooth τL τT x]
      simp only [formInner, hsum x]
    rw [e1, mean_add hg (f := fun x ↦ formInner G τL τL x + 2 * formInner G τL τT x)
      (cLL.add (continuous_const.mul cLT)) cTT, mean_add hg (f' := fun x ↦ 2 * formInner G τL τT x)
      cLL (continuous_const.mul cLT), mean_const_mul hg, hLT, hTL]
    ring
  · have e1 : formInner G τ (shearField G φ) =
        fun x ↦ formInner G τL (shearField G φ) x + formInner G τT (shearField G φ) x := by
      funext x; simp only [formInner, hsum x, map_add, add_apply]
    rw [e1, mean_add hg cLS cTS, hTS, add_zero]
  · have h0 := mean_nonneg hg (formInner_nonneg hg.smooth fun x ↦ τL x - c • shearField G φ x)
    rw [show formInner G (fun x ↦ τL x - c • shearField G φ x) (fun x ↦ τL x - c • shearField G φ x) = fun x ↦
        (formInner G τL τL x - 2 * c * formInner G τL (shearField G φ) x) +
          c ^ 2 * formInner G (shearField G φ) (shearField G φ) x from
      funext fun x ↦ formInner_sub_smul hg.smooth τL (shearField G φ) _ x,
      mean_add hg (f := fun x ↦ formInner G τL τL x - 2 * c * formInner G τL (shearField G φ) x)
        (f' := fun x ↦ c ^ 2 * formInner G (shearField G φ) (shearField G φ) x)
        (cLL.sub (continuous_const.mul cLS)) (continuous_const.mul cSS),
      mean_sub hg (f' := fun x ↦ 2 * c * formInner G τL (shearField G φ) x) cLL (continuous_const.mul cLS),
      mean_const_mul hg, mean_const_mul hg] at h0
    exact h0

/-! ### Lower Ricci bounds -/

theorem alignment_nonneg (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) (hvar : 0 ≤ g.variance θ)
    (hR : g.RicciGE 0) : 0 ≤ g.alignment θ φ := by
  refine div_nonneg (mean_nonneg hg fun x ↦ ?_) hvar
  have := ricciGradient_ge hg (Smooth.of_contMDiff hφ.1) hR x
  rwa [zero_mul] at this

theorem variance_nonneg (hg : Agreement3 g G) (θ : X → ℝ) : 0 ≤ g.variance θ :=
  mean_nonneg hg fun _ ↦ sq_nonneg _

theorem mean_normSq_nonneg (hg : Agreement3 g G) (σ : SymTensor X) : 0 ≤ g.mean (g.normSq σ.comp) := by
  obtain ⟨τ, -, hA⟩ := exists_form σ
  rw [normSq_eq hg hA]
  exact mean_nonneg hg (formInner_nonneg hg.smooth τ)

/-- `⟨|σ|²⟩ = ⟨|σL|²⟩ + ⟨|σT|²⟩`, in the chart formulas. -/
theorem york_pythagoras (hg : Agreement3 g G) {σ σL σT : SymTensor X} (hY : g.IsYork σ σL σT) :
    g.mean (g.normSq σ.comp) = g.mean (g.normSq σL.comp) + g.mean (g.normSq σT.comp) := by
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  obtain ⟨τL, hτL, hL⟩ := exists_form σL
  obtain ⟨τT, hτT, hT⟩ := exists_form σT
  obtain ⟨hsum, hdivT, htrT, w, hw, hLw⟩ := york_forms hg hτT hA hL hT hY
  rw [normSq_eq hg hA, normSq_eq hg hL, normSq_eq hg hT]
  exact (york_averages hg (φ := fun _ ↦ (0 : ℝ)) smooth_const hτL hτT hsum hdivT htrT hw hLw).1

/-- **No positive backreaction for `K ≥ 0`.** `Q ≤ -⟨|σT|²⟩`, for every variance. -/
theorem backreaction_le_of_nonneg (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT)
    (hK : ∀ φ, g.IsPotential θ φ → 0 < g.variance θ → 0 ≤ g.alignment θ φ) :
    g.backreaction θ σ ≤ -g.mean (g.normSq σT.comp) := by
  rcases (variance_nonneg hg θ).eq_or_lt with h0 | hvar
  · rw [(theorem_1_3_aux hg h0.symm σ).1, york_pythagoras hg hY]
    linarith [mean_normSq_nonneg hg σL]
  · obtain ⟨φ, hφ, -⟩ := theorem_1_potential_aux hg hθ
    have h1 := (theorem_1_2_aux hg hθ hvar hφ htr hmom hY).2.2.2.1
    have hd := (theorem_1_2_strict_aux hg hθ hvar hφ htr hmom).2.1
    have hc : g.ceiling θ φ ≤ 0 := by
      rw [Metric3.ceiling, neg_div, neg_mul, neg_nonpos]
      exact mul_nonneg (div_nonneg (hK φ hφ hvar) hd.le) hvar.le
    linarith

/-- Two longitudinal trace-free forms with the same divergence are equal. -/
theorem longitudinal_unique (hg : Agreement3 g G) {w w' : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) (hw' : (tangentBundle X).SmoothSection ⊤ w')
    (h : ∀ x, divTensor G (killingField G w) x = divTensor G (killingField G w') x) (x : X) :
    killingField G w x = killingField G w' x := by
  have hs := smoothSym_killing hg.smooth hw
  have hs' := smoothSym_killing hg.smooth hw'
  have hρs := hs.sub hs'
  have hρ0 : TraceZero G fun x ↦ killingField G w x - killingField G w' x := fun x ↦ by
    rw [map_sub, traceZero_killing hg.smooth w x, traceZero_killing hg.smooth w' x, sub_self]
  have hρd : ∀ x, divTensor G (fun x ↦ killingField G w x - killingField G w' x) x = 0 := fun x ↦ by
    have e : divTensor G (fun x ↦ killingField G w x - killingField G w' x) x =
        divTensor G (killingField G w) x - divTensor G (killingField G w') x :=
      Bundle.covariantDivergenceWithin_sub uniqueDiffOnLeaves_univ (mem_univ x)
        ((hs.smooth x).of_le le_top) ((hs'.smooth x).of_le le_top)
    rw [e, h x, sub_self]
  have m1 := mean_transverse_killing hg hρs hρ0 hρd hw
  have m2 := mean_transverse_killing hg hρs hρ0 hρd hw'
  have m3 : g.mean (formInner G (fun x ↦ killingField G w x - killingField G w' x)
      (fun x ↦ killingField G w x - killingField G w' x)) = 0 := by
    have e : formInner G (fun x ↦ killingField G w x - killingField G w' x)
        (fun x ↦ killingField G w x - killingField G w' x) = fun x ↦
        formInner G (fun x ↦ killingField G w x - killingField G w' x) (killingField G w) x -
          formInner G (fun x ↦ killingField G w x - killingField G w' x) (killingField G w') x := by
      funext x
      exact map_sub ((G x).hom (G x).dual (killingField G w x - killingField G w' x)) _ _
    rw [e, mean_sub hg (continuous_formInner hg hρs hs) (continuous_formInner hg hρs hs'), m1, m2, sub_self]
  exact sub_eq_zero.mp ((mean_formInner_self_eq_zero hg hρs).mp m3 x)

/-- `∂ᵢ(Δφ) = ∂ᵢθ` for a potential `φ` of `θ`. -/
theorem partial_laplacian_potential (hφ : g.IsPotential θ φ) (x : X) (i : Fin 3) :
    partialCoord i (inChart (g.laplacian φ) x) (here x) = partialCoord i (inChart θ x) (here x) := by
  have h : inChart (g.laplacian φ) x = fun y ↦ inChart θ x y - g.mean θ :=
    funext fun y ↦ hφ.2 ((chartAt Coord3 x).symm y)
  rw [partialCoord, h, fderiv_sub_const]; rfl

/-- The square of a multiple of `S`. -/
theorem mean_normSq_multiple (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {σ : SymTensor X} {c : ℝ}
    (h : ∀ x, σ.comp x (here x) = c • g.shearPotential φ x (here x)) :
    g.mean (g.normSq σ.comp) = c ^ 2 * g.mean (formInner G (shearField G φ) (shearField G φ)) := by
  obtain ⟨τ, -, hA⟩ := exists_form σ
  have hτ : ∀ x, τ x = c • shearField G φ x := fun x ↦
    (hA.eq_iff ((agrees_shear hg hφ).smul c) x).mp (h x)
  rw [normSq_eq hg hA, ← mean_const_mul hg]
  refine congrArg g.mean (funext fun x ↦ ?_)
  simp only [formInner, hτ x, map_smul, smul_apply, smul_eq_mul]
  ring

theorem theorem_2_flat_aux (hg : Agreement3 g G) (hflat : ∀ x i j, ricci (g.coeff x) i j (here x) = 0)
    (hθ : Smooth ⊤ θ) (hφ : g.IsPotential θ φ) {σ σL σT : SymTensor X}
    (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    (∀ x i, g.divergence (fun x y ↦ (1 / 2 : ℝ) • g.shearPotential φ x y) x i =
      2 / 3 * partialCoord i (inChart θ x) (here x)) ∧
    (∀ x, σL.comp x (here x) = (1 / 2 : ℝ) • g.shearPotential φ x (here x)) ∧
    g.backreaction θ σ = -g.mean (g.normSq σT.comp) ∧ -g.mean (g.normSq σT.comp) ≤ 0 := by
  have hs := Smooth.of_contMDiff hφ.1
  have hdiv : ∀ x i, g.divergence (fun x y ↦ (1 / 2 : ℝ) • g.shearPotential φ x y) x i =
      2 / 3 * partialCoord i (inChart θ x) (here x) := fun x i ↦ by
    rw [divergence_const_smul, divergence_shear hg hs]
    simp only [hflat, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    rw [partial_laplacian_potential hφ]
    ring
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  obtain ⟨τL, hτL, hL⟩ := exists_form σL
  obtain ⟨τT, hτT, hT⟩ := exists_form σT
  obtain ⟨hsum, hdivT, htrT, w, hw, hLw⟩ := york_forms hg hτT hA hL hT hY
  have hgrad := smooth_gradient hg.smooth hs
  have hw' : (tangentBundle X).SmoothSection ⊤ ((1 / 2 : ℝ) • gradient G φ) := hgrad.const_smul (1 / 2)
  have hS' : ∀ x, killingField G ((1 / 2 : ℝ) • gradient G φ) x = (1 / 2 : ℝ) • shearField G φ x := fun x ↦ by
    rw [killingField_const_smul, killingField_gradient hg.smooth hs]
  have hSs : SmoothSym fun x ↦ (1 / 2 : ℝ) • shearField G φ x := (smoothSym_shear hg.smooth hs).const_smul _
  have hσL : ∀ x, τL x = (1 / 2 : ℝ) • shearField G φ x := fun x ↦ by
    rw [hLw, ← hS']
    refine longitudinal_unique hg hw hw' (fun x ↦ ?_) x
    rw [show killingField G w = τL from (funext hLw).symm, show killingField G ((1 / 2 : ℝ) • gradient G φ) =
      fun x ↦ (1 / 2 : ℝ) • shearField G φ x from funext hS']
    have e1 : divTensor G τ x = divTensor G τL x + divTensor G τT x := by
      rw [show τ = fun x ↦ τL x + τT x from funext hsum]
      exact Bundle.covariantDivergenceWithin_add uniqueDiffOnLeaves_univ (mem_univ x)
        ((hτL.smooth x).of_le le_top) ((hτT.smooth x).of_le le_top)
    rw [hdivT, add_zero] at e1
    rw [← e1, (momentum_iff hg hθ hτ hA).mp hmom x]
    refine linear_ext_here (x := x) fun i ↦ ?_
    rw [← divergence_eq hg hSs ((agrees_shear hg hs).smul (1 / 2)), hdiv, partial_eq_diff hθ]; rfl
  have hcL : ∀ x, σL.comp x (here x) = (1 / 2 : ℝ) • g.shearPotential φ x (here x) := fun x ↦
    (hL.eq_iff ((agrees_shear hg hs).smul (1 / 2)) x).mpr (hσL x)
  refine ⟨hdiv, hcL, ?_, neg_nonpos.mpr (mean_normSq_nonneg hg σT)⟩
  have hr : g.mean (g.ricciGradient φ) = 0 := by
    have : g.ricciGradient φ = fun _ ↦ 0 := funext fun x ↦ by simp [Metric3.ricciGradient, hflat]
    rw [this, mean_const hg]
  rw [Metric3.backreaction, york_pythagoras hg hY, mean_normSq_multiple hg hs hcL, mean_shear_sq' hg hφ, hr]
  ring

/-! ### Einstein metrics -/

/-- For an eigenmode `θ` with eigenvalue `l` the potential is `φ = -(θ - ⟨θ⟩)/l + c`. -/
theorem eigenmode_potential (hg : Agreement3 g G) {l : ℝ} (hl : l ≠ 0) (hθ : g.IsEigenmode θ l)
    (hφ : g.IsPotential θ φ) : ∃ c : ℝ, ∀ x, φ x = -(1 / l) * (θ x - g.mean θ) + c := by
  have hθs := Smooth.of_contMDiff hθ.1
  have hs := Smooth.of_contMDiff hφ.1
  have hf : Smooth ⊤ fun x ↦ θ x - g.mean θ := hθs.sub smooth_const
  have hf' : Smooth ⊤ fun x ↦ -(1 / l) * (θ x - g.mean θ) := smooth_const.mul hf
  refine eq_add_const_of_laplacian_eq hg.smooth hf' hs (funext fun x ↦ ?_)
  rw [potential_eq hg hφ]
  have h1 := hθ.2.2 x
  rw [laplacian_eq hg hf] at h1
  have h2 : laplacian G (fun x ↦ -(1 / l) * (θ x - g.mean θ)) x =
      -(1 / l) * laplacian G (fun x ↦ θ x - g.mean θ) x :=
    laplacianWithin_const_smul uniqueDiffOnLeaves_univ (mem_univ x) (-(1 / l))
  rw [h2]
  have h3 : laplacian G (fun x ↦ θ x - g.mean θ) x = -(l * (θ x - g.mean θ)) := by linarith
  rw [h3]; field_simp

theorem mean_gradient_sq (hg : Agreement3 g G) {l : ℝ} (hl : l ≠ 0) (hθ : g.IsEigenmode θ l)
    (hφ : g.IsPotential θ φ) : g.mean (fun x ↦ diff φ x (gradient G φ x)) = g.variance θ / l := by
  have hs := Smooth.of_contMDiff hφ.1
  obtain ⟨c, hc⟩ := eigenmode_potential hg hl hθ hφ
  have hL := continuous_laplacian hg hs
  rw [mean_diff_gradient hg hs hs, show (fun x ↦ φ x * laplacian G φ x) =
      fun x ↦ -(1 / l) * laplacian G φ x ^ 2 + c * laplacian G φ x from funext fun x ↦ by
        rw [hc x, ← potential_eq hg hφ]; ring,
    mean_add hg (f := fun x ↦ -(1 / l) * laplacian G φ x ^ 2) (f' := fun x ↦ c * laplacian G φ x)
      (continuous_const.mul (hL.pow 2)) (continuous_const.mul hL), mean_const_mul hg, mean_const_mul hg,
    mean_laplacian hg hs, ← variance_eq hg hφ]
  field_simp
  ring

theorem alignment_einstein (hg : Agreement3 g G) {k l : ℝ} (hE : g.IsEinstein k) (hl : l ≠ 0)
    (hθ : g.IsEigenmode θ l) (hφ : g.IsPotential θ φ) : g.alignment θ φ = 2 * k / l := by
  have hs := Smooth.of_contMDiff hφ.1
  rw [Metric3.alignment, show g.ricciGradient φ = fun x ↦ 2 * k * diff φ x (gradient G φ x) from
    funext fun x ↦ ricciGradient_einstein hg hs hE x, mean_const_mul hg, mean_gradient_sq hg hl hθ hφ]
  have := hθ.2.1.ne'
  field_simp

theorem theorem_3_1_aux (hg : Agreement3 g G) {k l : ℝ} (hE : g.IsEinstein k) (hl : 0 < l) (hne : l ≠ 3 * k)
    (hθ : g.IsEigenmode θ l) (hφ : g.IsPotential θ φ) :
    g.alignment θ φ = 2 * k / l ∧ ∃ σ : SymTensor X,
      (∀ x, σ.comp x (here x) = (1 / (2 * (1 - 3 * k / l))) • g.shearPotential φ x (here x)) ∧
      g.TraceFree σ ∧ (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
      g.backreaction θ σ = -(2 * k) / (l - 3 * k) * g.variance θ := by
  have hs := Smooth.of_contMDiff hφ.1
  have hK := alignment_einstein hg hE hl.ne' hθ hφ
  have hgap : g.gap θ φ = 1 - 3 * k / l := by rw [Metric3.gap, hK]; ring
  have hlk : l - 3 * k ≠ 0 := sub_ne_zero.mpr hne
  have hd : 1 - 3 * k / l ≠ 0 := by
    intro h; apply hlk; field_simp at h; linarith
  obtain ⟨c, hc⟩ := eigenmode_potential hg hl.ne' hθ hφ
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_shear_multiple hg hs (1 / (2 * (1 - 3 * k / l)))
  have hQ : g.backreaction θ σ = -(2 * k) / (l - 3 * k) * g.variance θ := by
    rw [Metric3.backreaction, mean_normSq_multiple hg hs h1, mean_shear_sq hg hφ hθ.2.1.ne', hgap]
    field_simp
    ring
  refine ⟨hK, σ, h1, h2, h3, fun x i ↦ ?_, ?_, hQ⟩
  · have hpart : partialCoord i (inChart φ x) (here x) = -(1 / l) * partialCoord i (inChart θ x) (here x) := by
      have h : inChart φ x = fun y ↦ -(1 / l) * inChart θ x y + ((1 / l) * g.mean θ + c) := funext fun y ↦ by
        have := hc ((chartAt Coord3 x).symm y)
        change φ ((chartAt Coord3 x).symm y) = -(1 / l) * θ ((chartAt Coord3 x).symm y) + _
        rw [this]; ring
      rw [← partialCoord_const_mul, partialCoord, h, fderiv_add_const]; rfl
    rw [h4, divergence_shear hg hs, partial_laplacian_potential hφ, ricci_gradient_einstein hg hs hE, hpart]
    field_simp
    ring
  · rw [hQ, Metric3.ceiling, hgap, hK]
    field_simp

/-! ### The spectral-gap ceiling -/

theorem firstEigenvalue_nonneg (hg : Agreement3 g G) : 0 ≤ g.firstEigenvalue := by
  refine Real.sInf_nonneg ?_
  rintro q ⟨f, hf, hv, rfl⟩
  refine div_nonneg (mean_nonneg hg fun x ↦ ?_) hv.le
  rw [gradient_sq hg (Smooth.of_contMDiff hf)]
  exact gradient_sq_nonneg hg x

theorem theorem_3_2_aux (hg : Agreement3 g G) {κ : ℝ} (hκ : 0 ≤ κ) (hR : g.RicciGE (-κ))
    (hl : 0 < g.firstEigenvalue) (hθ : Smooth ⊤ θ) (hvar : 0 < g.variance θ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.backreaction θ σ ≤ κ / (g.firstEigenvalue + 3 / 2 * κ) * g.variance θ - g.mean (g.normSq σT.comp) := by
  obtain ⟨φ, hφ, -⟩ := theorem_1_potential_aux hg hθ
  have hs := Smooth.of_contMDiff hφ.1
  have hd := (theorem_1_2_strict_aux hg hθ hvar hφ htr hmom).2.1
  have hQ := (theorem_1_2_aux hg hθ hvar hφ htr hmom hY).2.2.2.1
  set lam := g.firstEigenvalue with hlam
  set E := g.mean fun x ↦ diff φ x (gradient G φ x) with hEdef
  have hE0 : 0 ≤ E := mean_nonneg hg fun x ↦ gradient_sq_nonneg hg x
  have hcφ := hs.continuous
  have hcL := continuous_laplacian hg hs
  -- the potential is not constant
  have hvφ : 0 < g.variance φ := by
    refine (variance_pos_iff_aux hg hs).mpr ?_
    by_contra h
    push Not at h
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hc : φ = fun _ ↦ φ x₀ := funext fun x ↦ h x x₀
    have h0 : laplacian G φ = fun _ ↦ 0 := by
      rw [hc]; exact funext fun x ↦ laplacianWithin_const _
    have := variance_eq hg hφ
    rw [h0] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mean_const hg] at this
    exact hvar.ne' this
  -- the Rayleigh quotient of the potential
  have h1 : lam * g.variance φ ≤ E := by
    have hbdd : BddBelow {q | ∃ f : X → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ 0 < g.variance f ∧
        q = g.mean (fun x ↦ ∑ i, g.gradient f x i * partialCoord i (inChart f x) (here x)) / g.variance f} := by
      refine ⟨0, ?_⟩
      rintro q ⟨f, hf, hv, rfl⟩
      refine div_nonneg (mean_nonneg hg fun x ↦ ?_) hv.le
      rw [gradient_sq hg (Smooth.of_contMDiff hf)]
      exact gradient_sq_nonneg hg x
    have h : lam ≤ E / g.variance φ := by
      refine csInf_le hbdd ⟨φ, hφ.1, hvφ, ?_⟩
      rw [hEdef]
      congr 2
      exact funext fun x ↦ (gradient_sq hg hs x).symm
    rwa [le_div_iff₀ hvφ] at h
  -- Cauchy-Schwarz: `0 ≤ ⟨(φ - ⟨φ⟩ + Δφ/λ)²⟩`
  have h2 : 0 ≤ g.variance φ - 2 / lam * E + (1 / lam) ^ 2 * g.variance θ := by
    have h0 := mean_nonneg hg (f := fun x ↦ (φ x - g.mean φ + 1 / lam * laplacian G φ x) ^ 2) fun _ ↦ sq_nonneg _
    have hcv : Continuous fun x ↦ (φ x - g.mean φ) ^ 2 := (hcφ.sub continuous_const).pow 2
    rw [show (fun x ↦ (φ x - g.mean φ + 1 / lam * laplacian G φ x) ^ 2) = fun x ↦
        ((φ x - g.mean φ) ^ 2 + (2 / lam) * (φ x * laplacian G φ x)) +
          ((1 / lam) ^ 2 * laplacian G φ x ^ 2 + -(2 / lam * g.mean φ) * laplacian G φ x) from
        funext fun x ↦ by ring,
      mean_add hg (f := fun x ↦ (φ x - g.mean φ) ^ 2 + (2 / lam) * (φ x * laplacian G φ x))
        (f' := fun x ↦ (1 / lam) ^ 2 * laplacian G φ x ^ 2 + -(2 / lam * g.mean φ) * laplacian G φ x)
        (hcv.add (continuous_const.mul (hcφ.mul hcL)))
        ((continuous_const.mul (hcL.pow 2)).add (continuous_const.mul hcL)),
      mean_add hg (f' := fun x ↦ (2 / lam) * (φ x * laplacian G φ x)) hcv (continuous_const.mul (hcφ.mul hcL)),
      mean_add hg (f := fun x ↦ (1 / lam) ^ 2 * laplacian G φ x ^ 2)
        (f' := fun x ↦ -(2 / lam * g.mean φ) * laplacian G φ x)
        (continuous_const.mul (hcL.pow 2)) (continuous_const.mul hcL),
      mean_const_mul hg, mean_const_mul hg, mean_const_mul hg, mean_laplacian hg hs, ← variance_eq hg hφ] at h0
    have h3 : E = -g.mean fun x ↦ φ x * laplacian G φ x := mean_diff_gradient hg hs hs
    have h4 : g.variance φ = g.mean fun x ↦ (φ x - g.mean φ) ^ 2 := rfl
    rw [← h4] at h0
    rw [h3]
    linarith
  have h3 : lam * E ≤ g.variance θ := by
    have h4 : 0 ≤ lam ^ 2 * (g.variance φ - 2 / lam * E + (1 / lam) ^ 2 * g.variance θ) :=
      mul_nonneg (sq_nonneg _) h2
    have h5 : lam ^ 2 * (g.variance φ - 2 / lam * E + (1 / lam) ^ 2 * g.variance θ) =
        lam * (lam * g.variance φ) - 2 * (lam * E) + g.variance θ := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left h1 hl.le
    linarith
  -- the bound of `-K`
  have h4 : -g.alignment θ φ ≤ κ / lam := by
    have h5 : -κ * E ≤ g.mean (g.ricciGradient φ) := by
      rw [hEdef, ← mean_const_mul hg]
      exact mean_mono hg (continuous_const.mul (continuous_diff_gradient hg hs hs))
        (continuous_ricciGradient hg hs) fun x ↦ ricciGradient_ge hg hs hR x
    rw [Metric3.alignment, ← neg_div, div_le_div_iff₀ hvar hl]
    nlinarith
  have h5 := ceiling_mono hvar.le hd h4 (div_nonneg hκ hl.le)
  have h6 : κ / lam / (1 + 3 / 2 * (κ / lam)) = κ / (lam + 3 / 2 * κ) := by field_simp
  rw [h6] at h5
  have h7 : g.ceiling θ φ = -g.alignment θ φ / (1 - 3 / 2 * g.alignment θ φ) * g.variance θ := rfl
  linarith

/-- The same bound without a condition on `λ₁`. For `λ₁ = 0` it reads `Q ≤ ⅔ Var(θ) - ⟨|σT|²⟩` if `κ > 0`, and
`Q ≤ -⟨|σT|²⟩` if `κ = 0`. -/
theorem theorem_3_2_all (hg : Agreement3 g G) {κ : ℝ} (hκ : 0 ≤ κ) (hR : g.RicciGE (-κ))
    (hθ : Smooth ⊤ θ) (hvar : 0 < g.variance θ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.backreaction θ σ ≤ κ / (g.firstEigenvalue + 3 / 2 * κ) * g.variance θ - g.mean (g.normSq σT.comp) := by
  rcases (firstEigenvalue_nonneg hg).lt_or_eq with hl | hl
  · exact theorem_3_2_aux hg hκ hR hl hθ hvar htr hmom hY
  rw [← hl, zero_add]
  rcases hκ.lt_or_eq with hκ | rfl
  · have h1 : κ / (3 / 2 * κ) = 2 / 3 := by field_simp
    have h2 := york_pythagoras hg hY
    have h3 := mean_normSq_nonneg hg σL
    rw [h1, Metric3.backreaction]
    linarith
  · have h1 := backreaction_le_of_nonneg hg hθ htr hmom hY fun φ hφ hv ↦
      alignment_nonneg hg hφ hv.le (by simpa using hR)
    simpa using h1

/-! ### Slices with a momentum density -/

theorem theorem_7_aux (hg : Agreement3 g G) {N : ℝ} (hθ : Smooth ⊤ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) (hK : g.alignment θ φ < 2 / 3) {σ σL σT : SymTensor X} {j : X → Fin 3 → ℝ}
    (htr : g.TraceFree σ) (hmom : g.SourcedConstraint N θ σ j) (hY : g.IsYork σ σL σT) :
    g.backreaction θ σ ≤ 2 / 3 * (1 - (1 + 12 * Real.pi * N * g.mean (fun x ↦ ∑ i, j x i * g.gradient φ x i) /
        g.variance θ) ^ 2 / (1 - 3 / 2 * g.alignment θ φ)) * g.variance θ - g.mean (g.normSq σT.comp) := by
  have hs := Smooth.of_contMDiff hφ.1
  have hd : 0 < g.gap θ φ := by unfold Metric3.gap; linarith
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  obtain ⟨τL, hτL, hL⟩ := exists_form σL
  obtain ⟨τT, hτT, hT⟩ := exists_form σT
  obtain ⟨hsum, hdivT, htrT, w, hw, hLw⟩ := york_forms hg hτT hA hL hT hY
  obtain ⟨a1, a2, a3⟩ := york_averages hg hs hτL hτT hsum hdivT htrT hw hLw
  have hcL := continuous_laplacian hg hs
  -- `⟨τ·S⟩ = (4/3) Var(θ) + 16π N ⟨j(∇φ)⟩`
  have hdiv : ∀ x, divTensor G τ x (gradient G φ x) =
      2 / 3 * diff θ x (gradient G φ x) - 8 * Real.pi * N * ∑ i, j x i * g.gradient φ x i := fun x ↦ by
    rw [linear_gradient hg hs, linear_gradient hg hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← divergence_eq hg hτ hA, hmom x i, partial_eq_diff hθ]; ring
  have hcτ : Continuous fun x ↦ divTensor G τ x (gradient G φ x) :=
    (York.smooth_pairing (York.smooth_divTensor hg.smooth hτ.smooth) (smooth_gradient hg.smooth hs)).continuous
  have hcθ := continuous_diff_gradient hg hθ hs
  have hθφ : g.mean (fun x ↦ diff θ x (gradient G φ x)) = -g.variance θ := by
    rw [mean_diff_gradient hg hθ hs, show (fun x ↦ θ x * laplacian G φ x) =
        fun x ↦ laplacian G φ x ^ 2 + g.mean θ * laplacian G φ x from funext fun x ↦ by
          rw [potential_eq hg hφ]; ring,
      mean_add hg (f := fun x ↦ laplacian G φ x ^ 2) (f' := fun x ↦ g.mean θ * laplacian G φ x)
      (hcL.pow 2) (continuous_const.mul hcL), mean_const_mul hg, mean_laplacian hg hs, ← variance_eq hg hφ]
    ring
  have hmj : 8 * Real.pi * N * g.mean (fun x ↦ ∑ i, j x i * g.gradient φ x i) =
      -(2 / 3) * g.variance θ - g.mean fun x ↦ divTensor G τ x (gradient G φ x) := by
    rw [← mean_const_mul hg, show (fun x ↦ 8 * Real.pi * N * ∑ i, j x i * g.gradient φ x i) =
      fun x ↦ 2 / 3 * diff θ x (gradient G φ x) - divTensor G τ x (gradient G φ x) from
        funext fun x ↦ by rw [hdiv]; ring,
      mean_sub hg (f := fun x ↦ 2 / 3 * diff θ x (gradient G φ x)) (continuous_const.mul hcθ) hcτ,
      mean_const_mul hg, hθφ]
    ring
  have hp : g.mean (formInner G τ (shearField G φ)) =
      -2 * g.mean fun x ↦ divTensor G τ x (gradient G φ x) := by
    rw [mean_eq hg, ← killingField_gradient hg.smooth hs, integral_formInner_killing hg.smooth hτ
      ((traceZero_iff hg hA).mp htr) (smooth_gradient hg.smooth hs), mean_eq hg]
    ring
  have hsq := mean_shear_sq hg hφ hvar.ne'
  rw [Metric3.backreaction, normSq_eq hg hA, normSq_eq hg hT, a1]
  refine sourced_algebra hvar hd hsq ?_ a3
  rw [a2, hp]
  have := hvar.ne'
  field_simp
  linarith

end Closed

end CosmicBackreaction

end
