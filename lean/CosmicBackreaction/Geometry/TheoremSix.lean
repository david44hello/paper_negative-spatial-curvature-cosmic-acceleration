-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Collar
public import CosmicBackreaction.Geometry.TheoremTwo
public import CosmicBackreaction.Defs

@[expose] public section

/-!
# Theorem 6: a compact domain with boundary, for a metric with an intrinsic partner

Reilly's formula for the Neumann potential, the shear flux through the boundary, and Cauchy–Schwarz.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

/-- For `s = (8/3) v d`, `d ≤ 0` is excluded or forces `s = 0`. -/
theorem gap_of_square {v d s : ℝ} (hv : 0 < v) (hs : s = 8 / 3 * v * d) (h0 : 0 ≤ s) : 0 ≤ d := by
  by_contra h
  have := mul_neg_of_pos_of_neg (by positivity : 0 < 8 / 3 * v) (not_le.mp h)
  linarith

section Collars

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [Boundaryless X] {G : Riemannian X} {f : X → ℝ}

omit [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Boundaryless X] in
/-- Every neighbourhood of `{f = 0}` contains a closed layer. -/
theorem exists_layer_subset (hf : Continuous f) (hc : IsCompact {x | f x ≤ 0}) {O : Set X} (hO : IsOpen O)
    (h0 : ∀ x, f x = 0 → x ∈ O) : ∃ δ > 0, ∀ x, -δ ≤ f x → f x ≤ 0 → x ∈ O := by
  have hK : IsCompact ({x | f x ≤ 0} \ O) := hc.diff hO
  rcases ({x | f x ≤ 0} \ O).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x _ hx ↦ ?_⟩
    by_contra hxO
    exact (he ▸ (⟨hx, hxO⟩ : x ∈ {x | f x ≤ 0} \ O) : x ∈ (∅ : Set X))
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
    have hz0 : f z < 0 := lt_of_le_of_ne hz.1 fun h ↦ hz.2 (h0 z h)
    refine ⟨-f z / 2, by linarith, fun x hx hx0 ↦ ?_⟩
    by_contra hxO
    have := hmax (show x ∈ {x | f x ≤ 0} \ O from ⟨hx0, hxO⟩)
    simp only [mem_setOf_eq] at this
    linarith

theorem locallyFinite_volume (hG : G.SmoothMetric ⊤) : IsLocallyFiniteMeasure G.volumeMeasure := by
  have hG1 : G.SmoothMetric 1 := hG.of_le le_top
  exact hG1.isLocallyFiniteMeasure

theorem gradient_sq_pos (hG : G.SmoothMetric ⊤) {x : X} (h : diff f x ≠ 0) : 0 < diff f x (gradient G f x) := by
  have hg := hG.isGram x
  have h1 : diff f x (gradient G f x) = G x (gradient G f x) (gradient G f x) := by
    conv_lhs => rw [← hg.apply_inverse (diff f x)]
    rfl
  rw [h1]
  refine hg.pos fun h0 ↦ h ?_
  rw [← hg.apply_inverse (diff f x)]
  change G x (gradient G f x) = 0
  rw [h0, map_zero]

theorem continuous_pair (hG : G.SmoothMetric ⊤) {α : X → Coord3 →L[ℝ] ℝ} {w : X → Coord3}
    (hα : (tangentBundle X).dual.SmoothSection ⊤ α) (hw : (tangentBundle X).SmoothSection ⊤ w) :
    Continuous fun x ↦ α x (w x) :=
  Smooth.continuous (n := ⊤) fun x ↦ Bundle.smoothSectionWithin_one.mp ((hα x).clm_apply (hw x))

theorem smooth_diff_section {q : X → ℝ} (hq : Smooth ⊤ q) : (tangentBundle X).dual.SmoothSection ⊤ (diff q) := fun x ↦
  SmoothWithin.smoothSectionWithin_dual_diffWithin (n := ⊤) (hq x) uniqueDiffOnLeaves_univ (mem_univ x)

theorem integrableOn_domain (hG : G.SmoothMetric ⊤) (hc : IsCompact {x | f x ≤ 0}) {u : X → ℝ}
    (hu : Continuous u) : IntegrableOn u {x | f x < 0} G.volumeMeasure := by
  have := locallyFinite_volume hG
  exact (hu.continuousOn.integrableOn_compact hc).mono_set fun x (hx : f x < 0) ↦ hx.le

/-- The limit over the layers of a function that is continuous near `{f = 0}` and vanishes there. -/
theorem tendsto_layer_zero_of_continuousOn (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    (hreg : ∀ x, f x = 0 → diff f x ≠ 0) {u : X → ℝ} (hu : ContinuousOn u {x | diff f x ≠ 0})
    (h0 : ∀ x, f x = 0 → u x = 0) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdf := smooth_diff_section hf
  have hp : Continuous fun x ↦ diff f x (gradient G f x) := continuous_pair hG hdf (smooth_gradient hG hf)
  have hOeq : {x | diff f x ≠ 0} = {x | 0 < diff f x (gradient G f x)} := by
    ext x
    refine ⟨fun h ↦ gradient_sq_pos hG h, fun h h' ↦ ?_⟩
    simp only [mem_setOf_eq, h', zero_apply, lt_self_iff_false] at h
  have hOo : IsOpen {x | diff f x ≠ 0} := by rw [hOeq]; exact isOpen_lt continuous_const hp
  have hlim := tendsto_layer_divergence hG hf hc hdf
  set c := ∫ x in {x | f x < 0}, covariantDivergence G (diff f) x ∂G.volumeMeasure
  have hloc := locallyFinite_volume hG
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η / (2 * (|c| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  -- near the zero set `|u| ≤ δ |df|²`
  have hO : IsOpen ({x | diff f x ≠ 0} ∩ (fun x ↦ δ * diff f x (gradient G f x) - |u x|) ⁻¹' Ioi 0) :=
    ((continuous_const.mul hp).continuousOn.sub hu.abs).isOpen_inter_preimage hOo isOpen_Ioi
  obtain ⟨r, hr, hsub⟩ := exists_layer_subset hf.continuous hc hO fun x hx ↦ by
    refine ⟨hreg x hx, ?_⟩
    simp only [mem_preimage, mem_Ioi, h0 x hx, abs_zero, sub_zero]
    exact mul_pos hδ0 (gradient_sq_pos hG (hreg x hx))
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, diff f x (gradient G f x) ∂G.volumeMeasure
      < |c| + 1 := hlim.eventually_lt_const (by linarith [le_abs_self c])
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2, self_mem_nhdsWithin] with ε he her hε
  have hε0 : (0 : ℝ) < ε := hε
  have hmeas : MeasurableSet {x | -ε < f x ∧ f x < 0} :=
    ((isOpen_lt continuous_const hf.continuous).inter (isOpen_lt hf.continuous continuous_const)).measurableSet
  have hint : IntegrableOn (fun x ↦ δ * diff f x (gradient G f x)) {x | -ε < f x ∧ f x < 0} G.volumeMeasure :=
    (integrableOn_domain hG hc (continuous_const.mul hp)).mono_set fun x hx ↦ hx.2
  have h3 : ‖∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure‖ ≤
      ∫ x in {x | -ε < f x ∧ f x < 0}, δ * diff f x (gradient G f x) ∂G.volumeMeasure := by
    refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' hmeas).mpr (.of_forall fun x hx ↦ ?_))
    have h4 := (hsub x (by linarith [hx.1]) hx.2.le).2
    simp only [mem_preimage, mem_Ioi, sub_pos] at h4
    exact h4.le
  rw [integral_const_mul] at h3
  rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ε)]
  calc 1 / ε * ‖∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure‖
      ≤ 1 / ε * (δ * ∫ x in {x | -ε < f x ∧ f x < 0}, diff f x (gradient G f x) ∂G.volumeMeasure) := by gcongr
    _ = δ * (1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, diff f x (gradient G f x) ∂G.volumeMeasure) := by ring
    _ ≤ δ * (|c| + 1) := by gcongr
    _ = η / 2 := by rw [hδ]; field_simp
    _ < η := by linarith

/-- **The divergence theorem** for a function `u` that is continuous near `{f = 0}` and equal to `α(∇f)` there. -/
theorem tendsto_layer_of_eq (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    (hreg : ∀ x, f x = 0 → diff f x ≠ 0) {u : X → ℝ} (hu : ContinuousOn u {x | diff f x ≠ 0})
    {α : X → Coord3 →L[ℝ] ℝ} (hα : (tangentBundle X).dual.SmoothSection ⊤ α)
    (h0 : ∀ x, f x = 0 → u x = α x (gradient G f x)) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in {x | f x < 0}, covariantDivergence G α x ∂G.volumeMeasure)) := by
  have hloc := locallyFinite_volume hG
  have hcα := continuous_pair hG hα (smooth_gradient hG hf)
  have h1 := tendsto_layer_divergence hG hf hc hα
  have h2 := tendsto_layer_zero_of_continuousOn hG hf hc hreg (u := fun x ↦ u x - α x (gradient G f x))
    (hu.sub hcα.continuousOn) fun x hx ↦ sub_eq_zero.mpr (h0 x hx)
  have h3 := h1.add h2
  rw [add_zero] at h3
  have hp : Continuous fun x ↦ diff f x (gradient G f x) :=
    continuous_pair hG (smooth_diff_section hf) (smooth_gradient hG hf)
  have hOeq : {x | diff f x ≠ 0} = {x | 0 < diff f x (gradient G f x)} := by
    ext x
    refine ⟨fun h ↦ gradient_sq_pos hG h, fun h h' ↦ ?_⟩
    simp only [mem_setOf_eq, h', zero_apply, lt_self_iff_false] at h
  have hOo : IsOpen {x | diff f x ≠ 0} := by rw [hOeq]; exact isOpen_lt continuous_const hp
  obtain ⟨r, hr, hsub⟩ := exists_layer_subset hf.continuous hc hOo hreg
  refine h3.congr' ?_
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2, self_mem_nhdsWithin] with ε her hε
  have hK : IsCompact {x | -r ≤ f x ∧ f x ≤ 0} := by
    refine hc.of_isClosed_subset ?_ fun x hx ↦ hx.2
    exact (isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const)
  have hi1 : IntegrableOn u {x | -ε < f x ∧ f x < 0} G.volumeMeasure :=
    ((hu.mono fun x hx ↦ hsub x hx.1 hx.2).integrableOn_compact hK).mono_set fun x hx ↦
      ⟨by linarith [hx.1], hx.2.le⟩
  have hi2 : IntegrableOn (fun x ↦ α x (gradient G f x)) {x | -ε < f x ∧ f x < 0} G.volumeMeasure :=
    (integrableOn_domain hG hc hcα).mono_set fun x hx ↦ hx.2
  have hi3 : IntegrableOn (fun x ↦ u x - α x (gradient G f x)) {x | -ε < f x ∧ f x < 0} G.volumeMeasure :=
    hi1.sub hi2
  rw [← mul_add, ← integral_add hi2 hi3]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp

end Collars

section Domain

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [Boundaryless X] {g : Metric3 X} {G : Riemannian X} {θ φ : X → ℝ} {U : SmoothDomain X}

/-! ### The domain and its averages -/

theorem SmoothDomain.smooth' (U : SmoothDomain X) : Smooth ⊤ U.f := Smooth.of_contMDiff U.smooth

theorem SmoothDomain.diff_ne_zero (U : SmoothDomain X) {x : X} (hx : U.f x = 0) : diff U.f x ≠ 0 := by
  obtain ⟨i, hi⟩ := U.regular x hx
  intro h
  rw [partial_eq_diff U.smooth', h] at hi
  exact hi rfl

theorem gradNorm_eq (hg : Agreement3 g G) {f : X → ℝ} (hf : Smooth ⊤ f) (x : X) :
    g.gradNorm f x = √(diff f x (gradient G f x)) := by rw [Metric3.gradNorm, gradient_sq hg hf]

theorem gradNorm_sq (hg : Agreement3 g G) {f : X → ℝ} (hf : Smooth ⊤ f) (x : X) :
    g.gradNorm f x ^ 2 = diff f x (gradient G f x) := by
  rw [gradNorm_eq hg hf, Real.sq_sqrt (gradient_sq_nonneg hg x)]

theorem gradNorm_pos (hg : Agreement3 g G) {f : X → ℝ} (hf : Smooth ⊤ f) {x : X} (h : diff f x ≠ 0) :
    0 < g.gradNorm f x := by
  rw [gradNorm_eq hg hf]
  exact Real.sqrt_pos.mpr (gradient_sq_pos hg.smooth h)

theorem volumeOn_eq (hg : Agreement3 g G) (U : SmoothDomain X) :
    g.volumeOn U = G.volumeMeasure.real {x | U.f x < 0} := by rw [Metric3.volumeOn, hg.vol]; rfl

theorem volume_lt_top (hg : Agreement3 g G) (U : SmoothDomain X) : G.volumeMeasure {x | U.f x < 0} < ⊤ := by
  have := locallyFinite_volume hg.smooth
  exact (measure_mono fun x (hx : U.f x < 0) ↦ hx.le).trans_lt U.compact.measure_lt_top

theorem volumeOn_pos (hg : Agreement3 g G) (U : SmoothDomain X) : 0 < g.volumeOn U := by
  have : G.volumeMeasure.IsOpenPosMeasure := hg.smooth.isOpenPosMeasure
  rw [volumeOn_eq hg]
  exact ENNReal.toReal_pos ((isOpen_lt U.smooth'.continuous continuous_const).measure_pos _ U.nonempty).ne'
    (volume_lt_top hg U).ne

theorem integral_domain (hg : Agreement3 g G) (U : SmoothDomain X) (u : X → ℝ) :
    ∫ x in {x | U.f x < 0}, u x ∂G.volumeMeasure = g.volumeOn U * g.meanOn U u := by
  rw [Metric3.meanOn, hg.vol, setAverage_eq, smul_eq_mul, volumeOn_eq hg]
  have h := (volumeOn_pos hg U).ne'
  rw [volumeOn_eq hg] at h
  exact (mul_inv_cancel_left₀ h _).symm

theorem meanOn_congr (hg : Agreement3 g G) (U : SmoothDomain X) {u u' : X → ℝ} (h : ∀ x ∈ U.carrier, u x = u' x) :
    g.meanOn U u = g.meanOn U u' := by
  have hm : MeasurableSet {x | U.f x < 0} := (isOpen_lt U.smooth'.continuous continuous_const).measurableSet
  have hV := (volumeOn_pos hg U).ne'
  have h1 := integral_domain hg U u
  rw [setIntegral_congr_fun hm fun x (hx : U.f x < 0) ↦ h x hx.le, integral_domain hg U u'] at h1
  exact (mul_left_cancel₀ hV h1).symm

theorem meanOn_add (hg : Agreement3 g G) (U : SmoothDomain X) {u u' : X → ℝ} (hu : Continuous u) (hu' : Continuous u') :
    g.meanOn U (fun x ↦ u x + u' x) = g.meanOn U u + g.meanOn U u' := by
  have hV := (volumeOn_pos hg U).ne'
  refine mul_left_cancel₀ hV ?_
  rw [mul_add, ← integral_domain hg, ← integral_domain hg, ← integral_domain hg]
  exact integral_add (integrableOn_domain hg.smooth U.compact hu) (integrableOn_domain hg.smooth U.compact hu')

theorem meanOn_const_mul (hg : Agreement3 g G) (U : SmoothDomain X) (c : ℝ) (u : X → ℝ) :
    g.meanOn U (fun x ↦ c * u x) = c * g.meanOn U u := by
  have hV := (volumeOn_pos hg U).ne'
  refine mul_left_cancel₀ hV ?_
  rw [← integral_domain hg, integral_const_mul, integral_domain hg]
  ring

theorem meanOn_const (hg : Agreement3 g G) (U : SmoothDomain X) (c : ℝ) : g.meanOn U (fun _ ↦ c) = c := by
  have hV := (volumeOn_pos hg U).ne'
  refine mul_left_cancel₀ hV ?_
  rw [← integral_domain hg, setIntegral_const, smul_eq_mul, volumeOn_eq hg]

theorem meanOn_nonneg (hg : Agreement3 g G) (U : SmoothDomain X) {u : X → ℝ} (h : ∀ x ∈ U.carrier, 0 ≤ u x) :
    0 ≤ g.meanOn U u := by
  have hm : MeasurableSet {x | U.f x < 0} := (isOpen_lt U.smooth'.continuous continuous_const).measurableSet
  have h1 : 0 ≤ ∫ x in {x | U.f x < 0}, u x ∂G.volumeMeasure := setIntegral_nonneg hm fun x (hx : U.f x < 0) ↦ h x hx.le
  rw [integral_domain hg] at h1
  exact nonneg_of_mul_nonneg_right h1 (volumeOn_pos hg U)

/-- A continuous nonnegative function with mean zero over the domain vanishes on the closed domain. -/
theorem eq_zero_of_meanOn_eq_zero (hg : Agreement3 g G) (U : SmoothDomain X) {u : X → ℝ} (hu : Continuous u)
    (h0 : ∀ x, 0 ≤ u x) (h : g.meanOn U u = 0) : ∀ x ∈ U.carrier, u x = 0 := by
  have hop : IsOpen {x | U.f x < 0} := isOpen_lt U.smooth'.continuous continuous_const
  have hpos : G.volumeMeasure.IsOpenPosMeasure := hg.smooth.isOpenPosMeasure
  have h1 : ∫ x in {x | U.f x < 0}, u x ∂G.volumeMeasure = 0 := by rw [integral_domain hg, h, mul_zero]
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall h0)
    (integrableOn_domain hg.smooth U.compact hu)).mp h1
  have h3 : EqOn u (fun _ ↦ 0) {x | U.f x < 0} :=
    Measure.eqOn_open_of_ae_eq h2 hop hu.continuousOn continuousOn_const
  have h4 : EqOn u (fun _ ↦ 0) (closure {x | U.f x < 0}) := h3.closure hu continuous_const
  intro x hx
  rcases (show U.f x ≤ 0 from hx).lt_or_eq with hlt | heq
  · exact h3 hlt
  · exact h4 (mem_closure_negative U.smooth' heq (U.diff_ne_zero heq))

/-! ### Boundary integrals -/

/-- A boundary integral is the integral of a divergence. -/
theorem boundaryIntegral_eq (hg : Agreement3 g G) (U : SmoothDomain X) {u : X → ℝ}
    (hu : ContinuousOn (fun x ↦ u x * g.gradNorm U.f x) {x | diff U.f x ≠ 0}) {α : X → Coord3 →L[ℝ] ℝ}
    (hα : (tangentBundle X).dual.SmoothSection ⊤ α)
    (h0 : ∀ x ∈ U.boundary, u x * g.gradNorm U.f x = α x (gradient G U.f x)) :
    g.boundaryIntegral U u = g.volumeOn U * g.meanOn U (covariantDivergence G α) := by
  rw [← integral_domain hg]
  refine Tendsto.limUnder_eq ?_
  rw [hg.vol]
  exact tendsto_layer_of_eq hg.smooth U.smooth' U.compact (fun x hx ↦ U.diff_ne_zero hx) hu hα h0

theorem boundaryIntegral_tendsto_aux (hg : Agreement3 g G) (U : SmoothDomain X) {u : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u {x | -δ ≤ U.f x ∧ U.f x ≤ 0}) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in U.layer ε, u x * g.gradNorm U.f x ∂g.vol) (𝓝[>] (0 : ℝ))
      (𝓝 (g.boundaryIntegral U u)) := by
  have hf := U.smooth'
  have hn : Continuous (g.gradNorm U.f) := by
    rw [show g.gradNorm U.f = fun x ↦ √(diff U.f x (gradient G U.f x)) from funext fun x ↦ gradNorm_eq hg hf x]
    exact (continuous_pair hg.smooth (smooth_diff_section hf) (smooth_gradient hg.smooth hf)).sqrt
  have hK : IsClosed {x | -δ ≤ U.f x ∧ U.f x ≤ 0} :=
    (isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const)
  obtain ⟨w, hw⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hu.restrict⟩
  have hw' : ∀ x, -δ ≤ U.f x → U.f x ≤ 0 → w x = u x := fun x h1 h2 ↦
    DFunLike.congr_fun hw (⟨x, h1, h2⟩ : {x | -δ ≤ U.f x ∧ U.f x ≤ 0})
  obtain ⟨c, hc⟩ := exists_tendsto_layer hg.smooth hf U.compact (fun x hx ↦ U.diff_ne_zero hx)
    (w.continuous.mul hn)
  refine tendsto_nhds_limUnder ⟨c, hc.congr' ?_⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2] with ε hε
  have hm : MeasurableSet {x | -ε < U.f x ∧ U.f x < 0} :=
    ((isOpen_lt continuous_const hf.continuous).inter (isOpen_lt hf.continuous continuous_const)).measurableSet
  rw [hg.vol]
  congr 1
  refine setIntegral_congr_fun hm fun x hx ↦ ?_
  change w x * _ = u x * _
  rw [hw' x (by linarith [hx.1]) hx.2.le]

/-! ### The Neumann potential -/

/-- `∂_ν φ = 0` says `dφ(∇f) = 0` on the boundary. -/
theorem neumann_iff (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) (h : g.normalDeriv U φ x = 0)
    (hx : x ∈ U.boundary) : diff φ x (gradient G U.f x) = 0 := by
  have hn := gradNorm_pos hg U.smooth' (U.diff_ne_zero hx)
  have h1 : g.normalDeriv U φ x = diff φ x (gradient G U.f x) / g.gradNorm U.f x := by
    rw [linear_gradient hg U.smooth', Finset.sum_div, Metric3.normalDeriv]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Metric3.normal, partial_eq_diff hφ]; ring
  rw [h1, div_eq_zero_iff] at h
  exact h.resolve_right hn.ne'

/-- `⟨∇φ, ∇f⟩` in two ways. -/
theorem diff_gradient_comm (hg : Agreement3 g G) (φ f : X → ℝ) (x : X) :
    diff φ x (gradient G f x) = diff f x (gradient G φ x) := by
  have hG := hg.smooth.isGram x
  have e1 : diff φ x = G x (gradient G φ x) := (hG.apply_inverse (diff φ x)).symm
  have e2 : diff f x = G x (gradient G f x) := (hG.apply_inverse (diff f x)).symm
  rw [e1, e2, hG.symm]

/-- The derivative of `⟨∇φ, ∇f⟩`. -/
theorem diff_pair_gradient (hg : Agreement3 g G) {f : X → ℝ} (hφ : Smooth ⊤ φ) (hf : Smooth ⊤ f) (x : X) (v : Coord3) :
    diff (fun y ↦ diff φ y (gradient G f y)) x v =
      hessian G φ x v (gradient G f x) + hessian G f x v (gradient G φ x) := by
  have hG := hg.smooth
  have hα : (tangentBundle X).dual.SmoothSectionWithin 1 (diff φ) univ x :=
    (smooth_diff_section hφ x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have hv := (smooth_gradient hG hf x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have h := Bundle.covariantDerivativeWithin_apply (P := tangentBundle X) (Q := (1 : VectorBundle X ℝ))
    (mem_univ x) uniqueDiffOnLeaves_univ (tangentBundle_frame_self x) rfl hα hv G.leviCivita 0 v
  rw [Bundle.one_covariantDerivativeWithin_zero_conn] at h
  refine h.trans ?_
  congr 1
  · have h1 := congrFun (hessianWithin_eq_derivativeOneFormWithin (g := G) (f := φ) (s := univ)) x
    change _ = hessianWithin G φ univ x v (gradient G f x)
    rw [h1]; rfl
  · have hg' := hG.isGram x
    rw [hessian_eq hG hf]
    change diff φ x (gradD G f x v) = G x (gradD G f x v) (gradient G φ x)
    rw [hg'.symm]
    exact (DFunLike.congr_fun (hg'.apply_inverse (diff φ x)) _).symm

/-- **The boundary identity** `D²φ(∇φ, ∇f) = -D²f(∇φ, ∇φ)` on `∂𝒟` for `∂_ν φ = 0`. -/
theorem hessian_boundary (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (hN : ∀ x ∈ U.boundary, g.normalDeriv U φ x = 0)
    {x : X} (hx : x ∈ U.boundary) :
    hessian G φ x (gradient G φ x) (gradient G U.f x) = -hessian G U.f x (gradient G φ x) (gradient G φ x) := by
  have hz : ∀ y, U.f y = 0 → diff φ y (gradient G U.f y) = 0 := fun y hy ↦ neumann_iff hg hφ y (hN y hy) hy
  have hq : Smooth ⊤ fun y ↦ diff φ y (gradient G U.f y) := fun y ↦
    Bundle.smoothSectionWithin_one.mp ((smooth_diff_section hφ y).clm_apply (smooth_gradient hg.smooth U.smooth' y))
  have h1 := diff_eq_zero_of_level U.smooth' hq hz hx (U.diff_ne_zero hx) (v := gradient G φ x)
    (by rw [← diff_gradient_comm hg]; exact hz x hx)
  rw [diff_pair_gradient hg hφ U.smooth'] at h1
  linarith

/-! ### Components -/

/-- A bilinear form in components at the centre of the chart. -/
theorem form_sum (hg : Agreement3 g G) {T : Components X} {τ : X → Gram Coord3} (h : Agrees T τ) (x : X)
    (v w : Fin 3 → ℝ) :
    ∑ i, ∑ j, T x (here x) i j * v i * w j =
      τ x (diff (chartAt Coord3 x).symm (here x) (∑ i, v i • e i))
        (diff (chartAt Coord3 x).symm (here x) (∑ i, w i • e i)) := by
  have hc : ∀ i j, T x (here x) i j =
      τ x (diff (chartAt Coord3 x).symm (here x) (e i)) (diff (chartAt Coord3 x).symm (here x) (e j)) := by
    intro i j
    have h' := h x (here x) (here_mem_target x)
    rw [symm_here] at h'
    rw [h']; rfl
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem normalDeriv_eq (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) :
    g.normalDeriv U φ x = diff φ x (gradient G U.f x) / g.gradNorm U.f x := by
  rw [linear_gradient hg U.smooth', Finset.sum_div, Metric3.normalDeriv]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Metric3.normal, partial_eq_diff hφ]; ring

theorem normal_eq (hg : Agreement3 g G) (x : X) :
    diff (chartAt Coord3 x).symm (here x) (∑ i, g.normal U x i • e i) =
      (g.gradNorm U.f x)⁻¹ • gradient G U.f x := by
  rw [← gradient_eq hg U.smooth' x, ← map_smul, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Metric3.normal, smul_smul, div_eq_inv_mul]

theorem tangentialGradient_eq (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) :
    diff (chartAt Coord3 x).symm (here x) (∑ i, g.tangentialGradient U φ x i • e i) =
      gradient G φ x - (diff φ x (gradient G U.f x) / diff U.f x (gradient G U.f x)) • gradient G U.f x := by
  have h1 : ∑ i, g.tangentialGradient U φ x i • e i =
      ∑ i, g.gradient φ x i • e i - g.normalDeriv U φ x • ∑ i, g.normal U x i • e i := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Metric3.tangentialGradient, sub_smul, smul_smul]
  rw [h1, map_sub, map_smul, gradient_eq hg hφ, normal_eq hg, smul_smul, normalDeriv_eq hg hφ,
    ← gradNorm_sq hg U.smooth']
  congr 2
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, sq]

theorem continuous_form (hg : Agreement3 g G) {τ : X → Gram Coord3} (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ)
    {a b : X → Coord3} (ha : (tangentBundle X).SmoothSection ⊤ a) (hb : (tangentBundle X).SmoothSection ⊤ b) :
    Continuous fun x ↦ τ x (a x) (b x) :=
  Smooth.continuous (n := ⊤) fun x ↦ Bundle.smoothSectionWithin_one.mp (((hτ x).clm_apply (ha x)).clm_apply (hb x))

theorem smooth_hessian (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) :
    (tangentBundle X).gram.SmoothSection ⊤ (hessian G φ) := by
  rw [show hessian G φ = fun y ↦ G y ∘L gradD G φ y from funext fun y ↦ hessian_eq hg.smooth hφ y]
  exact fun x ↦ Bundle.SmoothSectionWithin.clm_comp (hg.smooth x).smoothSectionWithin (smooth_gradD hg.smooth hφ x)

theorem continuousOn_ratio (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) :
    ContinuousOn (fun x ↦ diff φ x (gradient G U.f x) / diff U.f x (gradient G U.f x)) {x | diff U.f x ≠ 0} := by
  have hf := U.smooth'
  exact (continuous_pair hg.smooth (smooth_diff_section hφ) (smooth_gradient hg.smooth hf)).continuousOn.div
    (continuous_pair hg.smooth (smooth_diff_section hf) (smooth_gradient hg.smooth hf)).continuousOn
    fun x hx ↦ (gradient_sq_pos hg.smooth hx).ne'

/-- The integrand of the shear flux, multiplied by `|Df|`. -/
theorem shear_integrand (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {σ : SymTensor X} {τ : X → Gram Coord3}
    (hA : Agrees σ.comp τ) {x : X} (hx : diff U.f x ≠ 0) :
    (∑ i, ∑ j, σ.comp x (here x) i j * g.normal U x j * g.gradient φ x i) * g.gradNorm U.f x =
      τ x (gradient G φ x) (gradient G U.f x) := by
  have h1 : ∑ i, ∑ j, σ.comp x (here x) i j * g.normal U x j * g.gradient φ x i =
      ∑ i, ∑ j, σ.comp x (here x) i j * g.gradient φ x i * g.normal U x j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, form_sum hg hA, gradient_eq hg hφ, normal_eq hg, map_smul, smul_eq_mul]
  have := (gradNorm_pos hg U.smooth' hx).ne'
  field_simp

/-- The integrand `h(∇^∂ φ, ∇^∂ φ)`, multiplied by `|Df|`. -/
theorem secondForm_integrand (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {x : X} (hx : diff U.f x ≠ 0) :
    g.secondForm U x (g.tangentialGradient U φ x) * g.gradNorm U.f x =
      hessian G U.f x
        (gradient G φ x - (diff φ x (gradient G U.f x) / diff U.f x (gradient G U.f x)) • gradient G U.f x)
        (gradient G φ x - (diff φ x (gradient G U.f x) / diff U.f x (gradient G U.f x)) • gradient G U.f x) := by
  rw [Metric3.secondForm, div_mul_cancel₀ _ (gradNorm_pos hg U.smooth' hx).ne',
    form_sum hg (agrees_hessian hg U.smooth'), tangentialGradient_eq hg hφ]

theorem continuousOn_secondForm (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) :
    ContinuousOn (fun x ↦ g.secondForm U x (g.tangentialGradient U φ x) * g.gradNorm U.f x) {x | diff U.f x ≠ 0} := by
  have hH := smooth_hessian hg U.smooth'
  have hgφ := smooth_gradient hg.smooth hφ
  have hgf := smooth_gradient hg.smooth U.smooth'
  have hr := continuousOn_ratio hg hφ (U := U)
  have hc := (((continuous_form hg hH hgφ hgφ).continuousOn (s := {x | diff U.f x ≠ 0})).sub
    (hr.mul (continuous_form hg hH hgφ hgf).continuousOn)).sub
    ((hr.mul (continuous_form hg hH hgf hgφ).continuousOn).sub
      ((hr.mul hr).mul (continuous_form hg hH hgf hgf).continuousOn))
  refine hc.congr fun x hx ↦ ?_
  change _ = _
  rw [secondForm_integrand hg hφ hx]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply]
  ring

/-- The divergence of a vector field in the chart at `x`. -/
theorem divergence_chart (hg : Agreement3 g G) {W : VecField X} {w : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) (hW : VecAgrees W w) (x : X) :
    ∑ k, covVector (g.coeff x) (W.comp x) k k (here x) = divergence G w x := by
  have hy := here_mem_target x
  have hψ := (OAI.Yamabe.Conformal.localInverse_chart_symm hy).smoothAt
  have hi := Agreement3.invertible_inverseChartDifferential hy
  let w' : Coord3 → Coord3 := fun z ↦
    diff (chartAt Coord3 x) ((chartAt Coord3 x).symm z) (w ((chartAt Coord3 x).symm z))
  have hw' : SmoothAt 1 w' (here x) :=
    (((Tensorbridge.smoothAt_coords_iff ((chartAt Coord3 x).map_target hy)).mpr (hw _)).comp hψ).of_le le_top
  have hmem := (chartAt Coord3 x).open_target.eventually_mem hy
  have h1 : ∀ᶠ z in 𝓝 (here x), diff (chartAt Coord3 x).symm z (w' z) = w ((chartAt Coord3 x).symm z) :=
    hmem.mono fun z hz ↦ Tensorbridge.diff_symm_chart_apply hz _
  have h2 : ∀ᶠ z in 𝓝 (here x), ∀ k, W.comp x k z = coordProjection k (w' z) := by
    filter_upwards [hmem] with z hz k
    refine congrArg (coordProjection k) ((Tensorbridge.mfderiv_chart ((chartAt Coord3 x).map_target hz) _).trans ?_)
    rw [Tensorbridge.vecAgrees_iff.mp hW]
    exact congrArg _ ((Tensorbridge.tangentEquiv _).symm_apply_apply _)
  have t1 : ∑ k, covVector (g.coeff x) (W.comp x) k k (here x) =
      LinearMap.trace ℝ Coord3 (covField (G.pull (chartAt Coord3 x).symm) w' (here x)).toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Tensorbridge.covVector_eq (hg.local_agreement hy) hw' h2]
    simp [coordProjection, e, EuclideanSpace.inner_single_left]
  have hc := Tensorbridge.covField_pull hg.smooth hψ hi hw hw' h1
  have t2 : LinearMap.trace ℝ Coord3 (covField G w ((chartAt Coord3 x).symm (here x))).toLinearMap =
      LinearMap.trace ℝ Coord3 (covField (G.pull (chartAt Coord3 x).symm) w' (here x)).toLinearMap := by
    obtain ⟨L, hL⟩ := hi
    rw [← LinearMap.trace_conj' (covField (G.pull (chartAt Coord3 x).symm) w' (here x)).toLinearMap L.toLinearEquiv]
    congr 1
    ext1 v
    have h3 := hc (L.symm v)
    rw [← hL] at h3
    exact ((h3.trans (congrArg (covField G w _) (L.apply_symm_apply v)))).symm
  rw [t1, ← t2, symm_here]
  rfl

/-! ### Reilly's formula -/

/-- The divergence of the one-form `Δφ dφ - D²φ(∇φ, ·)`. -/
theorem divergence_reilly (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) :
    (tangentBundle X).dual.SmoothSection ⊤
      (laplacian G φ • diff φ - fun y ↦ G y (gradient G φ y) ∘L gradD G φ y) ∧
    ∀ x, covariantDivergence G (laplacian G φ • diff φ - fun y ↦ G y (gradient G φ y) ∘L gradD G φ y) x =
      laplacian G φ x ^ 2 - formInner G (hessian G φ) (hessian G φ) x - g.ricciGradient φ x := by
  have hG := hg.smooth
  have h1 : (tangentBundle X).dual.SmoothSection ⊤ (fun y ↦ G y (gradient G φ y) ∘L gradD G φ y) := fun x ↦
    Bundle.SmoothSectionWithin.clm_comp ((hG x).smoothSectionWithin.clm_apply (smooth_gradient hG hφ x))
      (smooth_gradD hG hφ x)
  have h2 : (tangentBundle X).dual.SmoothSection ⊤ (laplacian G φ • diff φ) := fun x ↦
    Bundle.SmoothSectionWithin.smul (smooth_laplacian hG hφ x) (smooth_diff_section hφ x)
  refine ⟨fun x ↦ (h2 x).sub (h1 x), fun x ↦ ?_⟩
  have h3 : covariantDivergence G (laplacian G φ • diff φ - fun y ↦ G y (gradient G φ y) ∘L gradD G φ y) x =
      covariantDivergence G (laplacian G φ • diff φ) x -
        covariantDivergence G (fun y ↦ G y (gradient G φ y) ∘L gradD G φ y) x :=
    Bundle.covariantDivergenceWithin_sub (P := (1 : VectorBundle X ℝ)) uniqueDiffOnLeaves_univ (mem_univ x)
      ((h2 x).of_le le_top) ((h1 x).of_le le_top)
  have h4 := bochner_divergence hG hφ x
  rw [h3, ricciGradient_eq hg hφ]
  change _ = laplacian G φ x ^ 2 - (G x).hom (G x).dual (hessian G φ x) (hessian G φ x) - _
  linarith

/-- **Reilly's formula** for the Neumann potential, in averages:
`(1/V) ∫_{∂𝒟} h(∇^∂ φ, ∇^∂ φ) dA = ⟨(Δφ)²⟩ - ⟨|D²φ|²⟩ - ⟨Ric(∇φ, ∇φ)⟩`. -/
theorem reilly (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (hN : ∀ x ∈ U.boundary, g.normalDeriv U φ x = 0) :
    g.boundaryIntegral U (fun x ↦ g.secondForm U x (g.tangentialGradient U φ x)) =
      g.volumeOn U * g.meanOn U fun x ↦
        laplacian G φ x ^ 2 - formInner G (hessian G φ) (hessian G φ) x - g.ricciGradient φ x := by
  have hf := U.smooth'
  have hG := hg.smooth
  obtain ⟨hα, hdiv⟩ := divergence_reilly hg hφ
  have hu := fun x hx ↦ secondForm_integrand (U := U) hg hφ (x := x) hx
  rw [boundaryIntegral_eq hg U ?_ hα ?_]
  · congr 2
    exact funext hdiv
  · exact continuousOn_secondForm hg hφ
  · intro x hx
    have h0 := neumann_iff hg hφ x (hN x hx) hx
    rw [hu x (U.diff_ne_zero hx), h0, zero_div, zero_smul, sub_zero]
    have h1 := hessian_boundary hg hφ hN hx
    have h2 : (laplacian G φ • diff φ - fun y ↦ G y (gradient G φ y) ∘L gradD G φ y) x (gradient G U.f x) =
        laplacian G φ x * diff φ x (gradient G U.f x) - G x (gradient G φ x) (gradD G φ x (gradient G U.f x)) := rfl
    rw [h2, h0, mul_zero, zero_sub, (hG.isGram x).symm, gradD_symm hG hφ]
    have h3 : hessian G φ x (gradient G φ x) (gradient G U.f x) =
        G x (gradD G φ x (gradient G φ x)) (gradient G U.f x) := by rw [hessian_eq hG hφ]; rfl
    rw [← h3, h1, neg_neg]

/-! ### The Neumann problem and the shear flux -/

section Neumann

variable (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hφ : g.IsNeumannPotential U θ φ)

include hg hφ

theorem neumann_laplacian {x : X} (hx : x ∈ U.carrier) : laplacian G φ x = θ x - g.meanOn U θ := by
  rw [← laplacian_eq hg (Smooth.of_contMDiff hφ.1)]
  exact hφ.2.1 x hx

theorem mean_laplacian_sq : g.meanOn U (fun x ↦ laplacian G φ x ^ 2) = g.varianceOn U θ := by
  rw [Metric3.varianceOn]
  exact meanOn_congr hg U fun x hx ↦ by rw [neumann_laplacian hg hφ hx]

include hθ

/-- Green's identity: `⟨dθ(∇φ)⟩_𝒟 = -Var_𝒟(θ)`. -/
theorem mean_green : g.meanOn U (fun x ↦ diff θ x (gradient G φ x)) = -g.varianceOn U θ := by
  have hG := hg.smooth
  have hs := Smooth.of_contMDiff hφ.1
  have hα : (tangentBundle X).dual.SmoothSection ⊤ (θ • diff φ) := fun x ↦
    Bundle.SmoothSectionWithin.smul (hθ x) (smooth_diff_section hs x)
  have h1 := tendsto_layer_of_eq hG U.smooth' U.compact (fun x hx ↦ U.diff_ne_zero hx) (u := fun _ ↦ 0)
    continuousOn_const hα fun x hx ↦ by
      change 0 = θ x * diff φ x (gradient G U.f x)
      rw [neumann_iff hg hs x (hφ.2.2 x hx) hx, mul_zero]
  simp only [integral_zero, mul_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [integral_domain hg] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_left (volumeOn_pos hg U).ne'
  have h4 : ∀ x, covariantDivergence G (θ • diff φ) x = θ x * laplacian G φ x + diff θ x (gradient G φ x) := fun x ↦ by
    have h5 := Bundle.covariantDivergenceWithin_smul (P := (1 : VectorBundle X ℝ)) (g := G) (A := 0)
      (f := θ) (α := diff φ) uniqueDiffOnLeaves_univ (mem_univ x) Bundle.regularWithin_one (hG.isGram x)
      ((hθ x).of_le le_top) ((smooth_diff_section hs x).of_le le_top)
    refine h5.trans ?_
    have h6 : covariantDivergence G (diff φ) x = laplacian G φ x :=
      (congrFun (laplacianWithin_eq_covariantDivergenceWithin (g := G) (f := φ) (s := univ)) x).symm
    change θ x • covariantDivergence G (diff φ) x + diff φ x (gradient G θ x) = _
    rw [h6, diff_gradient_comm hg φ θ, smul_eq_mul]
  have hcθ := hθ.continuous
  have hcL : Continuous (laplacian G φ) := (smooth_laplacian hG hs).continuous
  have hcg := continuous_pair hG (smooth_diff_section hθ) (smooth_gradient hG hs)
  rw [show covariantDivergence G (θ • diff φ) = fun x ↦ θ x * laplacian G φ x + diff θ x (gradient G φ x) from
    funext h4, meanOn_add hg U (u := fun x ↦ θ x * laplacian G φ x) (u' := fun x ↦ diff θ x (gradient G φ x))
    (hcθ.mul hcL) hcg] at h3
  have h7 : g.meanOn U (fun x ↦ θ x * laplacian G φ x) = g.varianceOn U θ := by
    have h8 : g.meanOn U (fun x ↦ θ x * laplacian G φ x) =
        g.meanOn U fun x ↦ (θ x - g.meanOn U θ) ^ 2 + (g.meanOn U θ * θ x + -(g.meanOn U θ ^ 2)) :=
      meanOn_congr hg U fun x hx ↦ by rw [neumann_laplacian hg hφ hx]; ring
    rw [h8, meanOn_add hg U (u := fun x ↦ (θ x - g.meanOn U θ) ^ 2)
      (u' := fun x ↦ g.meanOn U θ * θ x + -(g.meanOn U θ ^ 2)) ((hcθ.sub continuous_const).pow 2)
      ((continuous_const.mul hcθ).add continuous_const),
      meanOn_add hg U (u := fun x ↦ g.meanOn U θ * θ x) (u' := fun _ ↦ -(g.meanOn U θ ^ 2))
        (continuous_const.mul hcθ) continuous_const, meanOn_const_mul hg, meanOn_const hg]
    rw [Metric3.varianceOn]; ring
  linarith

omit hφ in
/-- `B_σ = ⅔ ⟨dθ(∇φ)⟩ + ½ ⟨σ·S⟩`, before the Neumann condition is used. -/
theorem shearFlux_eq (hs : Smooth ⊤ φ) {σ : SymTensor X} {τ : X → Gram Coord3} (hτ : SmoothSym τ)
    (hA : Agrees σ.comp τ) (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x)) :
    g.shearFlux U σ φ = 2 / 3 * g.meanOn U (fun x ↦ diff θ x (gradient G φ x)) +
      1 / 2 * g.meanOn U (formInner G τ (shearField G φ)) := by
  have hG := hg.smooth
  have hf := U.smooth'
  have hgφ := smooth_gradient hG hs
  have hgf := smooth_gradient hG hf
  have hα : (tangentBundle X).dual.SmoothSection ⊤ (fun y ↦ (τ y).flip (gradient G φ y)) := fun x ↦
    ((hτ.smooth x).clm_flip).clm_apply (hgφ x)
  have hu := fun x hx ↦ shear_integrand (U := U) hg hs hA (x := x) hx
  rw [Metric3.shearFlux, boundaryIntegral_eq hg U ?_ hα ?_, one_div, inv_mul_cancel_left₀ (volumeOn_pos hg U).ne',
    ← meanOn_const_mul hg, ← meanOn_const_mul hg,
    ← meanOn_add hg U (u := fun x ↦ 2 / 3 * diff θ x (gradient G φ x))
      (u' := fun x ↦ 1 / 2 * formInner G τ (shearField G φ) x)
      (continuous_const.mul (continuous_pair hG (smooth_diff_section hθ) hgφ))
      (continuous_const.mul (smooth_formInner hG hτ (smoothSym_shear hG hs)).continuous)]
  · refine meanOn_congr hg U fun x hx ↦ ?_
    have h1 := divergence_contraction hG hτ.smooth hgφ x
    have h2 := formInner_killing hG hτ (gradient G φ) x (by
      have := htr x hx
      rwa [hA.trace hg (here_mem_target x), symm_here] at this)
    rw [killingField_gradient hG hs] at h2
    have h3 : divTensor G τ x = (2 / 3 : ℝ) • diff θ x := linear_ext_here (x := x) fun i ↦ by
      rw [← divergence_eq hg hτ hA, hmom x hx i, partial_eq_diff hθ]; rfl
    refine h1.trans ?_
    rw [h3, h2]
    simp only [smul_apply, smul_eq_mul]
    ring
  · exact (continuous_form hg hτ.smooth hgφ hgf).continuousOn.congr fun x hx ↦ hu x hx
  · intro x hx
    rw [hu x (U.diff_ne_zero hx), hτ.symm]; rfl

end Neumann

/-! ### Theorem 6 -/

/-- The three averages behind Theorem 6, with `K = K_φ^𝒟`, `H = H_φ^∂𝒟`, `B = B_σ` and `V = Var_𝒟(θ)`:
`⟨|S|²⟩ = (8/3) V (1 - (3/2)(K + H))`, `⟨σ·S⟩ = (4/3) V (1 + 3B/(2V))`, and `0 ≤ ⟨|σ - c S|²⟩`. -/
theorem averages_six (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} {τ : X → Gram Coord3} (hτ : SmoothSym τ)
    (hA : Agrees σ.comp τ) (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x)) :
    g.meanOn U (formInner G (shearField G φ) (shearField G φ)) = 8 / 3 * g.varianceOn U θ *
      (1 - 3 / 2 * (g.alignmentOn U θ φ + g.boundaryAlignment U θ φ)) ∧
    g.meanOn U (formInner G τ (shearField G φ)) =
      4 / 3 * g.varianceOn U θ * (1 + 3 * g.shearFlux U σ φ / (2 * g.varianceOn U θ)) ∧
    ∀ c : ℝ, 0 ≤ g.meanOn U (formInner G τ τ) - 2 * c * g.meanOn U (formInner G τ (shearField G φ)) +
      c ^ 2 * g.meanOn U (formInner G (shearField G φ) (shearField G φ)) := by
  have hG := hg.smooth
  have hs := Smooth.of_contMDiff hφ.1
  have hSs := smoothSym_shear hG hs
  have hV := volumeOn_pos hg U
  have hcL : Continuous (laplacian G φ) := (smooth_laplacian hG hs).continuous
  have hHs : SmoothSym (hessian G φ) := ⟨smooth_hessian hg hs, fun x u v ↦ by
    rw [hessian_eq hG hs]; exact gradD_symm hG hs x u v⟩
  have hcH := (smooth_formInner hG hHs hHs).continuous
  have hcR := continuous_ricciGradient hg hs
  refine ⟨?_, ?_, fun c ↦ ?_⟩
  · have h1 := reilly hg hs (U := U) hφ.2.2
    have h2 : g.boundaryAlignment U θ φ * g.varianceOn U θ = g.meanOn U fun x ↦
        laplacian G φ x ^ 2 - formInner G (hessian G φ) (hessian G φ) x - g.ricciGradient φ x := by
      rw [Metric3.boundaryAlignment, h1]
      field_simp
    rw [show (fun x ↦ laplacian G φ x ^ 2 - formInner G (hessian G φ) (hessian G φ) x - g.ricciGradient φ x) =
        fun x ↦ (laplacian G φ x ^ 2 + -1 * formInner G (hessian G φ) (hessian G φ) x) + -1 * g.ricciGradient φ x from
        funext fun x ↦ by ring,
      meanOn_add hg U (u := fun x ↦ laplacian G φ x ^ 2 + -1 * formInner G (hessian G φ) (hessian G φ) x)
        (u' := fun x ↦ -1 * g.ricciGradient φ x) ((hcL.pow 2).add (continuous_const.mul hcH))
        (continuous_const.mul hcR),
      meanOn_add hg U (u := fun x ↦ laplacian G φ x ^ 2)
        (u' := fun x ↦ -1 * formInner G (hessian G φ) (hessian G φ) x) (hcL.pow 2) (continuous_const.mul hcH),
      meanOn_const_mul hg, meanOn_const_mul hg, mean_laplacian_sq hg hφ] at h2
    have h3 : g.alignmentOn U θ φ * g.varianceOn U θ = g.meanOn U (g.ricciGradient φ) := by
      rw [Metric3.alignmentOn, div_mul_cancel₀ _ hvar.ne']
    have h4 : g.meanOn U (formInner G (shearField G φ) (shearField G φ)) =
        4 * g.meanOn U (formInner G (hessian G φ) (hessian G φ)) + -(4 / 3) * g.varianceOn U θ := by
      rw [← mean_laplacian_sq hg hφ, ← meanOn_const_mul hg, ← meanOn_const_mul hg,
        ← meanOn_add hg U (u := fun x ↦ 4 * formInner G (hessian G φ) (hessian G φ) x)
          (u' := fun x ↦ -(4 / 3) * laplacian G φ x ^ 2) (continuous_const.mul hcH) (continuous_const.mul (hcL.pow 2))]
      refine congrArg (g.meanOn U) (funext fun x ↦ ?_)
      rw [formInner_shear_self hG hs]
      simp only [formInner]
      ring
    rw [h4]
    linarith
  · have h1 := shearFlux_eq hg hθ (U := U) hs hτ hA htr hmom
    rw [mean_green hg hθ hφ] at h1
    have := hvar.ne'
    field_simp
    linarith
  · have h0 := meanOn_nonneg hg U (u := formInner G (fun x ↦ τ x - c • shearField G φ x)
      (fun x ↦ τ x - c • shearField G φ x)) fun x _ ↦ formInner_nonneg hG _ x
    have cTT := (smooth_formInner hG hτ hτ).continuous
    have cTS := (smooth_formInner hG hτ hSs).continuous
    have cSS := (smooth_formInner hG hSs hSs).continuous
    rw [show formInner G (fun x ↦ τ x - c • shearField G φ x) (fun x ↦ τ x - c • shearField G φ x) = fun x ↦
        (formInner G τ τ x + -(2 * c) * formInner G τ (shearField G φ) x) +
          c ^ 2 * formInner G (shearField G φ) (shearField G φ) x from
      funext fun x ↦ (formInner_sub_smul hG τ (shearField G φ) _ x).trans (by ring),
      meanOn_add hg U (u := fun x ↦ formInner G τ τ x + -(2 * c) * formInner G τ (shearField G φ) x)
        (u' := fun x ↦ c ^ 2 * formInner G (shearField G φ) (shearField G φ) x)
        (cTT.add (continuous_const.mul cTS)) (continuous_const.mul cSS),
      meanOn_add hg U (u' := fun x ↦ -(2 * c) * formInner G τ (shearField G φ) x) cTT (continuous_const.mul cTS),
      meanOn_const_mul hg, meanOn_const_mul hg] at h0
    linarith

theorem theorem_6_aux (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x)) :
    let K := g.alignmentOn U θ φ
    let H := g.boundaryAlignment U θ φ
    let B := g.shearFlux U σ φ
    let V := g.varianceOn U θ
    K + H ≤ 2 / 3 ∧ (K + H = 2 / 3 ↔ ∀ x ∈ U.carrier, g.shearPotential φ x (here x) = 0) ∧
      (K + H = 2 / 3 → B = -(2 / 3) * V) ∧
      (K + H < 2 / 3 →
        g.backreactionOn U θ σ ≤ 2 / 3 * (1 - (1 + 3 * B / (2 * V)) ^ 2 / (1 - 3 / 2 * (K + H))) * V) := by
  intro K H B V
  have hG := hg.smooth
  have hs := Smooth.of_contMDiff hφ.1
  have hV : 0 < V := hvar
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  obtain ⟨a1, a2, a3⟩ := averages_six hg hθ hvar hφ hτ hA htr hmom
  have hs0 : 0 ≤ g.meanOn U (formInner G (shearField G φ) (shearField G φ)) :=
    meanOn_nonneg hg U fun x _ ↦ formInner_nonneg hG _ x
  have hd : 0 ≤ 1 - 3 / 2 * (K + H) := gap_of_square hvar a1 hs0
  have hcS := (smooth_formInner hG (smoothSym_shear hG hs) (smoothSym_shear hG hs)).continuous
  have hS : K + H = 2 / 3 → ∀ x ∈ U.carrier, shearField G φ x = 0 := fun h x hx ↦ by
    have h1 : g.meanOn U (formInner G (shearField G φ) (shearField G φ)) = 0 := by
      rw [a1]; change 8 / 3 * V * (1 - 3 / 2 * (K + H)) = 0
      rw [h]; ring
    exact (formInner_self_eq_zero hG _ x).mp
      (eq_zero_of_meanOn_eq_zero hg U hcS (formInner_nonneg hG _) h1 x hx)
  refine ⟨by linarith, ⟨fun h x hx ↦ ((agrees_shear hg hs).eq_zero_iff x).mpr (hS h x hx), fun h ↦ ?_⟩, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · have h1 : g.meanOn U (formInner G (shearField G φ) (shearField G φ)) = 0 := by
      rw [meanOn_congr hg U (u' := fun _ ↦ 0) fun x hx ↦ (formInner_self_eq_zero hG _ x).mpr
        (((agrees_shear hg hs).eq_zero_iff x).mp (h x hx)), meanOn_const hg]
    rw [a1] at h1
    have h2 : 1 - 3 / 2 * (K + H) = 0 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    linarith
  · have h1 : g.meanOn U (formInner G τ (shearField G φ)) = 0 := by
      rw [meanOn_congr hg U (u' := fun _ ↦ 0) fun x hx ↦ by simp [formInner, hS h x hx], meanOn_const hg]
    rw [a2] at h1
    have h2 : 1 + 3 * B / (2 * V) = 0 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    field_simp at h2
    linarith
  · have h1 := sourced_algebra (t := 0) hvar (by linarith : 0 < 1 - 3 / 2 * (K + H)) a1 a2 a3
    rw [Metric3.backreactionOn, normSq_eq hg hA]
    simpa using h1

/-- `K_φ^𝒟 ≥ 0` for a non-negative Ricci tensor on the domain. -/
theorem alignmentOn_nonneg (hg : Agreement3 g G) (hvar : 0 < g.varianceOn U θ)
    (hR : ∀ x ∈ U.carrier, ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, ricci (g.coeff x) i j (here x) * v i * v j) :
    0 ≤ g.alignmentOn U θ φ :=
  div_nonneg (meanOn_nonneg hg U fun x hx ↦ hR x hx fun i ↦ g.gradient φ x i) hvar.le

/-- A boundary integral of a function that vanishes on the boundary is zero. -/
theorem boundaryIntegral_zero (hg : Agreement3 g G) (U : SmoothDomain X) {u : X → ℝ}
    (hu : ContinuousOn (fun x ↦ u x * g.gradNorm U.f x) {x | diff U.f x ≠ 0}) (h0 : ∀ x ∈ U.boundary, u x = 0) :
    g.boundaryIntegral U u = 0 := by
  refine Tendsto.limUnder_eq ?_
  rw [hg.vol]
  exact tendsto_layer_zero_of_continuousOn hg.smooth U.smooth' U.compact (fun x hx ↦ U.diff_ne_zero hx) hu
    fun x hx ↦ by rw [h0 x hx, zero_mul]

theorem boundaryAlignment_zero (hg : Agreement3 g G) (U : SmoothDomain X) (hφ : Smooth ⊤ φ)
    (htan : ∀ x ∈ U.boundary, ∀ i, g.tangentialGradient U φ x i = 0) : g.boundaryAlignment U θ φ = 0 := by
  rw [Metric3.boundaryAlignment, boundaryIntegral_zero hg U ?_ fun x hx ↦ by simp [Metric3.secondForm, htan x hx],
    zero_div]
  exact continuousOn_secondForm hg hφ

theorem shearFlux_zero (hg : Agreement3 g G) (U : SmoothDomain X) (hφ : Smooth ⊤ φ) (σ : SymTensor X)
    (hN : ∀ x ∈ U.boundary, g.normalDeriv U φ x = 0)
    (htan : ∀ x ∈ U.boundary, ∀ i, g.tangentialGradient U φ x i = 0) : g.shearFlux U σ φ = 0 := by
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  have h0 : ∀ x ∈ U.boundary, ∀ i, g.gradient φ x i = 0 := fun x hx i ↦ by
    have := htan x hx i
    rwa [Metric3.tangentialGradient, hN x hx, zero_mul, sub_zero] at this
  rw [Metric3.shearFlux, boundaryIntegral_zero hg U ?_ fun x hx ↦ by simp [h0 x hx], mul_zero]
  exact (continuous_form hg hτ.smooth (smooth_gradient hg.smooth hφ)
    (smooth_gradient hg.smooth U.smooth')).continuousOn.congr fun x hx ↦ shear_integrand hg hφ hA hx

/-- **The divergence theorem**, `∫_{∂𝒟} ⟨W, ν⟩ dA = ∫_𝒟 div W dV`. -/
theorem boundaryIntegral_gauss_aux (hg : Agreement3 g G) (U : SmoothDomain X) (W : VecField X) :
    g.boundaryIntegral U (fun x ↦ ∑ i, ∑ j, g.coeff x (here x) i j * W.comp x i (here x) * g.normal U x j) =
      ∫ x in U.interior, ∑ k, covVector (g.coeff x) (W.comp x) k k (here x) ∂g.vol := by
  obtain ⟨w, hw, hW⟩ := exists_field W
  have hG := hg.smooth
  have hα : (tangentBundle X).dual.SmoothSection ⊤ (fun y ↦ G y (w y)) := fun x ↦
    (hG x).smoothSectionWithin.clm_apply (hw x)
  have hwx : ∀ x, diff (chartAt Coord3 x).symm (here x) (∑ k, W.comp x k (here x) • e k) = w x := fun x ↦ by
    have := hW x (here x) (here_mem_target x)
    rwa [symm_here] at this
  have hu : ∀ x, diff U.f x ≠ 0 →
      (∑ i, ∑ j, g.coeff x (here x) i j * W.comp x i (here x) * g.normal U x j) * g.gradNorm U.f x =
        G x (w x) (gradient G U.f x) := fun x hx ↦ by
    rw [form_sum hg (agrees_coeff hg), hwx, normal_eq hg, map_smul, smul_eq_mul]
    have := (gradNorm_pos hg U.smooth' hx).ne'
    field_simp
  rw [boundaryIntegral_eq hg U ((continuous_pair hG hα (smooth_gradient hG U.smooth')).continuousOn.congr
    fun x hx ↦ hu x hx) hα fun x hx ↦ hu x (U.diff_ne_zero hx), ← integral_domain hg, hg.vol]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h1 : covariantDivergence G (fun y ↦ G y (w y)) x = divergence G w x :=
    covariantDivergenceWithin_flat uniqueDiffOnLeaves_univ (mem_univ x) ((hG x).of_le le_top) ((hw x).of_le le_top)
  exact h1.trans (divergence_chart hg hw hW x).symm

end Domain

end CosmicBackreaction

end
