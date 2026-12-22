-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Divergence
public import OAI.Yamabe.Manifolds.BumpExistence
public import OAI.Yamabe.Manifolds.PartitionOfUnity
public import OAI.Yamabe.Manifolds.ConvexGluing

@[expose] public section

/-!
# The divergence theorem on `{f < 0}`, with the boundary integral as a limit over thin layers

`f` is a smooth function with `{f ≤ 0}` compact and `df ≠ 0` where `f = 0`.

The proof tests the divergence theorem for one-forms of compact support with `B(f) α`, where `B` is a primitive
of a continuous function that approximates the indicator of `(-ε, 0)`. This gives the exact identity
`∫_{-ε < f < 0} α(∇f) = ∫_{f < 0} min(-f, ε) div α`, and then `ε → 0`.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

namespace Collar

/-! ## Functions of one variable -/

section Ramp

/-- A continuous function with values in `[0, 1]` that vanishes outside `(-ε, 0)` and tends to 1 inside. -/
def ramp (ε : ℝ) (n : ℕ) (t : ℝ) : ℝ := min 1 (n * max 0 (min (t + ε) (-t)))

theorem continuous_ramp (ε : ℝ) (n : ℕ) : Continuous (ramp ε n) := by
  unfold ramp; fun_prop

theorem ramp_nonneg (ε : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ ramp ε n t :=
  le_min zero_le_one (mul_nonneg n.cast_nonneg (le_max_left _ _))

theorem ramp_le_one (ε : ℝ) (n : ℕ) (t : ℝ) : ramp ε n t ≤ 1 := min_le_left _ _

theorem abs_ramp_le (ε : ℝ) (n : ℕ) (t : ℝ) : |ramp ε n t| ≤ 1 := by
  rw [abs_of_nonneg (ramp_nonneg ε n t)]; exact ramp_le_one ε n t

theorem ramp_eq_zero {ε : ℝ} {t : ℝ} (h : t ∉ Ioo (-ε) 0) (n : ℕ) : ramp ε n t = 0 := by
  have h1 : min (t + ε) (-t) ≤ 0 := by
    by_contra hn
    obtain ⟨h2, h3⟩ := lt_min_iff.mp (not_le.mp hn)
    exact h ⟨by linarith, by linarith⟩
  rw [ramp, max_eq_left h1, mul_zero, min_eq_right zero_le_one]

theorem ramp_of_nonneg {ε t : ℝ} (ht : 0 ≤ t) (n : ℕ) : ramp ε n t = 0 :=
  ramp_eq_zero (fun h ↦ absurd h.2 (not_lt.mpr ht)) n

theorem tendsto_ramp (ε t : ℝ) :
    Tendsto (fun n ↦ ramp ε n t) atTop (𝓝 ((Ioo (-ε) 0).indicator (fun _ ↦ (1 : ℝ)) t)) := by
  by_cases h : t ∈ Ioo (-ε) 0
  · rw [indicator_of_mem h]
    have hd : 0 < max 0 (min (t + ε) (-t)) :=
      lt_max_of_lt_right (lt_min (by linarith [h.1]) (by linarith [h.2]))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd |>.eventually_ge_atTop 1]
      with n hn
    exact (min_eq_left hn).symm
  · rw [indicator_of_notMem h]
    simp only [ramp_eq_zero h, tendsto_const_nhds]

/-- The primitive of `-ramp` that vanishes on `[0, ∞)`. -/
def mass (ε : ℝ) (n : ℕ) (t : ℝ) : ℝ := ∫ r in t..0, ramp ε n r

theorem hasDerivAt_mass (ε : ℝ) (n : ℕ) (t : ℝ) : HasDerivAt (mass ε n) (-ramp ε n t) t :=
  intervalIntegral.integral_hasDerivAt_left ((continuous_ramp ε n).intervalIntegrable _ _)
    ((continuous_ramp ε n).stronglyMeasurableAtFilter _ _) (continuous_ramp ε n).continuousAt

theorem mass_of_nonneg {ε t : ℝ} (ht : 0 ≤ t) (n : ℕ) : mass ε n t = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr ↦ ramp_of_nonneg ?_ n)
  rw [uIoc_of_ge ht] at hr
  exact hr.1.le

theorem abs_mass_le (ε : ℝ) (n : ℕ) (t : ℝ) : |mass ε n t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 0) (f := ramp ε n) (C := 1)
    fun r _ ↦ abs_ramp_le ε n r
  rwa [one_mul, zero_sub, abs_neg] at h

theorem integral_indicator_layer {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    ∫ r in t..0, (Ioo (-ε) 0).indicator (fun _ ↦ (1 : ℝ)) r = min (-t) ε := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, mul_one]
  have hs : Ioc t 0 ∩ Ioo (-ε) 0 = Ioo (max t (-ε)) 0 := by
    ext r
    simp only [mem_inter_iff, mem_Ioc, mem_Ioo, max_lt_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h2.1⟩, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.1, h2.le⟩, h1.2, h2⟩
  rw [hs, Real.volume_real_Ioo_of_le (max_le ht (by linarith)), zero_sub, ← min_neg_neg, neg_neg]

theorem tendsto_mass {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    Tendsto (fun n ↦ mass ε n t) atTop (𝓝 (min (-t) ε)) := by
  rw [← integral_indicator_layer hε ht]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun n ↦ (continuous_ramp ε n).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun r _ ↦ abs_ramp_le ε n r)
    intervalIntegrable_const (Eventually.of_forall fun r _ ↦ tendsto_ramp ε r)

end Ramp

/-! ## Averages over layers -/

section Average

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f u w : X → ℝ}

theorem integrableOn_layer (hc : IsCompact {x | f x ≤ 0}) (hu : Continuous u) (ε : ℝ) :
    IntegrableOn u {x | -ε < f x ∧ f x < 0} μ :=
  (hu.continuousOn.integrableOn_compact hc).mono_set fun _ hx ↦ hx.2.le

theorem measurableSet_layer (hf : Continuous f) (ε : ℝ) : MeasurableSet {x | -ε < f x ∧ f x < 0} :=
  ((isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)).measurableSet

/-- An inequality on the level set `{f = 0}` holds in all thin layers. -/
theorem eventually_layer_lt (hf : Continuous f) (hc : IsCompact {x | f x ≤ 0}) (hu : Continuous u)
    (hw : Continuous w) (h : ∀ x, f x = 0 → u x < w x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, -ε < f x ∧ f x < 0 → u x < w x := by
  have hC : IsCompact ({x | f x ≤ 0} ∩ {x | w x ≤ u x}) := hc.inter_right (isClosed_le hw hu)
  rcases ({x | f x ≤ 0} ∩ {x | w x ≤ u x}).eq_empty_or_nonempty with he | hne
  · refine Eventually.of_forall fun ε x hx ↦ ?_
    by_contra hn
    have : x ∈ ({x | f x ≤ 0} ∩ {x | w x ≤ u x}) := ⟨hx.2.le, not_lt.mp hn⟩
    rw [he] at this
    exact this
  · obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne hf.continuousOn
    have h0 : f x₀ < 0 := lt_of_le_of_ne hx₀.1 fun h1 ↦ absurd (h x₀ h1) (not_lt.mpr hx₀.2)
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr h0)] with ε hε x hx
    by_contra hn
    have h2 : f x ≤ f x₀ := hmax ⟨hx.2.le, not_lt.mp hn⟩
    linarith [hε.2, hx.1]

/-- A bound on the level set bounds the averages over thin layers. -/
theorem abs_average_le (hf : Continuous f) (hc : IsCompact {x | f x ≤ 0}) (hu : Continuous u)
    (hw : Continuous w) (h : ∀ x, f x = 0 → |u x| < w x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂μ| ≤
      1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, w x ∂μ := by
  filter_upwards [eventually_layer_lt hf hc hu.abs hw h, self_mem_nhdsWithin] with ε hε hpos
  have h1 : 0 ≤ 1 / ε := (one_div_pos.mpr hpos).le
  rw [abs_mul, abs_of_nonneg h1, ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ h1
  refine norm_integral_le_of_norm_le (integrableOn_layer (μ := μ) hc hw ε) ?_
  filter_upwards [ae_restrict_mem (measurableSet_layer hf ε)] with x hx
  exact (hε x hx).le

/-- If the averages of a function `p` that is positive on `{f = 0}` converge, then the averages of a function
that vanishes on `{f = 0}` tend to zero. -/
theorem tendsto_average_zero (hf : Continuous f) (hc : IsCompact {x | f x ≤ 0}) {p : X → ℝ} (hp : Continuous p)
    (hpos : ∀ x, f x = 0 → 0 < p x) {c : ℝ}
    (hlim : Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, p x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hu : Continuous u) (h0 : ∀ x, f x = 0 → u x = 0) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hM : 0 < |c| + 1 := by positivity
  have hδ : 0 < η / (|c| + 1) := div_pos hη hM
  have h1 := abs_average_le (μ := μ) hf hc hu (hp.const_mul (η / (|c| + 1))) fun x hx ↦ by
    rw [h0 x hx, abs_zero]; exact mul_pos hδ (hpos x hx)
  filter_upwards [h1, hlim.eventually_lt_const (show c < |c| + 1 by linarith [le_abs_self c])] with ε h2 h3
  rw [Real.dist_eq, sub_zero]
  refine h2.trans_lt ?_
  rw [integral_const_mul, mul_left_comm]
  calc η / (|c| + 1) * (1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, p x ∂μ)
      < η / (|c| + 1) * (|c| + 1) := mul_lt_mul_of_pos_left h3 hδ
    _ = η := div_mul_cancel₀ _ hM.ne'

theorem average_sub (hc : IsCompact {x | f x ≤ 0}) (hu : Continuous u) (hw : Continuous w) (ε : ℝ) :
    1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, (u x - w x) ∂μ =
      1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂μ - 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, w x ∂μ := by
  rw [integral_sub (integrableOn_layer hc hu ε) (integrableOn_layer hc hw ε), mul_sub]

/-- Existence of the limit passes to uniform limits. -/
theorem exists_limit_of_approx (hf : Continuous f) (hc : IsCompact {x | f x ≤ 0}) {M : ℝ}
    (hone : Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, (1 : ℝ) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 M))
    (hu : Continuous u)
    (happ : ∀ δ > 0, ∃ v : X → ℝ, Continuous v ∧ (∀ x, |u x - v x| < δ) ∧
      ∃ c, Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, v x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    ∃ c, Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun η hη ↦ ?_⟩
  have hM : 0 < |M| + 1 := by positivity
  have hδ : 0 < η / 4 / (|M| + 1) := by positivity
  obtain ⟨v, hv, huv, c, hlim⟩ := happ _ hδ
  have h1 := abs_average_le (μ := μ) (u := fun x ↦ u x - v x) hf hc (hu.sub hv)
    (continuous_const (y := η / 4 / (|M| + 1) * 1)) fun x _ ↦ by rw [mul_one]; exact huv x
  refine ⟨Metric.ball c (η / 2), ?_, fun a ha b hb ↦ ?_⟩
  · rw [mem_map]
    filter_upwards [h1, hone.eventually_lt_const (show M < |M| + 1 by linarith [le_abs_self M]),
      Metric.tendsto_nhds.mp hlim (η / 4) (by positivity)] with ε h2 h3 h4
    rw [integral_const_mul, mul_left_comm] at h2
    have h5 : η / 4 / (|M| + 1) * (1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, (1 : ℝ) ∂μ) < η / 4 :=
      (mul_lt_mul_of_pos_left h3 hδ).trans_eq (div_mul_cancel₀ _ hM.ne')
    have h6 := h2.trans_lt h5
    rw [average_sub hc hu hv, ← Real.dist_eq] at h6
    rw [mem_preimage, Metric.mem_ball]
    linarith [dist_triangle (1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂μ)
      (1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, v x ∂μ) c]
  · linarith [dist_triangle_right a b c, Metric.mem_ball.mp ha, Metric.mem_ball.mp hb]

end Average

/-! ## Functions in the chart at a point -/

section Chart

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [Boundaryless X] {f : X → ℝ}

theorem hasStrictFDerivAt_chart (hf : Smooth ⊤ f) (x : X) :
    HasStrictFDerivAt (f ∘ inverseCoord x) (diff f x) (coord x x) := by
  have hN : leafTarget x ∈ 𝓝 (coord x x) := Boundaryless.inside x
  have hs : SmoothAt 1 (f ∘ inverseCoord x) (coord x x) :=
    ((hf _).of_le le_top).comp ((smoothWithin_inverseCoord x).smoothAt hN)
  have he : diff f x = fderiv ℝ (f ∘ inverseCoord x) (coord x x) := by
    rw [diff, diffWithin, leafTargetOn_univ, fderivWithin_of_mem_nhds hN]
    rfl
  rw [he]
  exact hs.contDiffAt.hasStrictFDerivAt (by simp)

end Chart

end Collar

section Local

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [Boundaryless X] {f q : X → ℝ}

/-- A smooth function `q` that vanishes on `{f = 0}` has `dq = 0` on the kernel of `df` there. -/
theorem diff_eq_zero_of_level (hf : Smooth ⊤ f) (hq : Smooth ⊤ q) (hz : ∀ x, f x = 0 → q x = 0) {x : X}
    (hx : f x = 0) (hreg : diff f x ≠ 0) {v : Coord3} (hv : diff f x v = 0) : diff q x v = 0 := by
  have hx0 : (f ∘ inverseCoord x) (coord x x) = 0 := by
    rw [Function.comp_apply, inverseCoord_coord_self, hx]
  have hext : IsLocalExtrOn (q ∘ inverseCoord x)
      {z | (f ∘ inverseCoord x) z = (f ∘ inverseCoord x) (coord x x)} (coord x x) := by
    left
    refine eventually_nhdsWithin_of_forall fun z hzz ↦ ?_
    have h1 : f (inverseCoord x z) = 0 := (show _ = _ from hzz).trans hx0
    change q (inverseCoord x (coord x x)) ≤ q (inverseCoord x z)
    rw [hz _ h1, inverseCoord_coord_self, hz _ hx]
  obtain ⟨a, b, hab, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (Collar.hasStrictFDerivAt_chart hf x) (Collar.hasStrictFDerivAt_chart hq x)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at h
    rcases smul_eq_zero.mp h with ha | ha
    · exact hab (by rw [ha]; rfl)
    · exact hreg ha
  have h1 : a * diff f x v + b * diff q x v = 0 := DFunLike.congr_fun h v
  rw [hv, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left hb

/-- A regular point of `{f = 0}` is a limit of points with `f < 0`. -/
theorem mem_closure_negative (hf : Smooth ⊤ f) {x : X} (hx : f x = 0) (hreg : diff f x ≠ 0) :
    x ∈ closure {y | f y < 0} := by
  by_contra hn
  have h1 : ∀ᶠ y in 𝓝 x, 0 ≤ f y := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    by_contra hlt
    exact hy (subset_closure (not_le.mp hlt))
  have hN : leafTarget x ∈ 𝓝 (coord x x) := Boundaryless.inside x
  have h2 : Tendsto (inverseCoord x) (𝓝 (coord x x)) (𝓝 x) := by
    have h3 := tendsto_inverseCoord x
    rwa [nhdsWithin_eq_nhds.mpr hN] at h3
  have hmin : IsLocalMin (f ∘ inverseCoord x) (coord x x) := by
    filter_upwards [h2.eventually h1] with z hz
    change f (inverseCoord x (coord x x)) ≤ f (inverseCoord x z)
    rw [inverseCoord_coord_self, hx]
    exact hz
  exact hreg (hmin.hasFDerivAt_eq_zero (Collar.hasStrictFDerivAt_chart hf x).hasFDerivAt)

end Local

section Layers

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [Boundaryless X] {G : Riemannian X} {f : X → ℝ}

namespace Collar

theorem finite_on_compacts (hG : G.SmoothMetric ⊤) : IsFiniteMeasureOnCompacts G.volumeMeasure := by
  have hG1 : G.SmoothMetric 1 := hG.of_le le_top
  letI : IsLocallyFiniteMeasure G.volumeMeasure := hG1.isLocallyFiniteMeasure
  infer_instance

omit [Unparameterized X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [Boundaryless X] in
theorem continuous_covariantDivergence (hG : G.SmoothMetric ⊤) {α : X → Coord3 →L[ℝ] ℝ}
    (hα : (tangentBundle X).dual.SmoothSection ⊤ α) : Continuous (covariantDivergence G α) := by
  have hs : Smooth 0 (covariantDivergence G α) := fun x ↦
    Bundle.SmoothSectionWithin.covariantDivergence_scalar (n := 0) uniqueDiffOnLeaves_univ (mem_univ x)
      ((hG x).of_le le_top) ((hα x).of_le le_top)
  exact hs.continuous

omit [Unparameterized X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [Boundaryless X] in
theorem smooth_apply_gradient (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) {α : X → Coord3 →L[ℝ] ℝ}
    (hα : (tangentBundle X).dual.SmoothSection ⊤ α) : Smooth ⊤ (fun x ↦ α x (gradient G f x)) := fun x ↦
  Bundle.smoothSectionWithin_one.mp ((hα x).clm_apply (smooth_gradient hG hf x))

omit [Unparameterized X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [Boundaryless X] in
/-- The chain rule `∇(B ∘ f) = B'(f) ∇f`. -/
theorem gradient_comp (hf : Smooth ⊤ f) {B b : ℝ → ℝ} (hB : ∀ t, HasDerivAt B (b t) t) (hB1 : Smooth 1 B)
    (x : X) : gradient G (B ∘ f) x = b (f x) • gradient G f x := by
  have h1 : diff (B ∘ f) x = b (f x) • diff f x := by
    rw [diff_comp (hB1 _) ((hf x).of_le le_top), diff_selfModel, (hB (f x)).hasFDerivAt.fderiv]
    ext v
    simp [mul_comm]
  change (G x).inverse (diff (B ∘ f) x) = b (f x) • (G x).inverse (diff f x)
  rw [h1, map_smul]

/-- `∫ B(f) div α = -∫ B'(f) α(∇f)` for a function `B` that vanishes on `[0, ∞)`. -/
theorem integral_comp_divergence (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    {α : X → Coord3 →L[ℝ] ℝ} (hα : (tangentBundle X).dual.SmoothSection ⊤ α) {B b : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (b t) t) (hb : Continuous b) (h0 : ∀ t, 0 ≤ t → B t = 0)
    (h1 : ∀ t, 0 ≤ t → b t = 0) :
    ∫ x, B (f x) * covariantDivergence G α x ∂G.volumeMeasure =
      -∫ x, b (f x) * α x (gradient G f x) ∂G.volumeMeasure := by
  letI := finite_on_compacts hG
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun t ↦ (hB t).continuousAt
  have hB1 : Smooth 1 B := Smooth.of_contDiff (contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hB t).differentiableAt, by rwa [show deriv B = b from funext fun t ↦ (hB t).deriv]⟩)
  have hBf : Smooth 1 (B ∘ f) := fun x ↦ (hB1 _).comp ((hf x).of_le le_top)
  have hα1 : (tangentBundle X).dual.SmoothSection 1 α := fun x ↦ (hα x).of_le le_top
  have hs : (tangentBundle X).dual.SmoothSection 1 ((B ∘ f) • α) := fun x ↦
    Bundle.SmoothSectionWithin.smul (hBf x) (hα1 x)
  have hout {x : X} (hx : x ∉ {x | f x ≤ 0}) : 0 ≤ f x := (not_le.mp hx).le
  have hsupp : HasCompactSupport ((B ∘ f) • α) := HasCompactSupport.intro hc fun x hx ↦ by
    change B (f x) • α x = 0
    rw [h0 _ (hout hx), zero_smul]
  have hzero := integral_covariantDivergence_eq_zero (hG.of_le le_top) hs hsupp
    (fun x hx ↦ (hx (Boundaryless.inside x)).elim)
  have hprod (x : X) : covariantDivergence G ((B ∘ f) • α) x =
      B (f x) * covariantDivergence G α x + b (f x) * α x (gradient G f x) := by
    have h := Bundle.covariantDivergenceWithin_smul (P := (1 : VectorBundle X ℝ)) (g := G) (A := 0)
      (f := B ∘ f) (α := α) uniqueDiffOnLeaves_univ (mem_univ x) Bundle.regularWithin_one (hG.isGram x)
      (hBf x) (hα1 x)
    refine h.trans ?_
    change B (f x) * covariantDivergence G α x + α x (gradient G (B ∘ f) x) = _
    rw [gradient_comp hf hB hB1 x, map_smul, smul_eq_mul]
  have hi1 : Integrable (fun x ↦ B (f x) * covariantDivergence G α x) G.volumeMeasure :=
    ((hBc.comp hf.continuous).mul (continuous_covariantDivergence hG hα)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx ↦ by
        change B (f x) * _ = 0
        rw [h0 _ (hout hx), zero_mul])
  have hi2 : Integrable (fun x ↦ b (f x) * α x (gradient G f x)) G.volumeMeasure :=
    ((hb.comp hf.continuous).mul (smooth_apply_gradient hG hf hα).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx ↦ by
        change b (f x) * _ = 0
        rw [h1 _ (hout hx), zero_mul])
  rw [integral_congr_ae (Eventually.of_forall hprod), integral_add hi1 hi2] at hzero
  linarith

/-- `∫_{-ε < f < 0} α(∇f) = ∫_{f < 0} min(-f, ε) div α`. -/
theorem integral_layer (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    {α : X → Coord3 →L[ℝ] ℝ} (hα : (tangentBundle X).dual.SmoothSection ⊤ α) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in {x | -ε < f x ∧ f x < 0}, α x (gradient G f x) ∂G.volumeMeasure =
      ∫ x in {x | f x < 0}, min (-f x) ε * covariantDivergence G α x ∂G.volumeMeasure := by
  letI := finite_on_compacts hG
  have hfc := hf.continuous
  have hD := continuous_covariantDivergence hG hα
  have hA := (smooth_apply_gradient hG hf hα).continuous
  have hK : MeasurableSet {x | f x ≤ 0} := hc.isClosed.measurableSet
  have hN : MeasurableSet {x | f x < 0} := (isOpen_lt hfc continuous_const).measurableSet
  have hL := measurableSet_layer hfc ε
  have hint {v : X → ℝ} (hv : Continuous v) : Integrable ({x | f x ≤ 0}.indicator v) G.volumeMeasure :=
    (integrable_indicator_iff hK).mpr (hv.continuousOn.integrableOn_compact hc)
  have hid (n : ℕ) : ∫ x, mass ε n (f x) * covariantDivergence G α x ∂G.volumeMeasure =
      ∫ x, ramp ε n (f x) * α x (gradient G f x) ∂G.volumeMeasure := by
    rw [integral_comp_divergence hG hf hc hα (hasDerivAt_mass ε n) (continuous_ramp ε n).neg
      (fun t ht ↦ mass_of_nonneg ht n) (fun t ht ↦ by rw [ramp_of_nonneg ht, neg_zero]), ← integral_neg]
    simp only [neg_mul, neg_neg]
  have hmc (n : ℕ) : Continuous (mass ε n) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_mass ε n t).continuousAt
  have h1 : Tendsto (fun n ↦ ∫ x, mass ε n (f x) * covariantDivergence G α x ∂G.volumeMeasure) atTop
      (𝓝 (∫ x, {x | f x < 0}.indicator (fun x ↦ min (-f x) ε * covariantDivergence G α x) x
        ∂G.volumeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      ({x | f x ≤ 0}.indicator fun x ↦ |f x| * |covariantDivergence G α x|)
      (fun n ↦ (((hmc n).comp hfc).mul hD).aestronglyMeasurable) (hint (hfc.abs.mul hD.abs))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : f x ≤ 0
      · rw [indicator_of_mem (show x ∈ {x | f x ≤ 0} from hx), Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_mass_le ε n _) (abs_nonneg _)
      · rw [indicator_of_notMem (show x ∉ {x | f x ≤ 0} from hx), mass_of_nonneg (not_le.mp hx).le,
          zero_mul, norm_zero]
    · by_cases hx : f x < 0
      · rw [indicator_of_mem (show x ∈ {x | f x < 0} from hx)]
        exact (tendsto_mass hε hx.le).mul_const _
      · rw [indicator_of_notMem (show x ∉ {x | f x < 0} from hx)]
        simp only [mass_of_nonneg (not_lt.mp hx), zero_mul, tendsto_const_nhds]
  have h2 : Tendsto (fun n ↦ ∫ x, ramp ε n (f x) * α x (gradient G f x) ∂G.volumeMeasure) atTop
      (𝓝 (∫ x, {x | -ε < f x ∧ f x < 0}.indicator (fun x ↦ α x (gradient G f x)) x ∂G.volumeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      ({x | f x ≤ 0}.indicator fun x ↦ |α x (gradient G f x)|)
      (fun n ↦ (((continuous_ramp ε n).comp hfc).mul hA).aestronglyMeasurable) (hint hA.abs)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : f x ≤ 0
      · rw [indicator_of_mem (show x ∈ {x | f x ≤ 0} from hx), Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_ramp_le ε n _)
      · rw [indicator_of_notMem (show x ∉ {x | f x ≤ 0} from hx), ramp_of_nonneg (not_le.mp hx).le,
          zero_mul, norm_zero]
    · have h3 := (tendsto_ramp ε (f x)).mul_const (α x (gradient G f x))
      by_cases hx : f x ∈ Ioo (-ε) 0
      · rw [indicator_of_mem (show x ∈ {x | -ε < f x ∧ f x < 0} from hx)]
        rwa [indicator_of_mem hx, one_mul] at h3
      · rw [indicator_of_notMem (show x ∉ {x | -ε < f x ∧ f x < 0} from hx)]
        rwa [indicator_of_notMem hx, zero_mul] at h3
  rw [← integral_indicator hL, ← integral_indicator hN]
  simp only [hid] at h1
  exact tendsto_nhds_unique h2 h1

end Collar

/-- **The divergence theorem.** `(1/ε) ∫_{-ε < f < 0} α(∇f) dV → ∫_{f < 0} div α dV` for a smooth one-form `α`. -/
theorem tendsto_layer_divergence (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    {α : X → Coord3 →L[ℝ] ℝ} (hα : (tangentBundle X).dual.SmoothSection ⊤ α) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, α x (gradient G f x) ∂G.volumeMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in {x | f x < 0}, covariantDivergence G α x ∂G.volumeMeasure)) := by
  letI := Collar.finite_on_compacts hG
  have hfc := hf.continuous
  have hD := Collar.continuous_covariantDivergence hG hα
  have hN : MeasurableSet {x | f x < 0} := (isOpen_lt hfc continuous_const).measurableSet
  have hint : IntegrableOn (fun x ↦ |covariantDivergence G α x|) {x | f x < 0} G.volumeMeasure :=
    (hD.abs.continuousOn.integrableOn_compact hc).mono_set fun x hx ↦
      (show f x < 0 from hx).le
  have h1 : Tendsto (fun ε ↦ ∫ x in {x | f x < 0}, 1 / ε * (min (-f x) ε * covariantDivergence G α x)
      ∂G.volumeMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in {x | f x < 0}, covariantDivergence G α x ∂G.volumeMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |covariantDivergence G α x|)
      (Eventually.of_forall fun ε ↦
        (continuous_const.mul ((hfc.neg.min continuous_const).mul hD)).aestronglyMeasurable) ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem hN] with x hx
      have hε' : (0 : ℝ) < ε := hε
      have h2 : 0 ≤ min (-f x) ε := le_min (neg_nonneg.mpr (le_of_lt hx)) hε'.le
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_of_nonneg (mul_nonneg (one_div_pos.mpr hε').le h2), one_div, inv_mul_le_iff₀ hε', mul_one]
      exact min_le_right _ _
    · filter_upwards [ae_restrict_mem hN] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (show f x < 0 from hx))] with ε hε
      rw [min_eq_right hε.2.le, ← mul_assoc, one_div_mul_cancel hε.1.ne', one_mul]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Collar.integral_layer hG hf hc hα hε, integral_const_mul]

namespace Collar

omit [Unparameterized X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [Boundaryless X] in
theorem smooth_diff (hf : Smooth ⊤ f) : (tangentBundle X).dual.SmoothSection ⊤ (diff f) := fun x ↦
  SmoothWithin.smoothSectionWithin_dual_diffWithin (n := ⊤) (hf x) uniqueDiffOnLeaves_univ (mem_univ x)

omit [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [Boundaryless X] in
theorem diff_gradient_eq (hG : G.SmoothMetric ⊤) (x : X) :
    diff f x (gradient G f x) = (G x).dual (diff f x) (diff f x) := by
  change diff f x ((G x).inverse (diff f x)) = _
  rw [(hG.isGram x).dual_apply]

omit [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [Boundaryless X] in
theorem diff_gradient_nonneg (hG : G.SmoothMetric ⊤) (x : X) : 0 ≤ diff f x (gradient G f x) := by
  rw [diff_gradient_eq hG]
  exact (hG.isGram x).dual.nonneg _

omit [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [Boundaryless X] in
theorem diff_gradient_pos (hG : G.SmoothMetric ⊤) {x : X} (h : diff f x ≠ 0) :
    0 < diff f x (gradient G f x) := by
  refine lt_of_le_of_ne (diff_gradient_nonneg hG x) fun h0 ↦ h ?_
  rw [diff_gradient_eq hG] at h0
  exact (hG.isGram x).dual.self_eq_zero.mp h0.symm

end Collar

/-- The limit over the layers sees only the values on `{f = 0}`. -/
theorem tendsto_layer_zero (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    (hreg : ∀ x, f x = 0 → diff f x ≠ 0) {u : X → ℝ} (hu : Continuous u) (h0 : ∀ x, f x = 0 → u x = 0) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI := Collar.finite_on_compacts hG
  exact Collar.tendsto_average_zero hf.continuous hc
    (Collar.smooth_apply_gradient hG hf (Collar.smooth_diff hf)).continuous
    (fun x hx ↦ Collar.diff_gradient_pos hG (hreg x hx))
    (tendsto_layer_divergence hG hf hc (Collar.smooth_diff hf)) hu h0

namespace Collar

/-- The limit over the layers exists for a smooth function: `u = α(∇f)` on `{f = 0}` with
`α = u (|∇f|² + f²)⁻¹ df`. -/
theorem exists_tendsto_layer_smooth (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    (hreg : ∀ x, f x = 0 → diff f x ≠ 0) {u : X → ℝ} (hu : Smooth ⊤ u) :
    ∃ c : ℝ, Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  letI := finite_on_compacts hG
  let p : X → ℝ := fun x ↦ diff f x (gradient G f x)
  have hp : Smooth ⊤ p := smooth_apply_gradient hG hf (smooth_diff hf)
  have hd (x : X) : p x + f x * f x ≠ 0 := by
    by_cases hx : f x = 0
    · have h1 : 0 < p x := diff_gradient_pos hG (hreg x hx)
      rw [hx, mul_zero, add_zero]
      exact h1.ne'
    · have h1 : 0 ≤ p x := diff_gradient_nonneg hG x
      have h2 : 0 < f x * f x := mul_self_pos.mpr hx
      linarith
  let k : X → ℝ := fun x ↦ u x / (p x + f x * f x)
  have hk : Smooth ⊤ k := fun x ↦ (hu x).div ((hp x).add ((hf x).mul (hf x))) (hd x)
  have hα : (tangentBundle X).dual.SmoothSection ⊤ (k • diff f) := fun x ↦
    Bundle.SmoothSectionWithin.smul (hk x) (smooth_diff hf x)
  have h1 := tendsto_layer_divergence hG hf hc hα
  have hv : Continuous fun x ↦ (k • diff f) x (gradient G f x) := (smooth_apply_gradient hG hf hα).continuous
  have h2 := tendsto_layer_zero hG hf hc hreg (u := fun x ↦ u x - (k • diff f) x (gradient G f x))
    (hu.continuous.sub hv) fun x hx ↦ by
    change u x - u x / (p x + f x * f x) * p x = 0
    have h3 := hd x
    rw [hx, mul_zero, add_zero] at h3 ⊢
    rw [div_mul_cancel₀ _ h3, sub_self]
  refine ⟨_, (h2.add h1).congr fun ε ↦ ?_⟩
  rw [average_sub hc hu.continuous hv, sub_add_cancel]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- Uniform approximation of a continuous function by smooth functions. -/
theorem exists_smooth_near {u : X → ℝ} (hu : Continuous u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : X → ℝ, Smooth ⊤ v ∧ ∀ x, |u x - v x| < δ := by
  obtain ⟨v, hv⟩ := convexGlue_univ (X := X) (E := ℝ) ⊤ (fun x v ↦ SmoothAt ⊤ v x ∧ |u x - v x| < δ)
    (fun x v w hv hw ↦ ⟨hv.1.congr_of_eventuallyEq hw, by rw [hw.self_of_nhds]; exact hv.2⟩)
    (fun x v w hv hw t ht h01 ↦ by
      refine ⟨((smoothAt_const.sub ht).smul hv.1).add (ht.smul hw.1), ?_⟩
      have h0 := h01.self_of_nhds
      have h1 := abs_lt.mp hv.2
      have h2 := abs_lt.mp hw.2
      have h3 : u x - ((1 - t x) • v x + t x • w x) = (1 - t x) * (u x - v x) + t x * (u x - w x) := by
        simp only [smul_eq_mul]; ring
      rw [h3]
      have h4 : (1 - t x) * (u x - v x) + t x * (u x - w x) ∈ Ioo (-δ) δ :=
        (convex_Ioo (-δ) δ) (x := u x - v x) h1 (y := u x - w x) h2 (sub_nonneg.mpr h0.2) h0.1 (by ring)
      exact abs_lt.mpr h4)
    (fun x ↦ ⟨fun _ ↦ u x, by
      filter_upwards [Metric.tendsto_nhds.mp hu.continuousAt δ hδ] with y hy
      exact ⟨smoothAt_const, hy⟩⟩)
  exact ⟨v, fun x ↦ (hv x).1, fun x ↦ (hv x).2⟩

end Collar

/-- The limit over the layers exists for every continuous function. -/
theorem exists_tendsto_layer (hG : G.SmoothMetric ⊤) (hf : Smooth ⊤ f) (hc : IsCompact {x | f x ≤ 0})
    (hreg : ∀ x, f x = 0 → diff f x ≠ 0) {u : X → ℝ} (hu : Continuous u) :
    ∃ c : ℝ, Tendsto (fun ε ↦ 1 / ε * ∫ x in {x | -ε < f x ∧ f x < 0}, u x ∂G.volumeMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  letI := Collar.finite_on_compacts hG
  obtain ⟨M, hM⟩ := Collar.exists_tendsto_layer_smooth hG hf hc hreg (u := fun _ ↦ 1) smooth_const
  refine Collar.exists_limit_of_approx hf.continuous hc hM hu fun δ hδ ↦ ?_
  obtain ⟨v, hv, huv⟩ := Collar.exists_smooth_near hu hδ
  exact ⟨v, hv.continuous, huv, Collar.exists_tendsto_layer_smooth hG hf hc hreg hv⟩

end Layers

end CosmicBackreaction

end
