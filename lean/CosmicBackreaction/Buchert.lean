-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Setup
public import CosmicBackreaction.Defs

@[expose] public section

/-!
# Buchert's averaged equations, proved from the 3+1 form of irrotational dust

The trace of the evolution of the metric gives `∂ₜ √(det γ) = θ √(det γ)` in every chart. So the volume at the time `s`
has the density `J s = exp ∫ₜˢ θ` with respect to the volume at the time `t`. The volume of a set `E` with compact
closure is `V s = ∫_E J s`, and two derivatives under the integral give `V' = ∫_E θ` and `V'' = ∫_E (∂ₜθ + θ²)`.
Raychaudhuri's equation and `a = V^(1/3)` finish the proof.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Buchert

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Topology
open scoped OAI.Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-! ### The determinant of the metric -/

theorem det_matrix3_ne_zero {b : Gram Coord3} (hb : IsGram b) : (matrix3 b).det ≠ 0 := by
  have h : Matrix.of (fun i j ↦ coordProjection j (b.inverse (coordProjection i))) * matrix3 b = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [matrix3, Matrix.of_apply, hb.symm _ (e j)]
    rw [← apply_sum_coords, hb.symm, hb.apply_inverse]
    simp [coordProjection, e]
  exact (Matrix.isUnit_det_of_left_inverse h).ne_zero

/-- Derivative of a determinant along `A' = 2 (c/3 A + S)` with a symmetric `S` of trace zero. -/
theorem hasDerivAt_det {A : ℝ → Mat3} {S : Mat3} {c t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (2 * (c / 3 * A t i j + S i j)) t) (hS : ∀ i j, S i j = S j i)
    (hdet : (A t).det ≠ 0) (htr : ∑ i, ∑ j, (A t)⁻¹ i j * S i j = 0) :
    HasDerivAt (fun s ↦ (A s).det) (2 * c * (A t).det) t := by
  have h1 : ∑ i, ∑ j, (A t).adjugate i j * S i j = 0 := by
    have h2 : ∀ i j, (A t).adjugate i j * S i j = (A t).det * ((A t)⁻¹ i j * S i j) := fun i j ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      field_simp
    simp only [h2, ← Finset.mul_sum, htr, mul_zero]
  simp only [Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one] at h1
  rw [hS 1 0, hS 2 0, hS 2 1] at h1
  have h3 := ((((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).sub (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).sub
    (((hA 0 1).mul (hA 1 0)).mul (hA 2 2))).add (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add
    (((hA 0 2).mul (hA 1 0)).mul (hA 2 1)) |>.sub (((hA 0 2).mul (hA 1 1)).mul (hA 2 0))
  have h4 : (fun s ↦ (A s).det) = fun s ↦ A s 0 0 * A s 1 1 * A s 2 2 - A s 0 0 * A s 1 2 * A s 2 1 -
      A s 0 1 * A s 1 0 * A s 2 2 + A s 0 1 * A s 1 2 * A s 2 0 + A s 0 2 * A s 1 0 * A s 2 1 -
      A s 0 2 * A s 1 1 * A s 2 0 := funext fun s ↦ Matrix.det_fin_three _
  rw [h4]
  refine h3.congr_deriv ?_
  rw [Matrix.det_fin_three, hS 1 0, hS 2 0, hS 2 1]
  simp only [Pi.mul_apply]
  linear_combination 2 * h1

/-- The solution of `d' = 2 θ d` on an interval. -/
theorem eq_mul_exp_sq {d L θ : ℝ → ℝ} {a b t s : ℝ} (hd : ∀ r ∈ Ioo a b, HasDerivAt d (2 * θ r * d r) r)
    (hL : ∀ r ∈ Ioo a b, HasDerivAt L (θ r) r) (ht : t ∈ Ioo a b) (h0 : L t = 0) (hs : s ∈ Ioo a b) :
    d s = d t * Real.exp (L s) ^ 2 := by
  have hq : ∀ r ∈ Ioo a b, HasDerivAt (fun r ↦ d r * Real.exp (-(2 * L r))) 0 r := fun r hr ↦ by
    have h1 := (hd r hr).mul (((hL r hr).const_mul 2).neg.exp)
    refine h1.congr_deriv ?_
    ring
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hq r hr).differentiableAt.differentiableWithinAt) (fun r hr ↦ (hq r hr).deriv) hs ht
  simp only [h0, mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  simp

section Metric

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]

theorem det_coeff_ne_zero (g : Metric3 X) {x : X} {y : Coord3} (hy : y ∈ (chartAt Coord3 x).target) :
    (g.coeff x y).det ≠ 0 :=
  transfer g fun G hG ↦ by
    rw [hG.coefficients hy]
    exact det_matrix3_ne_zero (Agreement3.local_agreement hG hy).self_of_nhds.1.isGram

/-- A trace-free tensor has trace zero in all charts. -/
theorem trace_eq_zero (g : Metric3 X) {σ : SymTensor X} (h : g.TraceFree σ) {x : X} {y : Coord3}
    (hy : y ∈ (chartAt Coord3 x).target) : g.trace σ.comp x y = 0 :=
  transfer g fun G hG ↦ by
    obtain ⟨τ, -, hA⟩ := exists_form σ
    have h1 := h ((chartAt Coord3 x).symm y)
    rw [hA.trace hG (here_mem_target _)] at h1
    have h2 : (chartAt Coord3 ((chartAt Coord3 x).symm y)).symm (here ((chartAt Coord3 x).symm y)) =
        (chartAt Coord3 x).symm y := (chartAt Coord3 _).left_inv (mem_chart_source Coord3 _)
    rw [h2] at h1
    rw [hA.trace hG hy, h1]

/-- `∂ₜ det γ = 2 θ det γ` in every chart. -/
theorem hasDerivAt_det_coeff (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I) {x : X} {y : Coord3}
    (hy : y ∈ (chartAt Coord3 x).target) :
    HasDerivAt (fun s ↦ ((D.γ s).coeff x y).det)
      (2 * D.θ t ((chartAt Coord3 x).symm y) * ((D.γ t).coeff x y).det) t :=
  hasDerivAt_det (S := (D.σ t).comp x y) (fun i j ↦ D.metric_evolution t ht _ _ _) (fun i j ↦ (D.σ t).symm _ _ _)
    (det_coeff_ne_zero _ hy) (trace_eq_zero _ (D.traceFree t ht) hy)

theorem continuousOn_det_coeff (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I) (x : X) :
    ContinuousOn (fun y ↦ ((D.γ t).coeff x y).det) (chartAt Coord3 x).target := by
  have h (i j : Fin 3) : ContinuousOn (fun y ↦ (D.γ t).coeff x y i j) (chartAt Coord3 x).target :=
    (D.smooth_metric x i j).continuousOn.comp (f := fun y ↦ (t, y)) (by fun_prop) fun y hy ↦ ⟨ht, hy⟩
  simp only [Matrix.det_fin_three]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

/-- The time derivative of the expansion is jointly continuous. -/
theorem continuousOn_deriv_expansion (D : DustSpacetime X) :
    ContinuousOn (fun p : ℝ × X ↦ deriv (fun s ↦ D.θ s p.2) p.1) (D.I ×ˢ univ) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X ↦ D.θ q.1 q.2) (p.1, p.2) :=
    D.smooth_expansion.contMDiffAt ((D.isOpen.prod isOpen_univ).mem_nhds hp)
  have h2 : ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun (q : ℝ × X) (s : ℝ) ↦ D.θ s q.2) (p, p.1) :=
    ContMDiffAt.comp (p, p.1) (g := fun q : ℝ × X ↦ D.θ q.1 q.2) (f := fun q : (ℝ × X) × ℝ ↦ (q.2, q.1.2)) h1
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have h3 := ContMDiffAt.mfderiv (m := 0) (fun (q : ℝ × X) (s : ℝ) ↦ D.θ s q.2) Prod.fst h2 contMDiffAt_fst
    (by simp)
  have h5 := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (Prod.fst : ℝ × X → ℝ)
    (fun q : ℝ × X ↦ D.θ q.1 q.2) (fun q : ℝ × X ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ D.θ s q.2) q.1) p
  have h4 : ContinuousAt (fun q : ℝ × X ↦ fderiv ℝ (fun s ↦ D.θ s q.2) q.1) p :=
    h3.continuousAt.congr (.of_forall fun q ↦ (congrFun h5 q).trans mfderiv_eq_fderiv)
  exact h4.clm_apply continuousAt_const

end Metric

/-! ### Volumes with a density -/

section Volume

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]
  [MeasurableSpace X] [BorelSpace X]

theorem measurableSet_inter_preimage {Y Z : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : Y → Z} {U : Set Y} (hU : IsOpen U)
    (hf : ContinuousOn f U) {s : Set Z} (hs : MeasurableSet s) : MeasurableSet (U ∩ f ⁻¹' s) := by
  rw [← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image' (hf.domRestrict.measurable hs)

/-- The volume in a chart is the image of the measure with the density `√(det g)`. -/
theorem restrict_eq_map {g : Metric3 X} {μ : Measure X} (hμ : g.IsVolume μ) (x : X) {s : Set Coord3}
    (hs : MeasurableSet s) (hsub : s ⊆ (chartAt Coord3 x).target) :
    μ.restrict ((chartAt Coord3 x).symm '' s) =
      ((volume.restrict s).withDensity fun y ↦ ENNReal.ofReal (Real.sqrt (g.coeff x y).det)).map
        (chartAt Coord3 x).symm := by
  have hc := (chartAt Coord3 x).continuousOn_symm
  have hae : AEMeasurable (chartAt Coord3 x).symm
      ((volume.restrict s).withDensity fun y ↦ ENNReal.ofReal (Real.sqrt (g.coeff x y).det)) :=
    ((hc.mono hsub).aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  ext A hA
  have h1 : A ∩ (chartAt Coord3 x).symm '' s = (chartAt Coord3 x).symm '' ((chartAt Coord3 x).symm ⁻¹' A ∩ s) := by
    rw [inter_comm _ s, image_inter_preimage, inter_comm]
  have h2 : MeasurableSet ((chartAt Coord3 x).symm ⁻¹' A ∩ s) := by
    have h3 := (measurableSet_inter_preimage (chartAt Coord3 x).open_target hc hA).inter hs
    convert h3 using 1
    ext y
    constructor
    · exact fun h ↦ ⟨⟨hsub h.2, h.1⟩, h.2⟩
    · exact fun h ↦ ⟨h.1.2, h.2⟩
  rw [Measure.restrict_apply hA, h1, hμ x _ h2 (inter_subset_right.trans hsub),
    Measure.map_apply_of_aemeasurable hae hA, withDensity_apply', Measure.restrict_restrict' hs]

/-- If `det g' = J² det g` in all charts, then `J dV` is the volume of `g'`. -/
theorem isVolume_withDensity {g g' : Metric3 X} {μ : Measure X} (hμ : g.IsVolume μ) {J : X → ℝ} (hJ : Continuous J)
    (hJ0 : ∀ x, 0 ≤ J x) (hg : ∀ x, ContinuousOn (fun y ↦ (g.coeff x y).det) (chartAt Coord3 x).target)
    (h : ∀ x, ∀ y ∈ (chartAt Coord3 x).target,
      (g'.coeff x y).det = (g.coeff x y).det * J ((chartAt Coord3 x).symm y) ^ 2) :
    g'.IsVolume (μ.withDensity fun x ↦ ENNReal.ofReal (J x)) := by
  intro x s hs hsub
  have hc := (chartAt Coord3 x).continuousOn_symm
  have hw : AEMeasurable (fun y ↦ ENNReal.ofReal (Real.sqrt (g.coeff x y).det)) (volume.restrict s) :=
    ((((hg x).mono hsub).aemeasurable hs).sqrt).ennreal_ofReal
  have hae : AEMeasurable (chartAt Coord3 x).symm (volume.restrict s) := (hc.mono hsub).aemeasurable hs
  have him : MeasurableSet ((chartAt Coord3 x).symm '' s) := by
    rw [(chartAt Coord3 x).symm.image_eq_target_inter_inv_preimage hsub]
    exact measurableSet_inter_preimage (chartAt Coord3 x).open_source (chartAt Coord3 x).continuousOn hs
  have hJm : Measurable fun x ↦ ENNReal.ofReal (J x) := hJ.measurable.ennreal_ofReal
  rw [withDensity_apply _ him, restrict_eq_map hμ x hs hsub,
    lintegral_map' hJm.aemeasurable (hae.mono_ac (withDensity_absolutelyContinuous _ _))]
  refine (lintegral_withDensity_eq_lintegral_mul₀ hw (hJm.comp_aemeasurable hae)).trans ?_
  refine setLIntegral_congr_fun hs fun y hy ↦ ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [h x y (hsub hy), Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (hJ0 _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

variable [T2Space X] [SecondCountableTopology X]

theorem isVolume_vol (g : Metric3 X) : g.IsVolume g.vol := by
  have := ChartedSpace.locallyCompactSpace Coord3 X
  exact transfer g fun G hG ↦ by rw [hG.vol]; exact hG.isVolume

theorem isLocallyFinite_vol (g : Metric3 X) : IsLocallyFiniteMeasure g.vol := by
  have := ChartedSpace.locallyCompactSpace Coord3 X
  exact transfer g fun G hG ↦ by
    rw [hG.vol]
    have h1 : G.SmoothMetric 1 := hG.smooth.of_le le_top
    exact h1.isLocallyFiniteMeasure

theorem isOpenPos_vol (g : Metric3 X) : g.vol.IsOpenPosMeasure := by
  have := ChartedSpace.locallyCompactSpace Coord3 X
  exact transfer g fun G hG ↦ by
    rw [hG.vol]
    exact hG.smooth.isOpenPosMeasure

/-- The measure of a set under a density. -/
theorem real_withDensity {μ : Measure X} {J : X → ℝ} (hJ : Continuous J) (hJ0 : ∀ x, 0 ≤ J x) {E : Set X}
    (hE : MeasurableSet E) : (μ.withDensity fun x ↦ ENNReal.ofReal (J x)).real E = ∫ x in E, J x ∂μ := by
  rw [Measure.real, withDensity_apply _ hE,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hJ0) hJ.aestronglyMeasurable]

/-- Derivative of an integral over a set in a compact set. -/
theorem hasDerivAt_setIntegral {μ : Measure X} [IsLocallyFiniteMeasure μ] {E C : Set X} (hE : MeasurableSet E)
    (hC : IsCompact C) (hEC : E ⊆ C) {F F' : ℝ → X → ℝ} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F')) {a b : ℝ}
    (h : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r ↦ F r x) (F' s x) s) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun r ↦ ∫ x in E, F r x ∂μ) (∫ x in E, F' s x ∂μ) s := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hC : IsCompact (Icc a b ×ˢ C)).exists_bound_of_continuousOn hF'.continuousOn
  have h1 (r : ℝ) : Continuous (F r) := hF.comp (by fun_prop : Continuous fun x : X ↦ (r, x))
  have h2 (r : ℝ) : Continuous (F' r) := hF'.comp (by fun_prop : Continuous fun x : X ↦ (r, x))
  have hfin : IsFiniteMeasure (μ.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hEC).trans_lt hC.measure_lt_top⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ M) (Ioo_mem_nhds hs.1 hs.2)
    (.of_forall fun r ↦ (h1 r).aestronglyMeasurable) (((h1 s).continuousOn.integrableOn_compact hC).mono_set hEC)
    (h2 s).aestronglyMeasurable ?_ (integrable_const _) (.of_forall fun x r hr ↦ h r hr x)).2
  refine (ae_restrict_iff' hE).mpr (.of_forall fun x hx r hr ↦ ?_)
  exact hM (r, x) ⟨Ioo_subset_Icc_self hr, hEC hx⟩

end Volume

/-! ### The scale factor -/

theorem scale_derivatives {V V₁ : ℝ → ℝ} {V₂ a b t : ℝ} (ht : t ∈ Ioo a b)
    (hV : ∀ s ∈ Ioo a b, HasDerivAt V (V₁ s) s) (hV₁ : HasDerivAt V₁ V₂ t) (hpos : 0 < V t) :
    deriv (fun s ↦ V s ^ (1 / 3 : ℝ)) t / V t ^ (1 / 3 : ℝ) = V₁ t / V t / 3 ∧
      3 * (deriv (deriv fun s ↦ V s ^ (1 / 3 : ℝ)) t / V t ^ (1 / 3 : ℝ)) =
        V₂ / V t - 2 / 3 * (V₁ t / V t) ^ 2 := by
  have h1 : ∀ s ∈ Ioo a b, 0 < V s →
      HasDerivAt (fun s ↦ V s ^ (1 / 3 : ℝ)) (V₁ s * (1 / 3) * V s ^ (1 / 3 - 1 : ℝ)) s :=
    fun s hs hp ↦ (hV s hs).rpow_const (.inl hp.ne')
  have h2 : deriv (fun s ↦ V s ^ (1 / 3 : ℝ)) =ᶠ[𝓝 t] fun s ↦ V₁ s * (1 / 3) * V s ^ (1 / 3 - 1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, (hV t ht).continuousAt.eventually (lt_mem_nhds hpos)] with s hs hp
    exact (h1 s hs hp).deriv
  have h3 : HasDerivAt (fun s ↦ V₁ s * (1 / 3) * V s ^ (1 / 3 - 1 : ℝ))
      (V₂ * (1 / 3) * V t ^ (1 / 3 - 1 : ℝ) +
        V₁ t * (1 / 3) * (V₁ t * (1 / 3 - 1) * V t ^ (1 / 3 - 1 - 1 : ℝ))) t :=
    (hV₁.mul_const _).mul ((hV t ht).rpow_const (.inl hpos.ne'))
  have hw : 0 < V t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hpos _
  rw [h2.deriv_eq, h3.deriv, (h1 t ht hpos).deriv]
  simp only [Real.rpow_sub_one hpos.ne']
  generalize V t ^ (1 / 3 : ℝ) = w at hw ⊢
  constructor
  · field_simp
  · field_simp
    ring

/-! ### Buchert's equations on a set with compact closure -/

section Main

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]

/-- The first two derivatives of the volume `V s` of a set `E` at the time `t`. -/
theorem volume_derivatives (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I) {E C : Set X} (hE : MeasurableSet E)
    (hC : IsCompact C) (hEC : E ⊆ C) :
    ∃ (a b : ℝ) (V₁ : ℝ → ℝ), t ∈ Ioo a b ∧ (∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ (D.γ s).vol.real E) (V₁ s) s) ∧
      V₁ t = ∫ x in E, D.θ t x ∂(D.γ t).vol ∧
      HasDerivAt V₁ (∫ x in E, (deriv (fun s ↦ D.θ s x) t + D.θ t x ^ 2) ∂(D.γ t).vol) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp D.isOpen t ht
  set a := t - ε / 2 with ha
  set b := t + ε / 2 with hb
  have hab : a ≤ b := by linarith
  have htab : t ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hI : Icc a b ⊆ D.I := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  -- the expansion and its derivative, extended to all times by constants
  let P : ℝ → ℝ := fun s ↦ projIcc a b hab s
  have hP : ∀ s ∈ Ioo a b, P s = s := fun s hs ↦
    congrArg Subtype.val (projIcc_of_mem hab (Ioo_subset_Icc_self hs))
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPm : ∀ s, P s ∈ D.I := fun s ↦ hI (projIcc a b hab s).2
  let u : ℝ → X → ℝ := fun s x ↦ D.θ (P s) x
  let u' : ℝ → X → ℝ := fun s x ↦ deriv (fun r ↦ D.θ r x) (P s)
  have hu : Continuous (Function.uncurry u) :=
    D.smooth_expansion.continuousOn.comp_continuous (f := fun p : ℝ × X ↦ (P p.1, p.2)) (by fun_prop)
      fun p ↦ ⟨hPm p.1, mem_univ _⟩
  have hu' : Continuous (Function.uncurry u') :=
    (continuousOn_deriv_expansion D).comp_continuous (f := fun p : ℝ × X ↦ (P p.1, p.2)) (by fun_prop)
      fun p ↦ ⟨hPm p.1, mem_univ _⟩
  have hderiv : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r ↦ u r x) (u' s x) s := fun s hs x ↦ by
    have h1 : HasDerivAt (fun r ↦ D.θ r x) (u' s x) s := by
      have h2 := D.raychaudhuri s (hI (Ioo_subset_Icc_self hs)) x
      change HasDerivAt _ (deriv (fun r ↦ D.θ r x) (P s)) s
      rw [hP s hs, h2.deriv]
      exact h2
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    change D.θ (P r) x = _
    rw [hP r hr]
  -- the density
  let L : ℝ → X → ℝ := fun s x ↦ ∫ r in t..s, u r x
  let J : ℝ → X → ℝ := fun s x ↦ Real.exp (L s x)
  have hux (x : X) : Continuous fun r ↦ u r x := hu.comp (by fun_prop : Continuous fun r : ℝ ↦ (r, x))
  have hLd (s : ℝ) (x : X) : HasDerivAt (fun r ↦ L r x) (u s x) s :=
    (hux x).integral_hasStrictDerivAt t s |>.hasDerivAt
  have hL : Continuous (Function.uncurry L) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := t)
      (f := fun (p : ℝ × X) (r : ℝ) ↦ u r p.2) (s := Prod.fst)
      (hu.comp (by fun_prop : Continuous fun q : (ℝ × X) × ℝ ↦ (q.2, q.1.2))) continuous_fst
  have hJ : Continuous (Function.uncurry J) := Real.continuous_exp.comp hL
  have hJs (s : ℝ) : Continuous (J s) := hJ.comp (by fun_prop : Continuous fun x : X ↦ (s, x))
  have hJd (s : ℝ) (x : X) : HasDerivAt (fun r ↦ J r x) (u s x * J s x) s :=
    ((hLd s x).exp).congr_deriv (mul_comm _ _)
  have hJt (x : X) : J t x = 1 := by
    change Real.exp (∫ r in t..t, u r x) = 1
    rw [intervalIntegral.integral_same, Real.exp_zero]
  have hut (x : X) : u t x = D.θ t x := by change D.θ (P t) x = _; rw [hP t htab]
  -- the volume at the time `s`
  have hvol : ∀ s ∈ Ioo a b, (D.γ s).vol = (D.γ t).vol.withDensity fun x ↦ ENNReal.ofReal (J s x) := fun s hs ↦ by
    refine Metric3.IsVolume.unique (isVolume_vol _) (isVolume_withDensity (isVolume_vol _) (hJs s)
      (fun x ↦ (Real.exp_pos _).le) (continuousOn_det_coeff D ht) fun x y hy ↦ ?_)
    refine eq_mul_exp_sq (d := fun r ↦ ((D.γ r).coeff x y).det) (L := fun r ↦ L r ((chartAt Coord3 x).symm y))
      (θ := fun r ↦ u r ((chartAt Coord3 x).symm y)) (fun r hr ↦ ?_) (fun r _ ↦ hLd r _) htab
      intervalIntegral.integral_same hs
    refine (hasDerivAt_det_coeff D (hI (Ioo_subset_Icc_self hr)) hy).congr_deriv ?_
    change _ = 2 * D.θ (P r) _ * _
    rw [hP r hr]
  have := isLocallyFinite_vol (D.γ t)
  have hV : ∀ s ∈ Ioo a b, (D.γ s).vol.real E = ∫ x in E, J s x ∂(D.γ t).vol := fun s hs ↦ by
    rw [hvol s hs, real_withDensity (hJs s) (fun x ↦ (Real.exp_pos _).le) hE]
  refine ⟨a, b, fun s ↦ ∫ x in E, u s x * J s x ∂(D.γ t).vol, htab, fun s hs ↦ ?_, ?_, ?_⟩
  · refine (hasDerivAt_setIntegral hE hC hEC hJ (F' := fun s x ↦ u s x * J s x) (hu.mul hJ)
      (fun r _ x ↦ hJd r x) hs).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hV r hr
  · simp only [hJt, hut, mul_one]
  · have h1 := hasDerivAt_setIntegral (μ := (D.γ t).vol) hE hC hEC (F := fun s x ↦ u s x * J s x)
      (F' := fun s x ↦ u' s x * J s x + u s x * (u s x * J s x)) (hu.mul hJ)
      ((hu'.mul hJ).add (hu.mul (hu.mul hJ))) (fun r hr x ↦ (hderiv r hr x).mul (hJd r x)) htab
    refine h1.congr_deriv (integral_congr_ae (.of_forall fun x ↦ ?_))
    change deriv (fun r ↦ D.θ r x) (P t) * J t x + u t x * (u t x * J t x) = _
    rw [hJt, hut, hP t htab]
    ring

/-- Buchert's equations for a measurable set `E` in a compact set. -/
theorem buchert_set (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I) {E C : Set X} (hE : MeasurableSet E)
    (hC : IsCompact C) (hEC : E ⊆ C) (hpos : 0 < (D.γ t).vol.real E) :
    deriv (fun s ↦ (D.γ s).vol.real E ^ (1 / 3 : ℝ)) t / (D.γ t).vol.real E ^ (1 / 3 : ℝ) =
        (⨍ x in E, D.θ t x ∂(D.γ t).vol) / 3 ∧
      3 * (deriv (deriv fun s ↦ (D.γ s).vol.real E ^ (1 / 3 : ℝ)) t / (D.γ t).vol.real E ^ (1 / 3 : ℝ)) =
        -(4 * Real.pi * D.G * ⨍ x in E, D.ρ t x ∂(D.γ t).vol) +
          (2 / 3 * (⨍ x in E, (D.θ t x - ⨍ y in E, D.θ t y ∂(D.γ t).vol) ^ 2 ∂(D.γ t).vol) -
            ⨍ x in E, (D.γ t).normSq (D.σ t).comp x ∂(D.γ t).vol) := by
  obtain ⟨a, b, V₁, htab, hV, hV₁, hV₂⟩ := volume_derivatives D ht hE hC hEC
  obtain ⟨h1, h2⟩ := scale_derivatives htab hV hV₂ hpos
  rw [h1, h2, hV₁]
  have := isLocallyFinite_vol (D.γ t)
  set μ := (D.γ t).vol
  have hc : Continuous fun x : X ↦ (t, x) := by fun_prop
  have hθ : Continuous (D.θ t) := D.smooth_expansion.continuousOn.comp_continuous hc fun x ↦ ⟨ht, mem_univ _⟩
  have hρ : Continuous (D.ρ t) := D.smooth_density.continuousOn.comp_continuous hc fun x ↦ ⟨ht, mem_univ _⟩
  have hθ' : Continuous fun x ↦ deriv (fun s ↦ D.θ s x) t :=
    (continuousOn_deriv_expansion D).comp_continuous hc fun x ↦ ⟨ht, mem_univ _⟩
  have hR (x : X) := (D.raychaudhuri t ht x).deriv
  have hN : Continuous ((D.γ t).normSq (D.σ t).comp) := by
    have h3 : (D.γ t).normSq (D.σ t).comp = fun x ↦
        -(D.θ t x ^ 2) / 3 - 4 * Real.pi * D.G * D.ρ t x - deriv (fun s ↦ D.θ s x) t := funext fun x ↦ by
      rw [hR x]; ring
    rw [h3]
    fun_prop
  have hint {f : X → ℝ} (hf : Continuous f) : IntegrableOn f E μ :=
    (hf.continuousOn.integrableOn_compact hC).mono_set hEC
  have hfin : IsFiniteMeasure (μ.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hEC).trans_lt hC.measure_lt_top⟩
  have hv := hpos.ne'
  simp only [setAverage_eq, smul_eq_mul]
  refine ⟨by ring, ?_⟩
  set m := (μ.real E)⁻¹ * ∫ y in E, D.θ t y ∂μ with hm
  have e1 : ∫ x in E, (deriv (fun s ↦ D.θ s x) t + D.θ t x ^ 2) ∂μ =
      2 / 3 * (∫ x in E, D.θ t x ^ 2 ∂μ) - (∫ x in E, (D.γ t).normSq (D.σ t).comp x ∂μ) -
        4 * Real.pi * D.G * ∫ x in E, D.ρ t x ∂μ := by
    have i1 : IntegrableOn (fun x ↦ 2 / 3 * D.θ t x ^ 2) E μ := hint (by fun_prop)
    have i2 : IntegrableOn (fun x ↦ 2 / 3 * D.θ t x ^ 2 - (D.γ t).normSq (D.σ t).comp x) E μ := hint (by fun_prop)
    have i3 : IntegrableOn (fun x ↦ 4 * Real.pi * D.G * D.ρ t x) E μ := hint (by fun_prop)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (hint hN), ← integral_sub i2 i3]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hR x]
    ring
  have e2 : ∫ x in E, (D.θ t x - m) ^ 2 ∂μ =
      (∫ x in E, D.θ t x ^ 2 ∂μ) - 2 * m * (∫ x in E, D.θ t x ∂μ) + μ.real E * m ^ 2 := by
    have e3 : μ.real E * m ^ 2 = ∫ _ in E, m ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    have i1 : IntegrableOn (fun x ↦ D.θ t x ^ 2) E μ := hint (by fun_prop)
    have i2 : IntegrableOn (fun x ↦ 2 * m * D.θ t x) E μ := hint (by fun_prop)
    have i3 : IntegrableOn (fun x ↦ D.θ t x ^ 2 - 2 * m * D.θ t x) E μ := hint (by fun_prop)
    rw [e3, ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i3 (integrable_const _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have e4 : ∫ x in E, D.θ t x ∂μ = μ.real E * m := by rw [hm]; field_simp
  rw [e1, e2, e4]
  field_simp
  ring

end Main

end Buchert

/-- **Buchert's equations on closed slices**, `ȧ/a = ⟨θ⟩/3` and `3 ä/a = -4πG ⟨ρ⟩ + Q`. -/
theorem buchert_slice : Buchert2000 := by
  intro Y _ _ _ _ _ _ _ _ D t ht
  have := secondCountable_of_compact Y
  have := Buchert.isLocallyFinite_vol (D.γ t)
  have := Buchert.isOpenPos_vol (D.γ t)
  have hpos : 0 < (D.γ t).vol.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' isCompact_univ.measure_lt_top.ne
  have h := Buchert.buchert_set D ht MeasurableSet.univ isCompact_univ subset_rfl hpos
  simp only [Measure.restrict_univ] at h
  exact h

/-- **Buchert's equation for a comoving domain**, `3 ä_𝒟/a_𝒟 = -4πG ⟨ρ⟩_𝒟 + Q_𝒟`. -/
theorem buchert_domain : Buchert2000Domain := by
  intro Y _ _ _ _ _ _ _ D U t ht
  have := Buchert.isLocallyFinite_vol (D.γ t)
  have := Buchert.isOpenPos_vol (D.γ t)
  have hop : IsOpen U.interior := isOpen_lt U.smooth.continuous continuous_const
  have hsub : U.interior ⊆ {x | U.f x ≤ 0} := fun x (hx : U.f x < 0) ↦ hx.le
  have hpos : 0 < (D.γ t).vol.real U.interior :=
    ENNReal.toReal_pos (hop.measure_pos _ U.nonempty).ne'
      ((measure_mono hsub).trans_lt U.compact.measure_lt_top).ne
  exact (Buchert.buchert_set D ht hop.measurableSet U.compact hsub hpos).2

end CosmicBackreaction

end
