-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Objects
public import CosmicBackreaction.Geometry.Poisson

@[expose] public section

/-!
# The integral identities behind Theorem 1

On a closed Riemannian 3-manifold: the square of `S`, integration by parts for symmetric trace-free tensors
against the conformal Killing operator, and Green's identity.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

section Pointwise

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  {G : Riemannian X} {φ : X → ℝ}

/-- `S` is the conformal Killing operator applied to the gradient. -/
theorem killingField_gradient (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) :
    killingField G (gradient G φ) = shearField G φ := by
  funext x
  have hs : (G x ∘L gradD G φ x).flip = G x ∘L gradD G φ x := by
    ext u v
    change G x (gradD G φ x v) u = G x (gradD G φ x u) v
    exact gradD_symm hG hφ x v u
  change G x ∘L gradD G φ x + (G x ∘L gradD G φ x).flip -
      (2 / 3 * LinearMap.trace ℝ Coord3 (gradD G φ x).toLinearMap) • G x =
    shearField G φ x
  rw [hs, trace_gradD hG hφ x, shearField, hessian_eq hG hφ x]
  ext u v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem smooth_killingField_core (hG : G.SmoothMetric ⊤) {w : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) :
    (tangentBundle X).gram.SmoothSection ⊤ (killingField G w) := by
  intro x
  have hD :
      ((tangentBundle X).hom (tangentBundle X)).SmoothSectionWithin ⊤
        (covField G w) univ x :=
    ((hG x).smoothConnectionWithin_leviCivitaWithin ⊤ (mem_univ x)
      uniqueDiffOnLeaves_univ).covariantDerivativeWithin
        (mem_univ x) uniqueDiffOnLeaves_univ
        (regular_tangentBundle X x).regularWithin (hw x)
  have hM :
      (tangentBundle X).gram.SmoothSectionWithin ⊤
        (fun y => G y ∘L covField G w y) univ x :=
    (hG x).smoothSectionWithin.clm_comp hD
  have ht :
      SmoothWithin ⊤
        (fun y => LinearMap.trace ℝ Coord3 (covField G w y).toLinearMap) univ x :=
    Bundle.SmoothSectionWithin.divergence (n := ⊤)
      uniqueDiffOnLeaves_univ (mem_univ x) (hG x) (hw x)
  have ht' :
      SmoothWithin ⊤
        (fun y => (2 / 3 : ℝ) *
          LinearMap.trace ℝ Coord3 (covField G w y).toLinearMap) univ x :=
    smoothWithin_const.mul ht
  have hscale :
      (tangentBundle X).gram.SmoothSectionWithin ⊤
        (fun y => (2 / 3 *
          LinearMap.trace ℝ Coord3 (covField G w y).toLinearMap) • G y) univ x := by
    first
    | exact Bundle.SmoothSectionWithin.smul ht' (hG x).smoothSectionWithin
    | exact Bundle.SmoothSectionWithin.smul (hG x).smoothSectionWithin ht'
    | exact ht'.smul (hG x).smoothSectionWithin
    | exact (hG x).smoothSectionWithin.smul ht'
  exact (hM.add hM.clm_flip).sub hscale

theorem smoothSym_killing (hG : G.SmoothMetric ⊤) {w : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) : SmoothSym (killingField G w) := by
  refine ⟨smooth_killingField_core hG hw, ?_⟩
  intro x u v
  change
    G x (covField G w x u) v + G x (covField G w x v) u -
        (2 / 3 * LinearMap.trace ℝ Coord3 (covField G w x).toLinearMap) * G x u v =
      G x (covField G w x v) u + G x (covField G w x u) v -
        (2 / 3 * LinearMap.trace ℝ Coord3 (covField G w x).toLinearMap) * G x v u
  rw [(hG.isGram x).symm u v]
  ring

theorem smoothSym_shear (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) : SmoothSym (shearField G φ) := by
  rw [← killingField_gradient hG hφ]
  exact smoothSym_killing hG (smooth_gradient hG hφ)

theorem traceZero_killing (hG : G.SmoothMetric ⊤) (w : X → Coord3) : TraceZero G (killingField G w) := by
  intro x
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  have ha := (hG.isGram x).trace_comp (covField G w x)
  rw [hb.trace] at ha
  change
    (∑ i, G x (covField G w x (b i)) (b i)) =
      LinearMap.trace ℝ Coord3 (covField G w x).toLinearMap at ha
  have hmetric : (∑ i, G x (b i) (b i)) = (3 : ℝ) := by
    have hid := (hG.isGram x).trace_comp (ContinuousLinearMap.id ℝ Coord3)
    rw [hb.trace] at hid
    change
      (∑ i, G x (b i) (b i)) =
        LinearMap.trace ℝ Coord3 (LinearMap.id : Coord3 →ₗ[ℝ] Coord3) at hid
    simpa using hid
  change (G x).trace (killingField G w x) = 0
  rw [hb.trace]
  change
    (∑ i, (G x (covField G w x (b i)) (b i) +
        G x (covField G w x (b i)) (b i) -
        (2 / 3 * LinearMap.trace ℝ Coord3 (covField G w x).toLinearMap) *
          G x (b i) (b i))) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [ha, hmetric]
  ring

theorem formInner_nonneg (hG : G.SmoothMetric ⊤) (τ : X → Gram Coord3) (x : X) : 0 ≤ formInner G τ τ x := by
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  change 0 ≤ (G x).hom (G x).dual (τ x) (τ x)
  rw [hb.hom]
  exact Finset.sum_nonneg fun i _ =>
    (hG.isGram x).dual.nonneg (τ x (b i))

theorem formInner_self_eq_zero (hG : G.SmoothMetric ⊤) (τ : X → Gram Coord3) (x : X) :
    formInner G τ τ x = 0 ↔ τ x = 0 := by
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  constructor
  · intro hz
    change (G x).hom (G x).dual (τ x) (τ x) = 0 at hz
    rw [hb.hom] at hz
    have hi :
        ∀ i ∈ Finset.univ, (G x).dual (τ x (b i)) (τ x (b i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => (hG.isGram x).dual.nonneg (τ x (b i)))).mp hz
    apply hb.ext
    intro i
    simpa only [ContinuousLinearMap.zero_apply] using
      (hG.isGram x).dual.self_eq_zero.mp (hi i (Finset.mem_univ i))
  · intro hz
    change (G x).hom (G x).dual (τ x) (τ x) = 0
    rw [hz]
    simp

theorem formInner_comm (hG : G.SmoothMetric ⊤) (τ τ' : X → Gram Coord3) (x : X) :
    formInner G τ τ' x = formInner G τ' τ x := by
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  change (G x).hom (G x).dual (τ x) (τ' x) =
    (G x).hom (G x).dual (τ' x) (τ x)
  simp only [hb.hom]
  exact Finset.sum_congr rfl fun i _ => (hG.isGram x).dual.symm _ _

theorem smooth_formInner (hG : G.SmoothMetric ⊤) {τ τ' : X → Gram Coord3} (hτ : SmoothSym τ)
    (hτ' : SmoothSym τ') : Smooth ⊤ (formInner G τ τ') := by
  intro x
  have hm := Bundle.SmoothFiberMetricWithin.hom (hG x)
    (Bundle.SmoothFiberMetricWithin.dual (hG x))
  exact Bundle.smoothSectionWithin_one.mp
    ((hm.1.clm_apply (hτ.smooth x)).clm_apply (hτ'.smooth x))

/-- The dual metric is the sum of products of frame components. -/
private theorem dual_frame_core {g : Gram Coord3} (hg : IsGram g)
    {ι : Type*} [Fintype ι] {b : ι → Coord3} (hb : IsGramFrame g b)
    (α β : Coord3 →L[ℝ] ℝ) :
    g.dual α β = ∑ i, α (b i) * β (b i) := by
  rw [hg.dual_apply, hb.sharp]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Transposition in the second tensor does not change pairing with a symmetric tensor. -/
private theorem hom_flip_eq_core (hG : G.SmoothMetric ⊤) {τ : X → Gram Coord3}
    (hτ : SmoothSym τ) (x : X) (M : Gram Coord3) :
    (G x).hom (G x).dual (τ x) M.flip =
      (G x).hom (G x).dual (τ x) M := by
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  simp only [hb.hom]
  simp_rw [dual_frame_core (hG.isGram x) hb]
  change
    (∑ i, ∑ j, τ x (b i) (b j) * M (b j) (b i)) =
      ∑ i, ∑ j, τ x (b i) (b j) * M (b i) (b j)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hτ.symm x (b j) (b i)]

/-- The trace term vanishes and the two symmetric terms have equal contractions. -/
theorem formInner_killing (hG : G.SmoothMetric ⊤) {τ : X → Gram Coord3}
    (hτ : SmoothSym τ) (w : X → Coord3) (x : X) (h0 : Gram.trace (G x) (τ x) = 0) :
    formInner G τ (killingField G w) x =
      2 * (G x).hom (G x).dual (τ x) (G x ∘L covField G w x) := by
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  have hmetric : (G x).hom (G x).dual (τ x) (G x) = 0 := by
    calc
      (G x).hom (G x).dual (τ x) (G x) = (G x).trace (τ x) := by
        rw [hb.hom, hb.trace]
        apply Finset.sum_congr rfl
        intro i _
        rw [(hG.isGram x).dual.symm, (hG.isGram x).dual_apply_flat]
      _ = 0 := h0
  change
    (G x).hom (G x).dual (τ x)
      (G x ∘L covField G w x + (G x ∘L covField G w x).flip -
        (2 / 3 * LinearMap.trace ℝ Coord3 (covField G w x).toLinearMap) • G x) =
      2 * (G x).hom (G x).dual (τ x) (G x ∘L covField G w x)
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  rw [hom_flip_eq_core hG hτ x (G x ∘L covField G w x), hmetric]
  ring

/-- The product rule for contraction of a covariant tensor with a vector field. -/
theorem divergence_contraction (hG : G.SmoothMetric ⊤)
    {τ : X → Gram Coord3} (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ)
    {w : X → Coord3} (hw : (tangentBundle X).SmoothSection ⊤ w) (x : X) :
    covariantDivergence G (fun y => (τ y).flip (w y)) x =
      divTensor G τ x (w x) +
        (G x).hom (G x).dual (τ x) (G x ∘L covField G w x) := by
  have hP := (regular_tangentBundle X x).regularWithin (s := univ) |>.of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have hM := ((hG x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)).smoothSectionWithin
  let β : X → Coord3 →L[ℝ] Coord3 := fun y => (G y).inverse ∘L τ y
  have hβ : ((tangentBundle X).hom (tangentBundle X)).SmoothSectionWithin 1 β univ x :=
    (((hG x).sharp).clm_comp (hτ x)).of_le le_top
  have hflat (y : X) (u : Coord3) : G y (β y u) = τ y u := (hG.isGram y).apply_inverse (τ y u)
  have h1 := Bundle.covariantDivergenceWithin_pair (g := G) (h := G) (A := G.leviCivita)
    (P := tangentBundle X) (α := β) (v := w) uniqueDiffOnLeaves_univ (mem_univ x) hP hM
    (metric_parallel hG x) ((hw x).of_le le_top) hβ
  have hω : (fun y => (τ y).flip (w y)) = fun y => G y (w y) ∘L β y := by
    funext y; ext u
    change τ y u (w y) = G y (w y) (β y u)
    rw [(hG.isGram y).symm, hflat]
  have h2 := Bundle.covariantDivergenceWithin_comp (g := G) (Q := (tangentBundle X).dual)
    (B := G.leviCivita.hom 0) (L := G) (α := β) G.leviCivita uniqueDiffOnLeaves_univ (mem_univ x)
    hP hP.dual hM hβ
  rw [show ((tangentBundle X).hom (tangentBundle X).dual).covariantDerivativeWithin
    (G.leviCivita.hom (G.leviCivita.hom 0)) G univ x = 0 from metric_parallel hG x,
    ContinuousLinearMap.comp_zero, map_zero, add_zero] at h2
  have hτβ : τ = fun y => G y ∘L β y := by
    funext y; ext u v
    exact (DFunLike.congr_fun (hflat y u) v).symm
  have h3 : divTensor G τ x = G x ((tangentBundle X).covariantDivergenceWithin G G.leviCivita β univ x) := by
    conv_lhs => rw [hτβ]
    exact h2
  rw [hω]
  refine h1.trans ?_
  rw [h3, (hG.isGram x).symm]
  congr 1
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  rw [hb.hom, hb.hom]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : (G x).dual (τ x (b i)) ((G x ∘L covField G w x) (b i)) = τ x (b i) (covField G w x (b i)) := by
    rw [(hG.isGram x).dual.symm]
    exact (hG.isGram x).dual_apply_flat _ _
  rw [h4, ← hflat x (b i), (hG.isGram x).symm]

/-- Expanding the trace-free Hessian square in an orthonormal frame. -/
theorem formInner_shear_self (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) :
    formInner G (shearField G φ) (shearField G φ) x =
      4 * (G x).hom (G x).dual (hessian G φ x) (hessian G φ x) -
        (4 / 3) * laplacian G φ x ^ 2 := by
  obtain ⟨b, hb⟩ := (hG.isGram x).exists_frame
  have hmetric : (∑ i, G x (b i) (b i)) = (3 : ℝ) := by
    have hid := (hG.isGram x).trace_comp (ContinuousLinearMap.id ℝ Coord3)
    rw [hb.trace] at hid
    change
      (∑ i, G x (b i) (b i)) =
        LinearMap.trace ℝ Coord3 (LinearMap.id : Coord3 →ₗ[ℝ] Coord3) at hid
    simpa using hid
  have hHG :
      (G x).hom (G x).dual (hessian G φ x) (G x) = laplacian G φ x := by
    calc
      (G x).hom (G x).dual (hessian G φ x) (G x) =
          (G x).trace (hessian G φ x) := by
        rw [hb.hom, hb.trace]
        apply Finset.sum_congr rfl
        intro i _
        rw [(hG.isGram x).dual.symm, (hG.isGram x).dual_apply_flat]
      _ = laplacian G φ x := by
        rw [hessian_eq hG hφ x, (hG.isGram x).trace_comp, trace_gradD hG hφ x]
  have hGH :
      (G x).hom (G x).dual (G x) (hessian G φ x) = laplacian G φ x :=
    (((hG.isGram x).hom (hG.isGram x).dual).symm _ _).trans hHG
  have hGG : (G x).hom (G x).dual (G x) (G x) = (3 : ℝ) := by
    rw [hb.hom]
    simp_rw [(hG.isGram x).dual_apply_flat]
    exact hmetric
  unfold formInner shearField
  simp only [map_smul, map_sub, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul]
  rw [hHG, hGH, hGG]
  ring

end Pointwise

section Integral

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] {G : Riemannian X} {φ : X → ℝ}

/-- The volume of a closed manifold is finite. -/
theorem finite_volume (hG : G.SmoothMetric ⊤) : IsFiniteMeasure G.volumeMeasure := by
  have hG1 : G.SmoothMetric 1 := hG.of_le le_top
  letI : IsLocallyFiniteMeasure G.volumeMeasure := hG1.isLocallyFiniteMeasure
  infer_instance

/-- A continuous nonnegative function with integral zero vanishes. -/
theorem eq_zero_of_integral_eq_zero (hG : G.SmoothMetric ⊤) {f : X → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (hint : ∫ x, f x ∂G.volumeMeasure = 0) : ∀ x, f x = 0 := by
  have hG1 : G.SmoothMetric 1 := hG.of_le le_top
  letI : IsFiniteMeasure G.volumeMeasure := finite_volume hG
  letI : G.volumeMeasure.IsOpenPosMeasure := hG1.isOpenPosMeasure
  have hfi : Integrable f G.volumeMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hae : f =ᵐ[G.volumeMeasure] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg h0 hfi).mp hint
  have heq : f = (fun _ => (0 : ℝ)) := by
    first
    | exact (hf.ae_eq_iff_eq G.volumeMeasure continuous_const).mp hae
    | exact (hf.ae_eq_iff_eq G.volumeMeasure).mp hae
  intro x
  exact congrFun heq x

/-- `∫ |S|² = (8/3) ∫ (Δφ)² - 4 ∫ Ric(∇φ, ∇φ)`. -/
theorem integral_shear_sq (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) :
    ∫ x, formInner G (shearField G φ) (shearField G φ) x ∂G.volumeMeasure =
      8 / 3 * ∫ x, laplacian G φ x ^ 2 ∂G.volumeMeasure -
        4 * ∫ x, G.ricci x (gradient G φ x) (gradient G φ x) ∂G.volumeMeasure := by
  letI : IsFiniteMeasure G.volumeMeasure := finite_volume hG
  have hl : Smooth ⊤ (laplacian G φ) := fun x =>
    SmoothWithin.laplacian (n := ⊤) uniqueDiffOnLeaves_univ
      (mem_univ x) (hG x) (hφ x)
  have hL : Integrable (fun x => laplacian G φ x ^ 2) G.volumeMeasure :=
    (hl.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS :
      Integrable (formInner G (shearField G φ) (shearField G φ)) G.volumeMeasure :=
    (smooth_formInner hG (smoothSym_shear hG hφ)
      (smoothSym_shear hG hφ)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hH :
      Integrable
        (fun x => (G x).hom (G x).dual (hessian G φ x) (hessian G φ x))
        G.volumeMeasure := by
    apply ((hS.add (hL.const_mul (4 / 3))).const_mul (1 / 4)).congr
    filter_upwards [] with x
    change
      (1 / 4 : ℝ) *
          (formInner G (shearField G φ) (shearField G φ) x +
            (4 / 3) * laplacian G φ x ^ 2) =
        (G x).hom (G x).dual (hessian G φ x) (hessian G φ x)
    have hp := formInner_shear_self hG hφ x
    linarith
  calc
    (∫ x, formInner G (shearField G φ) (shearField G φ) x ∂G.volumeMeasure) =
        ∫ x, 4 * (G x).hom (G x).dual (hessian G φ x) (hessian G φ x) -
          (4 / 3) * laplacian G φ x ^ 2 ∂G.volumeMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall (formInner_shear_self hG hφ))
    _ = 4 * (∫ x, (G x).hom (G x).dual (hessian G φ x)
          (hessian G φ x) ∂G.volumeMeasure) -
        (4 / 3) * (∫ x, laplacian G φ x ^ 2 ∂G.volumeMeasure) := by
      rw [integral_sub (hH.const_mul 4) (hL.const_mul (4 / 3)),
        integral_const_mul, integral_const_mul]
    _ = 8 / 3 * ∫ x, laplacian G φ x ^ 2 ∂G.volumeMeasure -
        4 * ∫ x, G.ricci x (gradient G φ x) (gradient G φ x) ∂G.volumeMeasure := by
      rw [integral_bochner hG hφ]
      ring

/-- Integration by parts: `∫ ⟨τ, Lw⟩ = -2 ∫ (div τ)(w)` for a symmetric trace-free `τ`. -/
theorem integral_formInner_killing (hG : G.SmoothMetric ⊤) {τ : X → Gram Coord3} (hτ : SmoothSym τ)
    (h0 : TraceZero G τ) {w : X → Coord3} (hw : (tangentBundle X).SmoothSection ⊤ w) :
    ∫ x, formInner G τ (killingField G w) x ∂G.volumeMeasure =
      -2 * ∫ x, divTensor G τ x (w x) ∂G.volumeMeasure := by
  letI : IsFiniteMeasure G.volumeMeasure := finite_volume hG
  let C : X → ℝ := fun x =>
    (G x).hom (G x).dual (τ x) (G x ∘L covField G w x)
  let η : X → Coord3 →L[ℝ] ℝ := fun x => (τ x).flip (w x)
  have hpoint (x : X) :
      formInner G τ (killingField G w) x = 2 * C x :=
    formInner_killing hG hτ w x (h0 x)
  have hfi : Integrable (formInner G τ (killingField G w)) G.volumeMeasure :=
    (smooth_formInner hG hτ (smoothSym_killing hG hw)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hCi : Integrable C G.volumeMeasure := by
    apply (hfi.const_mul (1 / 2)).congr
    filter_upwards [] with x
    change (1 / 2 : ℝ) * formInner G τ (killingField G w) x = C x
    have hp := hpoint x
    linarith
  have hη : (tangentBundle X).dual.SmoothSection ⊤ η := by
    intro x
    exact ((hτ.smooth x).clm_flip).clm_apply (hw x)
  have hηint : Integrable (covariantDivergence G η) G.volumeMeasure := by
    have hs : Smooth 0 (covariantDivergence G η) := fun x =>
      Bundle.SmoothSectionWithin.covariantDivergence_scalar (n := 0)
        uniqueDiffOnLeaves_univ (mem_univ x)
        ((hG x).of_le le_top) ((hη x).of_le le_top)
    exact hs.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod (x : X) :
      covariantDivergence G η x = divTensor G τ x (w x) + C x :=
    divergence_contraction hG hτ.smooth hw x
  have hDi : Integrable (fun x => divTensor G τ x (w x)) G.volumeMeasure := by
    apply (hηint.sub hCi).congr
    filter_upwards [] with x
    change covariantDivergence G η x - C x = divTensor G τ x (w x)
    rw [hprod x]
    ring
  have hdivzero : ∫ x, covariantDivergence G η x ∂G.volumeMeasure = 0 :=
    integral_covariantDivergence_eq_zero (hG.of_le le_top)
      (fun x => (hη x).of_le le_top) (.of_compactSpace _)
      (fun x hx => (hx (Boundaryless.inside x)).elim)
  have hsum :
      (∫ x, divTensor G τ x (w x) ∂G.volumeMeasure) +
        (∫ x, C x ∂G.volumeMeasure) = 0 := by
    calc
      (∫ x, divTensor G τ x (w x) ∂G.volumeMeasure) +
          (∫ x, C x ∂G.volumeMeasure) =
          ∫ x, divTensor G τ x (w x) + C x ∂G.volumeMeasure :=
        (integral_add hDi hCi).symm
      _ = ∫ x, covariantDivergence G η x ∂G.volumeMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (hprod x).symm)
      _ = 0 := hdivzero
  calc
    (∫ x, formInner G τ (killingField G w) x ∂G.volumeMeasure) =
        ∫ x, 2 * C x ∂G.volumeMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = 2 * ∫ x, C x ∂G.volumeMeasure := by
      rw [integral_const_mul]
    _ = -2 * ∫ x, divTensor G τ x (w x) ∂G.volumeMeasure := by
      linarith

/-- Green's identity `∫ dθ(∇φ) = -∫ θ Δφ`. -/
theorem integral_diff_gradient (hG : G.SmoothMetric ⊤) {θ : X → ℝ} (hθ : Smooth ⊤ θ) (hφ : Smooth ⊤ φ) :
    ∫ x, diff θ x (gradient G φ x) ∂G.volumeMeasure = -∫ x, θ x * laplacian G φ x ∂G.volumeMeasure := by
  let α : X → Coord3 →L[ℝ] ℝ := fun x => G x (gradient G φ x)
  have hαtop : (tangentBundle X).dual.SmoothSection ⊤ α := by
    intro x
    exact (hG x).smoothSectionWithin.clm_apply (smooth_gradient hG hφ x)
  have hθone : (1 : VectorBundle X ℝ).SmoothSection 1 θ := by
    intro x
    exact Bundle.smoothSectionWithin_one.mpr ((hθ x).of_le le_top)
  have hαone : (tangentBundle X).dual.SmoothSection 1 α :=
    fun x => (hαtop x).of_le le_top
  have hgreen := (adjoint_d hG).l2Pairing_eq hθone hαone
  change
    (∫ x, (G x).dual (dOp X θ x) (α x) ∂G.volumeMeasure) =
      ∫ x, inner ℝ (θ x) (-covariantDivergence G α x) ∂G.volumeMeasure at hgreen
  rw [dOp_eq] at hgreen
  have hdiv (x : X) : covariantDivergence G α x = laplacian G φ x := by
    change
      covariantDivergenceWithin G
        (fun y => G y (gradientWithin G φ univ y)) univ x =
        laplacianWithin G φ univ x
    rw [covariantDivergenceWithin_flat uniqueDiffOnLeaves_univ (mem_univ x)
      ((hG x).of_le le_top) ((smooth_gradient hG hφ x).of_le le_top)]
    exact divergenceWithin_gradient uniqueDiffOnLeaves_univ (mem_univ x)
      ((hG x).of_le le_top) ((hφ x).of_le le_top)
  calc
    (∫ x, diff θ x (gradient G φ x) ∂G.volumeMeasure) =
        ∫ x, (G x).dual (diff θ x) (α x) ∂G.volumeMeasure := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [α]
      rw [(hG.isGram x).dual.symm, (hG.isGram x).dual_apply_flat]
    _ = ∫ x, inner ℝ (θ x) (-covariantDivergence G α x) ∂G.volumeMeasure :=
      hgreen
    _ = ∫ x, -(θ x * laplacian G φ x) ∂G.volumeMeasure := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [inner_mul, hdiv x]
      ring
    _ = -∫ x, θ x * laplacian G φ x ∂G.volumeMeasure :=
      integral_neg _

/-- Two functions with the same Laplacian on a closed connected manifold differ by a constant. -/
theorem eq_add_const_of_laplacian_eq [ConnectedSpace X] (hG : G.SmoothMetric ⊤) {φ' : X → ℝ}
    (hφ : Smooth ⊤ φ) (hφ' : Smooth ⊤ φ') (h : laplacian G φ = laplacian G φ') :
    ∃ c : ℝ, ∀ x, φ' x = φ x + c := by
  classical
  let u : X → ℝ := fun x => φ' x - φ x
  have hu : Smooth ⊤ u := by
    intro x
    exact (hφ' x).sub (hφ x)
  have A := adjoint_d hG
  have hφb : (1 : VectorBundle X ℝ).SmoothSection ⊤ φ :=
    fun x => Bundle.smoothSectionWithin_one.mpr (hφ x)
  have hφ'b : (1 : VectorBundle X ℝ).SmoothSection ⊤ φ' :=
    fun x => Bundle.smoothSectionWithin_one.mpr (hφ' x)
  have hub : (1 : VectorBundle X ℝ).SmoothSection ⊤ u :=
    fun x => Bundle.smoothSectionWithin_one.mpr (hu x)
  have hdsub : dOp X u = dOp X φ' - dOp X φ := by
    funext x
    exact A.op.sub ((hφ'b x).of_le le_top) ((hφb x).of_le le_top)
  have hD (f : X → ℝ) :
      (-(covariantDivergence G)) (dOp X f) = -laplacian G f := by
    rw [dOp_eq, Pi.neg_apply]
    exact congrArg Neg.neg
      (laplacianWithin_eq_covariantDivergenceWithin
        (g := G) (f := f) (s := univ)).symm
  have hminus (x : X) :
      ((-(covariantDivergence G)) (dOp X u)) x =
        ((-(covariantDivergence G)) (dOp X φ')) x -
          ((-(covariantDivergence G)) (dOp X φ)) x := by
    rw [hdsub]
    exact A.op'.sub
      ((A.op.smooth (hφ'b x)).of_le le_top)
      ((A.op.smooth (hφb x)).of_le le_top)
  have hzero (x : X) : laplacian G u x = 0 := by
    have hc := hminus x
    rw [hD u, hD φ', hD φ] at hc
    change -laplacian G u x =
      -laplacian G φ' x - -laplacian G φ x at hc
    have hx := congrFun h x
    linarith
  have hdu : (tangentBundle X).dual.SmoothSection ⊤ (diff u) := by
    rw [← dOp_eq u]
    intro x
    exact A.op.smooth (hub x)
  have hq : Smooth ⊤ (fun x => diff u x (gradient G u x)) := by
    intro x
    exact Bundle.smoothSectionWithin_one.mp
      ((hdu x).clm_apply (smooth_gradient hG hu x))
  have hpair (x : X) :
      diff u x (gradient G u x) =
        (G x).dual (diff u x) (diff u x) := by
    change diff u x ((G x).inverse (diff u x)) =
      (G x).dual (diff u x) (diff u x)
    rw [(hG.isGram x).dual_apply]
  have hnonneg (x : X) : 0 ≤ diff u x (gradient G u x) := by
    rw [hpair x]
    exact (hG.isGram x).dual.nonneg (diff u x)
  have hint : ∫ x, diff u x (gradient G u x) ∂G.volumeMeasure = 0 := by
    rw [integral_diff_gradient hG hu hu]
    simp only [hzero, mul_zero, integral_zero, neg_zero]
  have henergy : ∀ x, diff u x (gradient G u x) = 0 :=
    eq_zero_of_integral_eq_zero hG hq.continuous hnonneg hint
  have hdiff (x : X) : diff u x = 0 := by
    apply (hG.isGram x).dual.self_eq_zero.mp
    rw [← hpair x, henergy x]
  have hlocal : IsLocallyConstant u := isLocallyConstant_of_diff hu hdiff
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  refine ⟨u x₀, ?_⟩
  intro x
  have hc : u x = u x₀ :=
    hlocal.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)
  dsimp [u] at hc ⊢
  linarith

end Integral

end CosmicBackreaction

end
