-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import OAI.Yamabe.Manifolds.LaplacianIntegrals
public import OAI.Yamabe.Manifolds.LaplacianCurvature
public import OAI.Yamabe.Manifolds.LaplacianProduct
public import OAI.Yamabe.Manifolds.LaplacianMusical
public import OAI.Yamabe.Manifolds.LaplacianLinearity
public import OAI.Yamabe.Manifolds.LaplacianLocality
public import OAI.Yamabe.Manifolds.LaplacianRegularity
public import OAI.Yamabe.Manifolds.Bundle.Bundle
public import OAI.Yamabe.Manifolds.Bundle.TensorConnection
public import OAI.Yamabe.Manifolds.BundleTangentRegularity
public import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
public import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
public import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
public import OAI.Yamabe.Manifolds.Density.MetricMeasure
public import OAI.Yamabe.Manifolds.SmoothVariants

@[expose] public section

/-!
# The integrated Bochner identity on a closed Riemannian manifold

For a smooth function `φ`:  `∫ |∇dφ|² = ∫ (Δφ)² - ∫ Ric(∇φ, ∇φ)`, in every finite dimension.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Set Filter MeasureTheory
open scoped OAI.Yamabe.NormedInstances Topology
set_option maxSynthPendingDepth 8

section Pointwise

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {g : Riemannian X} {φ : X → ℝ}

/-- The trace of an endomorphism field commutes with covariant differentiation. -/
theorem diff_trace {L : X → E →L[ℝ] E} {x : X}
    (hL : ((tangentBundle X).hom (tangentBundle X)).SmoothSectionAt 1 L x)
    (A : VectorConnection X E) (z : E) :
    diff (fun y => LinearMap.trace ℝ E (L y).toLinearMap) x z =
      LinearMap.trace ℝ E
        (((tangentBundle X).hom (tangentBundle X)).covariantDerivative (A.hom A) L x z).toLinearMap := by
  let T : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have h := Bundle.covariantDerivativeWithin_intertwiner
    (P := (tangentBundle X).hom (tangentBundle X)) (Q := (1 : VectorBundle X ℝ))
    (A := A.hom A) (B := 0) (mem_univ x) uniqueDiffOnLeaves_univ T hL
    (fun y a => LinearMap.trace_conj' a.toLinearMap ((tangentBundle X).frame x y).toLinearEquiv)
    (fun z a => by
      change LinearMap.trace ℝ E ((A x z).toLinearMap * a.toLinearMap - a.toLinearMap * (A x z).toLinearMap) = 0
      rw [map_sub, LinearMap.trace_mul_comm, sub_self]) z
  rw [Bundle.one_covariantDerivativeWithin_zero_conn] at h
  exact h

/-- The covariant derivative of the gradient field. -/
abbrev gradD (g : Riemannian X) (φ : X → ℝ) : X → E →L[ℝ] E :=
  (tangentBundle X).covariantDerivative g.leviCivita (gradient g φ)

theorem smooth_gradient (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) :
    (tangentBundle X).SmoothSection ⊤ (gradient g φ) := fun x =>
  SmoothWithin.gradient (n := ⊤) uniqueDiffOnLeaves_univ (mem_univ x) (hg x) (hφ x)

theorem smooth_gradD (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) :
    ((tangentBundle X).hom (tangentBundle X)).SmoothSection ⊤ (gradD g φ) := fun x =>
  Bundle.SmoothConnectionWithin.covariantDerivativeWithin (n := ⊤)
    ((hg x).smoothConnectionAt_leviCivita ⊤) (mem_univ x) uniqueDiffOnLeaves_univ
    (regular_tangentBundle X x).regularWithin (smooth_gradient hg hφ x)

/-- The metric is parallel for its Levi-Civita connection. -/
theorem metric_parallel (hg : g.SmoothMetric ⊤) (x : X) :
    (tangentBundle X).gram.covariantDerivativeWithin (VectorConnection.gram (g.leviCivitaWithin univ)) g univ x = 0 :=
  Bundle.SmoothFiberMetricWithin.leviCivitaWithin_metric ((hg x).of_le le_top) (mem_univ x) uniqueDiffOnLeaves_univ

/-- The Hessian is the metric applied to the derivative of the gradient. -/
theorem hessian_eq (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) :
    hessian g φ x = g x ∘L gradD g φ x := by
  ext u : 1
  have h := Bundle.covariantDerivativeWithin_flat (A := g.leviCivita) (P := tangentBundle X) (h := g)
    uniqueDiffOnLeaves_univ (mem_univ x)
    (regular_tangentBundle X x).regularWithin ((hg x).of_le le_top).smoothSectionWithin
    (metric_parallel hg x) ((smooth_gradient hg hφ x).of_le le_top) u
  have he : (fun y => g y (gradient g φ y)) = diff φ :=
    funext fun y => (hg.isGram y).apply_inverse (diff φ y)
  rw [he] at h
  have h1 := congrFun (hessianWithin_eq_derivativeOneFormWithin (g := g) (f := φ) (s := univ)) x
  change hessianWithin g φ univ x u = _
  rw [ContinuousLinearMap.comp_apply, ← h, h1]
  rfl

theorem gradD_symm (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) (u w : E) :
    g x (gradD g φ x u) w = g x (gradD g φ x w) u := by
  have h := hessianWithin_symm (g := g) uniqueDiffOnLeaves_univ (mem_univ x) ((hg x).of_le le_top)
    ((hφ x).of_le le_top) u w
  change hessian g φ x u w = hessian g φ x w u at h
  rw [hessian_eq hg hφ] at h
  exact h

/-- The trace of the derivative of the gradient is the Laplacian. -/
theorem trace_gradD (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) :
    LinearMap.trace ℝ E (gradD g φ x).toLinearMap = laplacian g φ x :=
  divergenceWithin_gradient uniqueDiffOnLeaves_univ (mem_univ x) ((hg x).of_le le_top)
    ((hφ x).of_le le_top)

/-- The second covariant derivative of the gradient field. -/
abbrev gradDD (g : Riemannian X) (φ : X → ℝ) : X → E →L[ℝ] E →L[ℝ] E :=
  (tangentBundle X).hessian g g.leviCivita (gradient g φ)

/-- The second derivative of the gradient is symmetric in its last two slots. -/
theorem gradDD_symm (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) (u w z : E) :
    g x (gradDD g φ x u w) z = g x (gradDD g φ x u z) w := by
  have hB := (smooth_gradD hg hφ x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have hG := ((hg x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)).smoothSectionWithin
  have hf : (tangentBundle X).frame x x = 1 := tangentBundle_frame_self x
  have hd : (tangentBundle X).dual.frame x x = 1 := by
    rw [Bundle.frame_hom, hf]; ext; rfl
  have h := Bundle.covariantDerivativeWithin_comp (R := (tangentBundle X).dual)
    (mem_univ x) uniqueDiffOnLeaves_univ hf hf hd hG hB
    g.leviCivita g.leviCivita (g.leviCivita.hom 0) u
  rw [show ((tangentBundle X).hom (tangentBundle X).dual).covariantDerivativeWithin
    (g.leviCivita.hom (g.leviCivita.hom 0)) g univ x = 0 from metric_parallel hg x] at h
  rw [zero_apply, ContinuousLinearMap.zero_comp, zero_add] at h
  have hs := Bundle.covariantDerivativeWithin_flip (Q := tangentBundle X) (R := (1 : VectorBundle X ℝ))
    (A := g.leviCivita) (B := g.leviCivita) (C := 0)
    (mem_univ x) uniqueDiffOnLeaves_univ (hG.clm_comp hB) u
  have hflip : (fun y => (g y ∘L gradD g φ y).flip) = fun y => g y ∘L gradD g φ y := by
    funext y; ext a b; exact gradD_symm hg hφ y b a
  rw [hflip] at hs
  have h2 := hs.symm.trans rfl
  rw [show ((tangentBundle X).hom ((tangentBundle X).hom 1)).covariantDerivativeWithin
    (g.leviCivita.hom (g.leviCivita.hom 0)) (fun y => g y ∘L gradD g φ y) univ x u = _ from h] at h2
  exact (DFunLike.congr_fun (DFunLike.congr_fun h2 z) w)

/-- Exchange of two derivatives of the gradient gives the curvature. -/
theorem gradDD_skew (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) (u w : E) :
    gradDD g φ x u w = gradDD g φ x w u + g.curvature x u w (gradient g φ x) := by
  have h := Bundle.hessianWithin_skew (P := tangentBundle X) (A := g.leviCivita)
    uniqueDiffOnLeaves_univ (mem_univ x) (regular_tangentBundle X x).regularWithin
    ((hg x).of_le le_top) (((hg x).smoothConnectionAt_leviCivita ⊤).of_le le_top)
    ((smooth_gradient hg hφ x).of_le le_top) u w
  rw [Riemannian.curvature_apply]
  exact (sub_eq_iff_eq_add'.mp h)

/-- `div ∇∇φ = d(Δφ) + Ric(∇φ, ·)`. -/
theorem laplacian_gradient (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) (z : E) :
    g x ((tangentBundle X).laplacian g g.leviCivita (gradient g φ) x) z =
      diff (laplacian g φ) x z + g.ricci x z (gradient g φ x) := by
  obtain ⟨b, hb⟩ := (hg.isGram x).exists_frame
  have htr : diff (laplacian g φ) x z = ∑ i, g x (gradDD g φ x z (b i)) (b i) := by
    have h := diff_trace ((smooth_gradD hg hφ x).of_le le_top) g.leviCivita z
    rw [show (fun y => LinearMap.trace ℝ E (gradD g φ y).toLinearMap) = laplacian g φ from
      funext (trace_gradD hg hφ)] at h
    rw [h, ← (hg.isGram x).trace_comp, hb.trace]
    rfl
  rw [htr, Riemannian.ricciWithin_eq_sum hb, ← Finset.sum_add_distrib]
  change g x (Gram.trace (g x) (gradDD g φ x)) z = _
  rw [hb.trace, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradDD_symm hg hφ, gradDD_skew hg hφ x (b i) z, map_add, add_apply]
  congr 1
  rw [Bundle.SmoothFiberMetricWithin.curvatureWithin_skew ((hg x).of_le le_top) (mem_univ x) uniqueDiffOnLeaves_univ, Riemannian.curvatureWithin_swap, neg_apply, map_neg, neg_neg,
    (hg.isGram x).symm]

/-- The square of the Hessian as a square of the derivative of the gradient. -/
theorem normSq_hessian (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) :
    (g x).hom (g x).dual (hessian g φ x) (hessian g φ x) =
      (g x).hom (g x) (gradD g φ x) (gradD g φ x) := by
  obtain ⟨b, hb⟩ := (hg.isGram x).exists_frame
  rw [hessian_eq hg hφ, hb.hom, hb.hom]
  exact Finset.sum_congr rfl fun i _ => (hg.isGram x).iso_flat.map _ _

/-- The one-form `H(∇φ, ·) - Δφ dφ`, whose divergence is the Bochner integrand. -/
theorem bochner_divergence (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) :
    covariantDivergence g (fun y => g y (gradient g φ y) ∘L gradD g φ y) x -
        covariantDivergence g (laplacian g φ • diff φ) x =
      (g x).hom (g x).dual (hessian g φ x) (hessian g φ x) +
        g.ricci x (gradient g φ x) (gradient g φ x) - laplacian g φ x ^ 2 := by
  have h1 := Bundle.covariantDivergenceWithin_pair (g := g) (h := g) (A := g.leviCivita)
    (P := tangentBundle X) (α := gradD g φ) (v := gradient g φ)
    uniqueDiffOnLeaves_univ (mem_univ x) (regular_tangentBundle X x).regularWithin
    ((hg x).of_le le_top).smoothSectionWithin (metric_parallel hg x)
    ((smooth_gradient hg hφ x).of_le le_top) ((smooth_gradD hg hφ x).of_le le_top)
  have h2 := Bundle.covariantDivergenceWithin_smul (P := (1 : VectorBundle X ℝ)) (g := g) (A := 0)
    (f := laplacian g φ) (α := diff φ)
    uniqueDiffOnLeaves_univ (mem_univ x) Bundle.regularWithin_one (hg.isGram x)
    ((SmoothWithin.laplacian (n := ⊤) uniqueDiffOnLeaves_univ (mem_univ x) (hg x) (hφ x)).of_le le_top)
    ((SmoothWithin.smoothSectionWithin_dual_diffWithin (n := ⊤) (hφ x) uniqueDiffOnLeaves_univ (mem_univ x)).of_le le_top)
  have h3 := laplacian_gradient hg hφ x (gradient g φ x)
  rw [(hg.isGram x).symm] at h3
  have h4 : diff (laplacian g φ) x (gradient g φ x) = diff φ x (gradient g (laplacian g φ) x) := by
    have e1 := (hg.isGram x).apply_inverse (diff (laplacian g φ) x)
    have e2 := (hg.isGram x).apply_inverse (diff φ x)
    rw [← e1, (hg.isGram x).symm]
    change g x (gradient g φ x) (gradient g (laplacian g φ) x) = _
    rw [show g x (gradient g φ x) = diff φ x from e2]
  have h5 : covariantDivergence g (diff φ) x = laplacian g φ x :=
    (congrFun (laplacianWithin_eq_covariantDivergenceWithin (g := g) (f := φ) (s := univ)) x).symm
  rw [show covariantDivergence g (fun y => g y (gradient g φ y) ∘L gradD g φ y) x = _ from h1,
    show covariantDivergence g (laplacian g φ • diff φ) x = _ from h2]
  rw [normSq_hessian hg hφ]
  change g x (gradient g φ x) ((tangentBundle X).laplacian g g.leviCivita (gradient g φ) x) + _
    - (laplacian g φ x • covariantDivergence g (diff φ) x + _) = _
  rw [h3, h4, h5, smul_eq_mul]
  ring

end Pointwise

section Integral

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Boundaryless X]
  {g : Riemannian X} {φ : X → ℝ}

/-- **Integrated Bochner identity** on a closed Riemannian manifold of any dimension:
`∫ |∇dφ|² = ∫ (Δφ)² - ∫ Ric(∇φ, ∇φ)`. -/
theorem integral_bochner (hg : g.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) :
    ∫ x, (g x).hom (g x).dual (hessian g φ x) (hessian g φ x) ∂g.volumeMeasure =
      ∫ x, laplacian g φ x ^ 2 ∂g.volumeMeasure -
        ∫ x, g.ricci x (gradient g φ x) (gradient g φ x) ∂g.volumeMeasure := by
  have hg1 : g.SmoothMetric 1 := hg.of_le le_top
  have : IsLocallyFiniteMeasure g.volumeMeasure := hg1.isLocallyFiniteMeasure
  have int {f : X → ℝ} (hf : Smooth 0 f) : Integrable f g.volumeMeasure :=
    hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hY := smooth_gradient hg hφ
  have hB := smooth_gradD hg hφ
  have hlap : Smooth ⊤ (laplacian g φ) := fun x =>
    SmoothWithin.laplacian (n := ⊤) uniqueDiffOnLeaves_univ (mem_univ x) (hg x) (hφ x)
  have hω : (tangentBundle X).dual.SmoothSection ⊤ (fun y => g y (gradient g φ y) ∘L gradD g φ y) :=
    fun x => Bundle.SmoothSectionWithin.clm_comp ((hg x).smoothSectionWithin.clm_apply (hY x)) (hB x)
  have hdφ : (tangentBundle X).dual.SmoothSection ⊤ (diff φ) := fun x =>
    SmoothWithin.smoothSectionWithin_dual_diffWithin (n := ⊤) (hφ x) uniqueDiffOnLeaves_univ (mem_univ x)
  have hη : (tangentBundle X).dual.SmoothSection ⊤ (laplacian g φ • diff φ) := fun x =>
    Bundle.SmoothSectionWithin.smul (hlap x) (hdφ x)
  have hdiv {α : X → E →L[ℝ] ℝ} (hα : (tangentBundle X).dual.SmoothSection ⊤ α) :
      Integrable (covariantDivergence g α) g.volumeMeasure ∧
        ∫ x, covariantDivergence g α x ∂g.volumeMeasure = 0 :=
    ⟨int fun x => Bundle.SmoothSectionWithin.covariantDivergence_scalar (n := 0) uniqueDiffOnLeaves_univ
        (mem_univ x) ((hg x).of_le le_top) ((hα x).of_le le_top),
      integral_covariantDivergence_eq_zero hg1 (fun x => (hα x).of_le le_top) (.of_compactSpace _)
        fun x hx => (hx (Boundaryless.inside x)).elim⟩
  have hric : Integrable (fun x => g.ricci x (gradient g φ x) (gradient g φ x)) g.volumeMeasure :=
    int fun x => Bundle.smoothSectionWithin_one.mp
      ((((Bundle.SmoothFiberMetricWithin.smoothSectionWithin_ricciWithin 0 ((hg x).of_le le_top)
        (mem_univ x) uniqueDiffOnLeaves_univ).clm_apply ((hY x).of_le le_top)).clm_apply ((hY x).of_le le_top)))
  have hsq : Integrable (fun x => laplacian g φ x ^ 2) g.volumeMeasure := by
    have := (hlap.continuous.pow 2).integrable_of_hasCompactSupport (μ := g.volumeMeasure) (.of_compactSpace _)
    exact this
  have hpt (x : X) : (g x).hom (g x).dual (hessian g φ x) (hessian g φ x) =
      (covariantDivergence g (fun y => g y (gradient g φ y) ∘L gradD g φ y) x -
        covariantDivergence g (laplacian g φ • diff φ) x) +
      (laplacian g φ x ^ 2 - g.ricci x (gradient g φ x) (gradient g φ x)) := by
    rw [bochner_divergence hg hφ]; ring
  have h0 := (hdiv hω).1.sub (hdiv hη).1
  have h1 := hsq.sub hric
  refine (integral_congr_ae (.of_forall hpt)).trans ((integral_add h0 h1).trans ?_)
  have e0 := integral_sub (hdiv hω).1 (hdiv hη).1
  have e1 := integral_sub hsq hric
  rw [(hdiv hω).2, (hdiv hη).2, sub_zero] at e0
  exact (congrArg₂ (· + ·) e0 e1).trans (zero_add _)

end Integral

end CosmicBackreaction

end
