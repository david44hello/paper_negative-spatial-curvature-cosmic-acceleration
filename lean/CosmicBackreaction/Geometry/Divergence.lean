-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Setup
public import CosmicBackreaction.Defs

@[expose] public section

/-!
# The divergence of `S`, and lower Ricci bounds

`div S = (4/3) d(Δφ) + 2 Ric(∇φ, ·)`, in the intrinsic form and in the chart at a point.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

section Pointwise

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  {G : Riemannian X} {φ : X → ℝ}

theorem smooth_laplacian (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) : Smooth ⊤ (laplacian G φ) := fun x ↦
  SmoothWithin.laplacian (n := ⊤) uniqueDiffOnLeaves_univ (mem_univ x) (hG x) (hφ x)

/-- The metric is divergence-free. -/
theorem divTensor_metric (hG : G.SmoothMetric ⊤) (x : X) : divTensor G G x = 0 := by
  change Gram.trace (G x) ((tangentBundle X).gram.covariantDerivativeWithin
    (VectorConnection.gram (G.leviCivitaWithin univ)) G univ x) = 0
  rw [metric_parallel hG x, map_zero]

/-- The divergence of the Hessian is `d(Δφ) + Ric(·, ∇φ)`. -/
theorem divTensor_hessian (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) (z : Coord3) :
    divTensor G (hessian G φ) x z = diff (laplacian G φ) x z + G.ricci x z (gradient G φ x) := by
  have hB := (smooth_gradD hG hφ x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have hM := ((hG x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)).smoothSectionWithin
  have hP := (regular_tangentBundle X x).regularWithin (s := univ) |>.of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have h := Bundle.covariantDivergenceWithin_comp (g := G) (Q := (tangentBundle X).dual)
    (B := G.leviCivita.hom 0) (L := G) (α := gradD G φ) G.leviCivita uniqueDiffOnLeaves_univ (mem_univ x)
    hP hP.dual hM hB
  rw [show ((tangentBundle X).hom (tangentBundle X).dual).covariantDerivativeWithin
    (G.leviCivita.hom (G.leviCivita.hom 0)) G univ x = 0 from metric_parallel hG x,
    ContinuousLinearMap.comp_zero, map_zero, add_zero] at h
  rw [show hessian G φ = fun y ↦ G y ∘L gradD G φ y from funext fun y ↦ hessian_eq hG hφ y]
  exact (DFunLike.congr_fun h z).trans (laplacian_gradient hG hφ x z)

/-- `div S = (4/3) d(Δφ) + 2 Ric(·, ∇φ)`. -/
theorem divTensor_shear (hG : G.SmoothMetric ⊤) (hφ : Smooth ⊤ φ) (x : X) (z : Coord3) :
    divTensor G (shearField G φ) x z =
      4 / 3 * diff (laplacian G φ) x z + 2 * G.ricci x z (gradient G φ x) := by
  have hL := smooth_laplacian hG hφ
  have hP := (regular_tangentBundle X x).regularWithin (s := univ) |>.of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have hM : (tangentBundle X).gram.SmoothSectionWithin 1 G univ x :=
    ((hG x).of_le (le_top : (1 : ℕ∞) ≤ ⊤)).smoothSectionWithin
  have hf : SmoothWithin 1 (fun y ↦ 1 / 3 * laplacian G φ y) univ x :=
    (smoothWithin_const.mul (hL x)).of_le le_top
  have hH : (tangentBundle X).gram.SmoothSectionWithin 1 (hessian G φ) univ x := by
    rw [show hessian G φ = fun y ↦ G y ∘L gradD G φ y from funext fun y ↦ hessian_eq hG hφ y]
    exact hM.clm_comp ((smooth_gradD hG hφ x).of_le le_top)
  have hfM : (tangentBundle X).gram.SmoothSectionWithin 1
      ((fun y ↦ 1 / 3 * laplacian G φ y) • (G : X → Gram Coord3)) univ x :=
    Bundle.SmoothSectionWithin.smul hf hM
  have h1 : divTensor G ((fun y ↦ 1 / 3 * laplacian G φ y) • (G : X → Gram Coord3)) x =
      (1 / 3 * laplacian G φ x) • divTensor G G x + G x (gradient G (fun y ↦ 1 / 3 * laplacian G φ y) x) :=
    Bundle.covariantDivergenceWithin_smul uniqueDiffOnLeaves_univ (mem_univ x) hP.dual (hG.isGram x) hf hM
  have h2 : G x (gradient G (fun y ↦ 1 / 3 * laplacian G φ y) x) = (1 / 3 : ℝ) • diff (laplacian G φ) x := by
    refine ((hG.isGram x).apply_inverse _).trans ?_
    ext z
    exact diffWithin_const_mul_apply (mem_univ x) uniqueDiffOnLeaves_univ ((hL x).of_le le_top) (1 / 3 : ℝ) z
  have h3 : divTensor G (hessian G φ - (fun y ↦ 1 / 3 * laplacian G φ y) • (G : X → Gram Coord3)) x =
      divTensor G (hessian G φ) x - divTensor G ((fun y ↦ 1 / 3 * laplacian G φ y) • (G : X → Gram Coord3)) x :=
    Bundle.covariantDivergenceWithin_sub uniqueDiffOnLeaves_univ (mem_univ x) hH hfM
  have h4 : divTensor G (shearField G φ) x =
      (2 : ℝ) • divTensor G (hessian G φ - (fun y ↦ 1 / 3 * laplacian G φ y) • (G : X → Gram Coord3)) x :=
    Bundle.covariantDivergenceWithin_const_smul uniqueDiffOnLeaves_univ (mem_univ x) 2
  rw [h4, h3, h1, h2, divTensor_metric hG, smul_zero, zero_add]
  simp only [smul_apply, sub_apply, smul_eq_mul, divTensor_hessian hG hφ]
  ring

end Pointwise

section Chart

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  {g : Metric3 X} {G : Riemannian X} {φ : X → ℝ}

/-- A bilinear form on the gradient, in components. -/
theorem form_gradient (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) (b : Gram Coord3) (z : Coord3) :
    b z (gradient G φ x) =
      ∑ i, g.gradient φ x i * b z (diff (chartAt Coord3 x).symm (here x) (e i)) := by
  rw [← gradient_eq hg hφ x]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem linear_gradient (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) (α : Coord3 →L[ℝ] ℝ) :
    α (gradient G φ x) = ∑ i, g.gradient φ x i * α (diff (chartAt Coord3 x).symm (here x) (e i)) := by
  rw [← gradient_eq hg hφ x]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- `Dʲ Sᵢⱼ = (4/3) ∂ᵢ(Δφ) + 2 Rᵢⱼ Dʲφ` in the chart at `x`. -/
theorem divergence_shear (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) (i : Fin 3) :
    g.divergence (g.shearPotential φ) x i =
      4 / 3 * partialCoord i (inChart (g.laplacian φ) x) (here x) +
        2 * ∑ j, ricci (g.coeff x) i j (here x) * g.gradient φ x j := by
  have hL : Smooth ⊤ (g.laplacian φ) := by rw [laplacian_eq hg hφ]; exact smooth_laplacian hg.smooth hφ
  rw [divergence_eq hg (smoothSym_shear hg.smooth hφ) (agrees_shear hg hφ), divTensor_shear hg.smooth hφ,
    partial_eq_diff hL, laplacian_eq hg hφ, form_gradient hg hφ]
  simp only [ricci_component hg, mul_comm]

/-- `|Dφ|² = Dⁱφ ∂ᵢφ = gᵢⱼ Dⁱφ Dʲφ`. -/
theorem gradient_sq (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) :
    ∑ i, g.gradient φ x i * partialCoord i (inChart φ x) (here x) = diff φ x (gradient G φ x) := by
  simp only [partial_eq_diff hφ, linear_gradient hg hφ x (diff φ x)]

theorem coeff_gradient (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (x : X) :
    ∑ i, ∑ j, g.coeff x (here x) i j * g.gradient φ x i * g.gradient φ x j = diff φ x (gradient G φ x) := by
  have hc : ∀ i j, g.coeff x (here x) i j =
      G x (diff (chartAt Coord3 x).symm (here x) (e i)) (diff (chartAt Coord3 x).symm (here x) (e j)) := by
    intro i j
    have h := agrees_coeff hg x (here x) (here_mem_target x)
    rw [symm_here] at h
    rw [h]; rfl
  have h1 : diff φ x (gradient G φ x) = G x (gradient G φ x) (gradient G φ x) := by
    conv_lhs => rw [← (hg.smooth.isGram x).apply_inverse (diff φ x)]
    rfl
  have h2 (z : Coord3) := form_gradient hg hφ x (G x) z
  rw [h1, h2, ]
  simp only [hc, (hg.smooth.isGram x).symm (gradient G φ x), h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hg.smooth.isGram x).symm]
  ring

theorem gradient_sq_nonneg (hg : Agreement3 g G) (x : X) : 0 ≤ diff φ x (gradient G φ x) := by
  have hG := hg.smooth.isGram x
  have h1 : diff φ x (gradient G φ x) = G x (gradient G φ x) (gradient G φ x) := by
    conv_lhs => rw [← hG.apply_inverse (diff φ x)]
    rfl
  rw [h1]
  by_cases h0 : gradient G φ x = 0
  · rw [h0]; simp
  · exact (hG.pos h0).le

/-- A lower bound of the Ricci tensor on the gradient. -/
theorem ricciGradient_ge (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {c : ℝ} (hR : g.RicciGE c) (x : X) :
    c * diff φ x (gradient G φ x) ≤ g.ricciGradient φ x := by
  rw [← coeff_gradient hg hφ x]
  exact hR x fun i ↦ g.gradient φ x i

/-- On an Einstein metric `Ric(∇φ, ∇φ) = 2k |∇φ|²`. -/
theorem ricciGradient_einstein (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {k : ℝ} (hE : g.IsEinstein k) (x : X) :
    g.ricciGradient φ x = 2 * k * diff φ x (gradient G φ x) := by
  rw [← coeff_gradient hg hφ x, Metric3.ricciGradient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hE x i j]; ring

/-- On an Einstein metric `Rᵢⱼ Dʲφ = 2k ∂ᵢφ`. -/
theorem ricci_gradient_einstein (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) {k : ℝ} (hE : g.IsEinstein k) (x : X)
    (i : Fin 3) :
    ∑ j, ricci (g.coeff x) i j (here x) * g.gradient φ x j = 2 * k * partialCoord i (inChart φ x) (here x) := by
  have hc : ∀ j, g.coeff x (here x) i j =
      G x (diff (chartAt Coord3 x).symm (here x) (e i)) (diff (chartAt Coord3 x).symm (here x) (e j)) := by
    intro j
    have h := agrees_coeff hg x (here x) (here_mem_target x)
    rw [symm_here] at h
    rw [h]; rfl
  have h1 : diff φ x = G x (gradient G φ x) := ((hg.smooth.isGram x).apply_inverse (diff φ x)).symm
  rw [partial_eq_diff hφ, h1, (hg.smooth.isGram x).symm, form_gradient hg hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hE x i j, hc]; ring

end Chart

end CosmicBackreaction

end
