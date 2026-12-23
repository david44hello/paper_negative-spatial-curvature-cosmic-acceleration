-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.TheoremOne

@[expose] public section

/-!
# Theorem 1: the potential, the York decomposition, the last sentence of part (2), Obata's case
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

instance dimensionLEFour_coord3 : OAI.Yamabe.Sobolev.DimensionLEFour Coord3 := ⟨by simp⟩

/-! ### Multiples of a tensor in a chart -/

theorem partialCoord_const_mul (i : Fin 3) (c : ℝ) (f : Coord3 → ℝ) (y : Coord3) :
    partialCoord i (fun z ↦ c * f z) y = c * partialCoord i f y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [partialCoord]
  · have h : (fun z ↦ c * f z) = c • f := rfl
    have := invertibleOfNonzero hc
    rw [partialCoord, h, fderiv_const_smul_of_invertible]; rfl

theorem covTensor_const_smul (h T : Coord3 → Mat3) (c : ℝ) (k i j : Fin 3) (y : Coord3) :
    covTensor h (fun z ↦ c • T z) k i j y = c * covTensor h T k i j y := by
  simp only [covTensor, Matrix.smul_apply, smul_eq_mul, partialCoord_const_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem divergence_const_smul {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X]
    [IsManifold (𝓡 3) ∞ X] (g : Metric3 X) (T : Components X) (c : ℝ) (x : X) (i : Fin 3) :
    g.divergence (fun x y ↦ c • T x y) x i = c * g.divergence T x i := by
  simp only [Metric3.divergence, covTensor_const_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

section Closed

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] [ConnectedSpace X] {g : Metric3 X} {G : Riemannian X} {θ φ : X → ℝ}

theorem volume_aux (hg : Agreement3 g G) :
    g.IsVolume g.vol ∧ (∀ μ : Measure X, g.IsVolume μ → μ = g.vol) ∧
      0 < g.vol univ ∧ g.vol univ < ⊤ := by
  have hfin := finite_volume hg.smooth
  have : G.volumeMeasure.IsOpenPosMeasure := hg.smooth.isOpenPosMeasure
  rw [hg.vol]
  exact ⟨hg.isVolume, fun μ hμ ↦ Metric3.IsVolume.unique hμ hg.isVolume,
    isOpen_univ.measure_pos _ univ_nonempty, measure_lt_top _ _⟩

theorem killingField_const_smul (w : X → Coord3) (c : ℝ) (x : X) :
    killingField G (c • w) x = c • killingField G w x := by
  have h : covField G (c • w) x = c • covField G w x :=
    Bundle.covariantDerivativeWithin_const_smul (mem_univ x) uniqueDiffOnLeaves_univ c
  unfold killingField
  rw [h]
  ext u v
  simp only [ContinuousLinearMap.comp_smul, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, ContinuousLinearMap.toLinearMap_smul, map_smul]
  ring

/-- Every multiple of `S` is of the form `LW`. -/
theorem exists_killing_shear (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (c : ℝ) :
    ∃ W : VecField X, ∀ x, c • g.shearPotential φ x (here x) = g.conformalKilling W x (here x) := by
  have hw := (smooth_gradient hg.smooth hφ).const_smul c
  obtain ⟨W, hW⟩ := exists_vecField hw
  refine ⟨W, fun x ↦ ?_⟩
  refine (((agrees_shear hg hφ).smul c).eq_iff (agrees_killing hg hw hW) x).mpr ?_
  rw [← killingField_gradient hg.smooth hφ]
  exact (killingField_const_smul (gradient G φ) c x).symm

/-- For every number `c` there is a tensor field `c S`: symmetric, trace-free, of the form `LW`, with the
divergence `c div S`. -/
theorem exists_shear_multiple (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (c : ℝ) :
    ∃ σ : SymTensor X, (∀ x, σ.comp x (here x) = c • g.shearPotential φ x (here x)) ∧ g.TraceFree σ ∧
      (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      ∀ x i, g.divergence σ.comp x i = c * g.divergence (g.shearPotential φ) x i := by
  have hS := smoothSym_shear hg.smooth hφ
  obtain ⟨σ, hσ⟩ := exists_symTensor (hS.const_smul c)
  have hcomp : ∀ x, σ.comp x (here x) = c • g.shearPotential φ x (here x) := fun x ↦
    (hσ.eq_iff ((agrees_shear hg hφ).smul c) x).mpr rfl
  obtain ⟨W, hW⟩ := exists_killing_shear hg hφ c
  refine ⟨σ, hcomp, (traceZero_iff hg hσ).mpr fun x ↦ ?_, ⟨W, fun x ↦ (hcomp x).trans (hW x)⟩, fun x i ↦ ?_⟩
  · rw [map_smul, ← killingField_gradient hg.smooth hφ, traceZero_killing hg.smooth _ x, smul_zero]
  · rw [divergence_eq hg (hS.const_smul c) hσ, divergence_eq hg hS (agrees_shear hg hφ)]
    have e : divTensor G (fun x ↦ c • shearField G φ x) x = c • divTensor G (shearField G φ) x :=
      Bundle.covariantDivergenceWithin_const_smul uniqueDiffOnLeaves_univ (mem_univ x) c
    rw [e]; rfl

theorem theorem_1_2_shear_aux (hg : Agreement3 g G) (hφ : g.IsPotential θ φ) (hd : 0 < g.gap θ φ) :
    ∃ σ : SymTensor X,
      (∀ x, σ.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
      g.TraceFree σ ∧ (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      (g.MomentumConstraint θ σ ↔ ∀ x i, g.divergence (g.shearPotential φ) x i =
        4 / 3 * g.gap θ φ * partialCoord i (inChart θ x) (here x)) := by
  obtain ⟨σ, h1, h2, h3, h4⟩ :=
    exists_shear_multiple hg (Smooth.of_contMDiff hφ.1) (1 / (2 * g.gap θ φ))
  refine ⟨σ, h1, h2, h3, forall_congr' fun x ↦ forall_congr' fun i ↦ ?_⟩
  rw [h4]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- If `φ` is not constant and `S = 0`, then `θ = Δφ` has the potential `φ` and `K = 2/3`. -/
theorem of_shear_zero_aux (hg : Agreement3 g G) (hφ : Smooth ⊤ φ) (hne : ∃ x y, φ x ≠ φ y)
    (hS : ∀ x, g.shearPotential φ x (here x) = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g.laplacian φ) ∧ g.IsPotential (g.laplacian φ) φ ∧
      0 < g.variance (g.laplacian φ) ∧ g.alignment (g.laplacian φ) φ = 2 / 3 := by
  have hL := laplacian_eq hg hφ
  have hs : Smooth ⊤ (g.laplacian φ) := by
    rw [hL]
    exact fun x ↦ SmoothWithin.laplacian (n := ⊤) uniqueDiffOnLeaves_univ (mem_univ x) (hg.smooth x) (hφ x)
  have hm : g.mean (g.laplacian φ) = 0 := by rw [hL]; exact mean_laplacian hg hφ
  have hpot : g.IsPotential (g.laplacian φ) φ := ⟨hφ.contMDiff _ _, fun x ↦ by rw [hm, sub_zero]⟩
  have hvar : 0 < g.variance (g.laplacian φ) := by
    by_contra h
    have hc := (variance_pos_iff_aux hg hs).not.mp h
    push Not at hc
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have h0 : ∀ x, g.laplacian φ x = 0 := by
      have e : g.laplacian φ = fun _ ↦ g.laplacian φ x₀ := funext fun x ↦ hc x x₀
      rw [e, mean_const hg] at hm
      intro x
      rw [hc x x₀, hm]
    have hz : laplacian G φ = laplacian G (fun _ ↦ (0 : ℝ)) := funext fun x ↦ by
      rw [← hL, h0]
      exact (laplacianWithin_const 0).symm
    obtain ⟨c, hc'⟩ := eq_add_const_of_laplacian_eq hg.smooth hφ smooth_const hz
    obtain ⟨x, y, hxy⟩ := hne
    exact hxy (by have h1 := hc' x; have h2 := hc' y; linarith)
  exact ⟨hs.contMDiff _ _, hpot, hvar, ((theorem_1_1_aux hg hs hvar hpot).2.2.1).mpr hS⟩

theorem theorem_1_potential_aux (hg : Agreement3 g G) (hθ : Smooth ⊤ θ) :
    ∃ φ : X → ℝ, g.IsPotential θ φ ∧
      (∀ φ' : X → ℝ, g.IsPotential θ φ' → ∃ c : ℝ, ∀ x, φ' x = φ x + c) ∧
      ∃ V : VecField X, (∀ (x : X) (v : TangentSpace (𝓡 3) x),
          g.inner x (V.vec x) v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x v) ∧
        ∀ x, g.shearPotential φ x (here x) = g.conformalKilling V x (here x) := by
  have hf : Smooth ⊤ fun x ↦ θ x - g.mean θ := hθ.sub smooth_const
  have h0 : ∫ x, (θ x - g.mean θ) ∂G.volumeMeasure = 0 := by
    rw [integral_eq_mean hg, mean_sub hg hθ.continuous continuous_const, mean_const hg, sub_self, mul_zero]
  obtain ⟨φ, hφ, hL⟩ := exists_poisson hg.smooth hf h0
  have hpot : g.IsPotential θ φ := ⟨hφ.contMDiff _ _, fun x ↦ by rw [laplacian_eq hg hφ, hL]⟩
  obtain ⟨V, hV⟩ := exists_vecField (smooth_gradient hg.smooth hφ)
  refine ⟨φ, hpot, fun φ' hφ' ↦ ?_, V, inner_gradient hg hφ hV, fun x ↦ ?_⟩
  · refine eq_add_const_of_laplacian_eq hg.smooth hφ (Smooth.of_contMDiff hφ'.1) (funext fun x ↦ ?_)
    rw [potential_eq hg hpot, potential_eq hg hφ']
  · rw [(agrees_shear hg hφ).eq_iff (agrees_killing hg (smooth_gradient hg.smooth hφ) hV),
      killingField_gradient hg.smooth hφ]

theorem york_decomposition_aux (hg : Agreement3 g G) {σ : SymTensor X} (htr : g.TraceFree σ) :
    (∃ σL σT : SymTensor X, g.IsYork σ σL σT) ∧
    ∀ σL σT σL' σT' : SymTensor X, g.IsYork σ σL σT → g.IsYork σ σL' σT' →
      ∀ x, σL.comp x (here x) = σL'.comp x (here x) ∧ σT.comp x (here x) = σT'.comp x (here x) := by
  obtain ⟨τ, hτ, hA⟩ := exists_form σ
  have h0 := (traceZero_iff hg hA).mp htr
  constructor
  · obtain ⟨w, hw, hdiv⟩ := exists_york hg.smooth hτ h0
    have hLs := smoothSym_killing hg.smooth hw
    have hTs : SmoothSym fun x ↦ τ x - killingField G w x := hτ.sub hLs
    obtain ⟨W, hW⟩ := exists_vecField hw
    obtain ⟨σL, hσL⟩ := exists_symTensor hLs
    obtain ⟨σT, hσT⟩ := exists_symTensor hTs
    refine ⟨σL, σT, ⟨fun x ↦ ?_, ⟨W, fun x ↦ ?_⟩, fun x i ↦ ?_, ?_⟩⟩
    · refine (hA.eq_iff (hσL.add hσT) x).mpr ?_
      simp
    · exact (hσL.eq_iff (agrees_killing hg hw hW) x).mpr rfl
    · rw [divergence_eq hg hTs hσT]
      have e : divTensor G (fun x ↦ τ x - killingField G w x) x =
          divTensor G τ x - divTensor G (killingField G w) x :=
        Bundle.covariantDivergenceWithin_sub uniqueDiffOnLeaves_univ (mem_univ x)
          ((hτ.smooth x).of_le le_top) ((hLs.smooth x).of_le le_top)
      rw [e, hdiv, sub_self]; rfl
    · refine (traceZero_iff hg hσT).mpr fun x ↦ ?_
      rw [map_sub, h0 x, traceZero_killing hg.smooth w x, sub_self]
  · intro σL σT σL' σT' hY hY'
    obtain ⟨τL, hτL, hL⟩ := exists_form σL
    obtain ⟨τT, hτT, hT⟩ := exists_form σT
    obtain ⟨τL', hτL', hL'⟩ := exists_form σL'
    obtain ⟨τT', hτT', hT'⟩ := exists_form σT'
    obtain ⟨hs, hd, ht, w, hw, hLw⟩ := york_forms hg hτT hA hL hT hY
    obtain ⟨hs', hd', ht', w', hw', hLw'⟩ := york_forms hg hτT' hA hL' hT' hY'
    -- `ρ = τL - τL' = τT' - τT` is orthogonal to itself
    have hρ : (fun x ↦ τT' x - τT x) = fun x ↦ τL x - τL' x := funext fun x ↦ by
      have := (hs x).symm.trans (hs' x)
      rw [sub_eq_sub_iff_add_eq_add, add_comm (τT' x)]
      exact this.symm
    have hρs : SmoothSym fun x ↦ τT' x - τT x := hτT'.sub hτT
    have hρ0 : TraceZero G fun x ↦ τT' x - τT x := fun x ↦ by rw [map_sub, ht x, ht' x, sub_self]
    have hρd : ∀ x, divTensor G (fun x ↦ τT' x - τT x) x = 0 := fun x ↦ by
      have e : divTensor G (fun x ↦ τT' x - τT x) x = divTensor G τT' x - divTensor G τT x :=
        Bundle.covariantDivergenceWithin_sub uniqueDiffOnLeaves_univ (mem_univ x)
          ((hτT'.smooth x).of_le le_top) ((hτT.smooth x).of_le le_top)
      rw [e, hd x, hd' x, sub_self]
    have m1 : g.mean (formInner G (fun x ↦ τT' x - τT x) τL) = 0 := by
      rw [show τL = killingField G w from funext hLw]
      exact mean_transverse_killing hg hρs hρ0 hρd hw
    have m2 : g.mean (formInner G (fun x ↦ τT' x - τT x) τL') = 0 := by
      rw [show τL' = killingField G w' from funext hLw']
      exact mean_transverse_killing hg hρs hρ0 hρd hw'
    have m3 : g.mean (formInner G (fun x ↦ τT' x - τT x) (fun x ↦ τT' x - τT x)) = 0 := by
      have e : formInner G (fun x ↦ τT' x - τT x) (fun x ↦ τT' x - τT x) = fun x ↦
          formInner G (fun x ↦ τT' x - τT x) τL x - formInner G (fun x ↦ τT' x - τT x) τL' x := by
        funext x
        have hx : τT' x - τT x = τL x - τL' x := congrFun hρ x
        change (G x).hom (G x).dual (τT' x - τT x) (τT' x - τT x) = _
        conv_lhs => rw [hx, map_sub, ← hx]
      rw [e, mean_sub hg (continuous_formInner hg hρs hτL) (continuous_formInner hg hρs hτL'), m1, m2,
        sub_self]
    have hz := (mean_formInner_self_eq_zero hg hρs).mp m3
    intro x
    have hx : τT' x - τT x = τL x - τL' x := congrFun hρ x
    refine ⟨(hL.eq_iff hL' x).mpr (sub_eq_zero.mp (hx.symm.trans (hz x))), ?_⟩
    exact (hT.eq_iff hT' x).mpr (sub_eq_zero.mp (hz x)).symm

theorem theorem_1_2_hypotheses_aux (hg : Agreement3 g G) :
    ∃ (θ φ : X → ℝ) (σ σL σT : SymTensor X),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ 0 < g.variance θ ∧ g.IsPotential θ φ ∧ g.TraceFree σ ∧
        g.MomentumConstraint θ σ ∧ g.IsYork σ σL σT := by
  obtain ⟨θ, w, hθ, hne, hw, hdiv⟩ := exists_momentum_solution hg.smooth
  obtain ⟨φ, hφ, -⟩ := theorem_1_potential_aux hg hθ
  have hs := smoothSym_killing hg.smooth hw
  obtain ⟨σ, hσ⟩ := exists_symTensor hs
  have htr : g.TraceFree σ := (traceZero_iff hg hσ).mpr (traceZero_killing hg.smooth w)
  obtain ⟨σL, σT, hY⟩ := (york_decomposition_aux hg htr).1
  exact ⟨θ, φ, σ, σL, σT, hθ.contMDiff _ _, (variance_pos_iff_aux hg hθ).mpr hne, hφ, htr,
    (momentum_iff hg hθ hs hσ).mpr hdiv, hY⟩

/-- An eigenfunction that is a potential of a non-constant function has a positive eigenvalue. -/
theorem eigenvalue_pos (hg : Agreement3 g G) (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ) {l : ℝ}
    (heig : ∀ x, -g.laplacian φ x = l * φ x) : 0 < l := by
  have hs := Smooth.of_contMDiff hφ.1
  have hL : ∀ x, laplacian G φ x = -(l * φ x) := fun x ↦ by
    rw [← laplacian_eq hg hs, ← heig]; ring
  have h1 : g.variance θ = l ^ 2 * g.mean fun x ↦ φ x ^ 2 := by
    rw [variance_eq hg hφ, ← mean_const_mul hg]
    exact congrArg g.mean (funext fun x ↦ by rw [hL]; ring)
  have h2 : g.mean (fun x ↦ diff φ x (gradient G φ x)) = l * g.mean fun x ↦ φ x ^ 2 := by
    rw [mean_eq hg, integral_diff_gradient hg.smooth hs hs, mean_eq hg,
      show (fun x ↦ φ x * laplacian G φ x) = fun x ↦ -l * φ x ^ 2 from funext fun x ↦ by rw [hL]; ring,
      integral_const_mul]
    ring
  have h3 : 0 ≤ g.mean fun x ↦ diff φ x (gradient G φ x) := mean_nonneg hg fun x ↦ by
    have hG := hg.smooth.isGram x
    rw [← hG.apply_inverse (diff φ x)]
    change 0 ≤ G x (gradient G φ x) (gradient G φ x)
    by_cases h0 : gradient G φ x = 0
    · rw [h0]; simp
    · exact (hG.pos h0).le
  have h4 : 0 ≤ g.mean fun x ↦ φ x ^ 2 := mean_nonneg hg fun x ↦ sq_nonneg _
  have h5 : 0 < g.mean fun x ↦ φ x ^ 2 := by
    refine lt_of_le_of_ne h4 fun h ↦ hvar.ne' ?_
    rw [h1, ← h, mul_zero]
  rw [h2] at h3
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left h3 h5) fun h ↦ hvar.ne' ?_
  rw [h1, ← h]; ring

end Closed

end CosmicBackreaction

end
