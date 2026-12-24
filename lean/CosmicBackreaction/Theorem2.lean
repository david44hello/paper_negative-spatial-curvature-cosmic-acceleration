-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Theorem1
public import CosmicBackreaction.Geometry.TheoremTwo
public import CosmicBackreaction.Buchert
public import CosmicBackreaction.SphereModes

@[expose] public section

/-!
# Theorems 2 and 5 (1): dust spacetimes. Theorems 3 and 7: Einstein slices and sourced slices
-/

open scoped Manifold ContDiff
open MeasureTheory Set
open OAI.Yamabe.Manifolds (Smooth.of_contMDiff)

noncomputable section

namespace CosmicBackreaction

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### Positive backreaction needs `K < 0` -/

/-- On a closed slice with the momentum constraint and `K ≥ 0` (for `Var(θ) > 0`) one has `Q ≤ -⟨|σT|²⟩ ≤ 0`. -/
theorem backreaction_le_transverse (g : Metric3 X) {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    {σ σL σT : SymTensor X} (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT)
    (hK : ∀ φ, g.IsPotential θ φ → 0 < g.variance θ → 0 ≤ g.alignment θ φ) :
    g.backreaction θ σ ≤ -g.mean (g.normSq σT.comp) := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact backreaction_le_of_nonneg hG (Smooth.of_contMDiff hθ) htr hmom hY hK

theorem mean_normSq_nonneg' (g : Metric3 X) (σ : SymTensor X) : 0 ≤ g.mean (g.normSq σ.comp) := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact mean_normSq_nonneg hG σ

theorem alignment_nonneg' (g : Metric3 X) {θ φ : X → ℝ} (hφ : g.IsPotential θ φ) (hR : g.RicciGE 0) :
    0 ≤ g.alignment θ φ := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact alignment_nonneg hG hφ (variance_nonneg hG θ) hR

/-- **Only negative Ricci alignment gives positive backreaction.** On every closed slice with a
trace-free solution `σ` of the momentum constraint of irrotational dust, `Q > 0` requires `Var(θ) > 0` and `K < 0`. -/
theorem negative_alignment_of_pos (g : Metric3 X) {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hφ : g.IsPotential θ φ) {σ : SymTensor X} (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ)
    (hQ : 0 < g.backreaction θ σ) : 0 < g.variance θ ∧ g.alignment θ φ < 0 := by
  have hvar : 0 < g.variance θ := by
    by_contra h
    have h0 : g.variance θ = 0 := by
      have hc := (variance_pos_iff g hθ).not.mp h
      push Not at hc
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      have := secondCountable_of_compact X
      refine le_antisymm (not_lt.mp h) ?_
      apply transfer g
      intro _ _ _ _ _ _ G hG
      exact variance_nonneg hG θ
    have h1 := theorem_1_3 g hθ h0 σ
    linarith [h1.1, h1.2]
  refine ⟨hvar, ?_⟩
  by_contra h
  obtain ⟨⟨σL, σT, hY⟩, -⟩ := york_decomposition g htr
  obtain ⟨-, hd, -, -, -, hle, hle', -⟩ := theorem_1_2 g hθ hvar hφ htr hmom hY
  have hc : g.ceiling θ φ ≤ 0 := by
    rw [Metric3.ceiling, neg_div, neg_mul, neg_nonpos]
    exact mul_nonneg (div_nonneg (not_lt.mp h) hd.le) hvar.le
  linarith

/-! ### Dust slices -/

section Dust

variable (D : DustSpacetime X) {t : ℝ}

theorem DustSpacetime.smooth_slice (ht : t ∈ D.I) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (D.θ t) := by
  have h : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun x : X ↦ (t, x) := contMDiff_const.prodMk contMDiff_id
  exact D.smooth_expansion.comp_contMDiff h fun x ↦ ⟨ht, mem_univ x⟩

theorem DustSpacetime.scale_pos (t : ℝ) : 0 < D.scale t := by
  have h := (volume_exists_unique (D.γ t)).2.2
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos h.1.ne' h.2.ne) _

/-- **The effective deceleration parameter.** For `H ≠ 0` one has `q = ½ Ω_m + 2 Ω_Q` with `Ω_Q = -Q/(6H²)`. -/
theorem deceleration_eq (ht : t ∈ D.I) (hH : D.hubble t ≠ 0) :
    D.deceleration t = 1 / 2 * D.omegaMatter t + 2 * (-D.backreaction t / (6 * D.hubble t ^ 2)) := by
  have ha := (D.scale_pos t).ne'
  have hda : deriv D.scale t ≠ 0 := fun h ↦ hH (by rw [DustSpacetime.hubble, h, zero_div])
  have h2 := (buchert_slice X D t ht).2
  have h3 : D.deceleration t = -(deriv (deriv D.scale) t / D.scale t) / D.hubble t ^ 2 := by
    rw [DustSpacetime.deceleration, DustSpacetime.hubble]; field_simp
  have h4 : deriv (deriv D.scale) t / D.scale t =
      (-(4 * Real.pi * D.G * D.meanDensity t) + D.backreaction t) / 3 := by linarith
  rw [h3, h4, DustSpacetime.omegaMatter]
  field_simp
  ring

end Dust

/-- **Theorem 2.** On a closed slice of irrotational dust with `Rᵢⱼ ≥ 0` and `⟨ρ⟩ ≥ 0` there is no positive
backreaction, and the scale factor `a = V^(1/3)` of the volume `V` has `ä ≤ 0`. If `H ≠ 0`, then
`q ≥ Ω_m/2 + ⟨|σT|²⟩/(3H²) ≥ Ω_m/2`, and `q > 0` if `⟨ρ⟩ > 0`. `σL` and `σT` are the parts of a York
decomposition of the shear `σ`. -/
theorem theorem_2 (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I)
    (hR : (D.γ t).RicciGE 0) (hρ : 0 ≤ D.meanDensity t) {σL σT : SymTensor X}
    (hY : (D.γ t).IsYork (D.σ t) σL σT) :
    D.backreaction t ≤ -(D.γ t).mean ((D.γ t).normSq σT.comp) ∧
    -(D.γ t).mean ((D.γ t).normSq σT.comp) ≤ 0 ∧
    3 * (deriv (deriv D.scale) t / D.scale t) ≤
      -(4 * Real.pi * D.G * D.meanDensity t) - (D.γ t).mean ((D.γ t).normSq σT.comp) ∧
    -(4 * Real.pi * D.G * D.meanDensity t) - (D.γ t).mean ((D.γ t).normSq σT.comp) ≤ 0 ∧
    (D.hubble t ≠ 0 →
      1 / 2 * D.omegaMatter t + (D.γ t).mean ((D.γ t).normSq σT.comp) / (3 * D.hubble t ^ 2) ≤ D.deceleration t ∧
      1 / 2 * D.omegaMatter t ≤
        1 / 2 * D.omegaMatter t + (D.γ t).mean ((D.γ t).normSq σT.comp) / (3 * D.hubble t ^ 2) ∧
      (0 < D.meanDensity t → 0 < D.deceleration t)) := by
  have hQ : D.backreaction t ≤ -(D.γ t).mean ((D.γ t).normSq σT.comp) :=
    backreaction_le_transverse (D.γ t) (D.smooth_slice ht) (D.traceFree t ht) (D.momentum t ht) hY
      fun φ hφ _ ↦ alignment_nonneg' (D.γ t) hφ hR
  have hT := mean_normSq_nonneg' (D.γ t) σT
  have hb := (buchert_slice X D t ht).2
  have hG := D.G_pos
  have hM : 0 ≤ 4 * Real.pi * D.G * D.meanDensity t := by positivity
  refine ⟨hQ, by linarith, by linarith, by linarith, fun hH ↦ ?_⟩
  have hH2 : 0 < D.hubble t ^ 2 := by positivity
  have hm : 1 / 2 * D.omegaMatter t = 4 * Real.pi * D.G * D.meanDensity t / (3 * D.hubble t ^ 2) := by
    rw [DustSpacetime.omegaMatter]; ring
  have hq : D.deceleration t = 1 / 2 * D.omegaMatter t + -D.backreaction t / (3 * D.hubble t ^ 2) := by
    rw [deceleration_eq D ht hH]; ring
  have h1 : (D.γ t).mean ((D.γ t).normSq σT.comp) / (3 * D.hubble t ^ 2) ≤
      -D.backreaction t / (3 * D.hubble t ^ 2) := by gcongr; linarith
  have h2 : 0 ≤ (D.γ t).mean ((D.γ t).normSq σT.comp) / (3 * D.hubble t ^ 2) := by positivity
  refine ⟨by rw [hq]; linarith, by linarith, fun hρ' ↦ ?_⟩
  have h3 : 0 < 1 / 2 * D.omegaMatter t := by rw [hm]; positivity
  rw [hq]; linarith

/-- **Theorem 2, flat slices.** If `Rᵢⱼ = 0` and the trace-free `σ` solves the momentum constraint, then
`Dʲ(Sᵢⱼ/2) = ⅔ Dᵢθ`, the longitudinal part of the shear is `S/2`, and `Q = -⟨|σT|²⟩ ≤ 0` exactly. -/
theorem theorem_2_flat (g : Metric3 X) (hflat : ∀ x i j, ricci (g.coeff x) i j (here x) = 0)
    {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hφ : g.IsPotential θ φ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    (∀ x i, g.divergence (fun x y ↦ (1 / 2 : ℝ) • g.shearPotential φ x y) x i =
      2 / 3 * partialCoord i (inChart θ x) (here x)) ∧
    (∀ x, σL.comp x (here x) = (1 / 2 : ℝ) • g.shearPotential φ x (here x)) ∧
    g.backreaction θ σ = -g.mean (g.normSq σT.comp) ∧ -g.mean (g.normSq σT.comp) ≤ 0 := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_2_flat_aux hG hflat (Smooth.of_contMDiff hθ) hφ hmom hY

/-- **Theorem 5 (1), the two forms of the threshold.** For all numbers `K < 2/3` and `M < ⅔ V` the conditions
`-K/(1 - (3/2) K) V > M` and `-K > M/(V - (3/2) M)` are equivalent. -/
theorem theorem_5_1_threshold {K V M : ℝ} (hK : K < 2 / 3) (hM : M < 2 / 3 * V) :
    M < -K / (1 - 3 / 2 * K) * V ↔ M / (V - 3 / 2 * M) < -K := by
  exact threshold_iff hK hM

/-- **Theorem 5 (1).** In a closed irrotational dust spacetime with `⟨ρ⟩ > 0`, acceleration `ä > 0` requires
`Var(θ) > 0`, `K < 0`, `⅔ Var(θ) > M` and `(-K/d) Var(θ) > M`, where `M = 4πG⟨ρ⟩ + ⟨|σT|²⟩`, and also
`-K > M / (Var(θ) - (3/2) M)`. The last two conditions are equivalent for all numbers `K < 2/3` and `M < ⅔ V`, see
`theorem_5_1_threshold`. `σL` and `σT` are the parts of a York decomposition of the shear `σ`. -/
theorem theorem_5_1 (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I)
    (hρ : 0 < D.meanDensity t) (hacc : 0 < deriv (deriv D.scale) t) {φ : X → ℝ}
    (hφ : (D.γ t).IsPotential (D.θ t) φ) {σL σT : SymTensor X} (hY : (D.γ t).IsYork (D.σ t) σL σT) :
    let K := (D.γ t).alignment (D.θ t) φ
    let V := (D.γ t).variance (D.θ t)
    let M := 4 * Real.pi * D.G * D.meanDensity t + (D.γ t).mean ((D.γ t).normSq σT.comp)
    0 < V ∧ K < 0 ∧ M < 2 / 3 * V ∧ M < -K / (1 - 3 / 2 * K) * V ∧ M / (V - 3 / 2 * M) < -K := by
  intro K V M
  have hθ := D.smooth_slice ht
  have hT := mean_normSq_nonneg' (D.γ t) σT
  have hG := D.G_pos
  have hm : 0 < 4 * Real.pi * D.G * D.meanDensity t := by positivity
  have hb := (buchert_slice X D t ht).2
  have hacc' : 0 < 3 * (deriv (deriv D.scale) t / D.scale t) :=
    mul_pos (by norm_num) (div_pos hacc (D.scale_pos t))
  have hQ : 4 * Real.pi * D.G * D.meanDensity t < (D.γ t).backreaction (D.θ t) (D.σ t) := by
    change _ < D.backreaction t
    linarith
  obtain ⟨hvar, hK⟩ := negative_alignment_of_pos (D.γ t) hθ hφ (D.traceFree t ht) (D.momentum t ht) (hm.trans hQ)
  obtain ⟨hlt, hd, -, -, -, hle, -⟩ :=
    theorem_1_2 (D.γ t) hθ hvar hφ (D.traceFree t ht) (D.momentum t ht) hY
  have h1 : M < -K / (1 - 3 / 2 * K) * V := by
    have : (D.γ t).ceiling (D.θ t) φ = -K / (1 - 3 / 2 * K) * V := rfl
    rw [this] at hle
    change 4 * Real.pi * D.G * D.meanDensity t + (D.γ t).mean ((D.γ t).normSq σT.comp) < _
    linarith
  have hV : 0 < V := hvar
  have hK' : K < 0 := hK
  have h2 : -K / (1 - 3 / 2 * K) * V < 2 / 3 * V := by
    refine mul_lt_mul_of_pos_right ?_ hV
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨hV, hK', h1.trans h2, h1, (threshold_iff (by linarith) (h1.trans h2)).mp h1⟩

/-- **Theorem 3 (1).** On a closed Einstein 3-manifold, `Rᵢⱼ = 2k γᵢⱼ`, let `θ - ⟨θ⟩` be an eigenfunction with
eigenvalue `λ > 0`, `λ ≠ 3k`. Then `K = 2k/λ`, and `σ = S / (2(1 - 3k/λ))` is a purely longitudinal solution of the
momentum constraint that attains the ceiling: `Q = B = -2k/(λ - 3k) Var(θ)`. -/
theorem theorem_3_1 (g : Metric3 X) {k l : ℝ} (hE : g.IsEinstein k) (hl : 0 < l) (hne : l ≠ 3 * k)
    {θ φ : X → ℝ} (hθ : g.IsEigenmode θ l) (hφ : g.IsPotential θ φ) :
    g.alignment θ φ = 2 * k / l ∧ ∃ σ : SymTensor X,
      (∀ x, σ.comp x (here x) = (1 / (2 * (1 - 3 * k / l))) • g.shearPotential φ x (here x)) ∧
      g.TraceFree σ ∧ (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
      g.backreaction θ σ = -(2 * k) / (l - 3 * k) * g.variance θ := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_3_1_aux hG hE hl hne hθ hφ

/-- **Theorem 3 (1), closed hyperbolic 3-manifolds** (`k = -1`, `Rᵢⱼ = -2 γᵢⱼ`). For every eigenmode with
`λ > 0` one has `Q = 2/(λ + 3) Var(θ) > 0` for the longitudinal solution, which attains the ceiling. -/
theorem theorem_3_1_hyperbolic (g : Metric3 X) (hE : g.IsEinstein (-1)) {l : ℝ} (hl : 0 < l) {θ φ : X → ℝ}
    (hθ : g.IsEigenmode θ l) (hφ : g.IsPotential θ φ) :
    ∃ σ : SymTensor X, g.TraceFree σ ∧
      (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
      g.backreaction θ σ = 2 / (l + 3) * g.variance θ ∧ 0 < g.backreaction θ σ := by
  obtain ⟨-, σ, -, h2, h3, h4, h5, h6⟩ := theorem_3_1 g hE hl (by linarith) hθ hφ
  have h7 : g.backreaction θ σ = 2 / (l + 3) * g.variance θ := by
    rw [h6]; congr 1; ring_nf
  exact ⟨σ, h2, h3, h4, h5, h7, by rw [h7]; exact mul_pos (by positivity) hθ.2.1⟩

/-- **Theorem 3 (1), the unit sphere.** The positive eigenvalues on the unit round `S³` are the numbers `ℓ(ℓ+2)`,
`ℓ ≥ 1`. For `ℓ = 1` one has `K = 2/3` and `S = 0`, and the momentum constraint has no trace-free solution. For `ℓ ≥ 2` the longitudinal solution has `Q = -2/(ℓ(ℓ+2) - 3) Var(θ) < 0`, which is `-⅖ Var(θ)` for
`ℓ = 2`. -/
theorem theorem_3_1_sphere (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w)) :
    (∀ (θ : Sphere3 → ℝ) (l : ℝ), 0 < l → g.IsEigenmode θ l → ∃ n : ℕ, 1 ≤ n ∧ l = n * (n + 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ θ, g.IsEigenmode θ (n * (n + 2))) ∧
    (∀ θ φ : Sphere3 → ℝ, g.IsEigenmode θ 3 → g.IsPotential θ φ → g.alignment θ φ = 2 / 3 ∧
      (∀ x, g.shearPotential φ x (here x) = 0) ∧
      ¬ ∃ σ : SymTensor Sphere3, g.TraceFree σ ∧ g.MomentumConstraint θ σ) ∧
    ∀ (n : ℕ) (θ φ : Sphere3 → ℝ), 2 ≤ n → g.IsEigenmode θ (n * (n + 2)) → g.IsPotential θ φ →
      ∃ σ : SymTensor Sphere3, g.TraceFree σ ∧
        (∃ W : VecField Sphere3, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
        g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
        g.backreaction θ σ = -2 / (n * (n + 2) - 3) * g.variance θ ∧ g.backreaction θ σ < 0 := by
  have : ConnectedSpace Sphere3 := by
    refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hE : g.IsEinstein 1 := fun p i j ↦ by
    have h := ricci_round (r := 1) one_pos g (fun p v w ↦ by rw [hg, one_pow, one_mul]) p i j
    rw [h]; norm_num
  have hs := sphere_spectrum g hg
  refine ⟨fun θ l hl hθ ↦ (hs l hl).mp ⟨θ, hθ⟩, fun n hn ↦ ?_, fun θ φ hθ hφ ↦ ?_, fun n θ φ hn hθ hφ ↦ ?_⟩
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (hs (n * (n + 2)) (by positivity)).mpr ⟨n, hn, rfl⟩
  · have hK : g.alignment θ φ = 2 / 3 := by
      have := secondCountable_of_compact Sphere3
      have h : g.alignment θ φ = 2 * 1 / 3 := by
        apply transfer g
        intro _ _ _ _ _ _ G hG
        exact alignment_einstein hG hE three_ne_zero hθ hφ
      rw [h]; norm_num
    refine ⟨hK, (theorem_1_1 g hθ.1 hθ.2.1 hφ).2.2.1.mp hK, ?_⟩
    rintro ⟨σ, htr, hmom⟩
    exact (theorem_1_2_strict g hθ.1 hθ.2.1 hφ htr hmom).1.ne hK
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h8 : 0 < (n : ℝ) * (n + 2) - 3 := by nlinarith
    obtain ⟨-, σ, -, h2, h3, h4, h5, h6⟩ :=
      theorem_3_1 g hE (l := n * (n + 2)) (by positivity) (by linarith) hθ hφ
    have h7 : g.backreaction θ σ = -2 / (n * (n + 2) - 3) * g.variance θ := by
      rw [h6]; norm_num
    refine ⟨σ, h2, h3, h4, h5, h7, ?_⟩
    rw [h7]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) h8) hθ.2.1

/-- **Theorem 3 (2), the spectral-gap ceiling.** Let `θ` be smooth, `Var(θ) > 0`, let `σ` be a trace-free solution of the momentum
constraint, and `Rᵢⱼ ≥ -κ γᵢⱼ` with `κ ≥ 0`. Then `Q ≤ κ/(λ₁ + (3/2)κ) Var(θ) - ⟨|σT|²⟩`. The condition `λ₁ > 0` of the
paper is not needed. `σL` and `σT` are the parts of a York decomposition of `σ`. -/
theorem theorem_3_2 (g : Metric3 X) {κ : ℝ} (hκ : 0 ≤ κ) (hR : g.RicciGE (-κ))
    {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.backreaction θ σ ≤ κ / (g.firstEigenvalue + 3 / 2 * κ) * g.variance θ - g.mean (g.normSq σT.comp) := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_3_2_all hG hκ hR (Smooth.of_contMDiff hθ) hvar htr hmom hY

/-- **Theorem 7.** On a closed slice let `σ` be a smooth trace-free solution of the momentum constraint with a momentum
density `j`, `Dʲσᵢⱼ = ⅔ Dᵢθ - 8πG jᵢ`, `G > 0`, with the York decomposition `σ = σL + σT`. Let `φ` be the potential of `θ`,
`Var(θ) > 0`, `K < 2/3` and `J = 12πG ⟨jᵢ Dⁱφ⟩ / Var(θ)`. Then `Q ≤ ⅔ [1 - (1+J)²/(1 - (3/2)K)] Var(θ) - ⟨|σT|²⟩`. If
moreover `Rᵢⱼ ≥ 0`, then `Q > 0` requires `J < 0` and `(1+J)² < 1 - (3/2)K`. -/
theorem theorem_7 (g : Metric3 X) {G : ℝ} (hG : 0 < G) {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ) (hK : g.alignment θ φ < 2 / 3)
    {σ σL σT : SymTensor X} {j : X → Fin 3 → ℝ} (htr : g.TraceFree σ) (hmom : g.SourcedConstraint G θ σ j)
    (hY : g.IsYork σ σL σT) :
    let K := g.alignment θ φ
    let J := 12 * Real.pi * G * g.mean (fun x ↦ ∑ i, j x i * g.gradient φ x i) / g.variance θ
    g.backreaction θ σ ≤ 2 / 3 * (1 - (1 + J) ^ 2 / (1 - 3 / 2 * K)) * g.variance θ - g.mean (g.normSq σT.comp) ∧
    (g.RicciGE 0 → 0 < g.backreaction θ σ → J < 0 ∧ (1 + J) ^ 2 < 1 - 3 / 2 * K) := by
  intro K J
  have h1 : g.backreaction θ σ ≤
      2 / 3 * (1 - (1 + J) ^ 2 / (1 - 3 / 2 * K)) * g.variance θ - g.mean (g.normSq σT.comp) := by
    have := secondCountable_of_compact X
    apply transfer g
    intro _ _ _ _ _ _ H hH
    exact theorem_7_aux hH (Smooth.of_contMDiff hθ) hvar hφ hK htr hmom hY
  refine ⟨h1, fun hR hQ ↦ ?_⟩
  have hK0 : 0 ≤ K := alignment_nonneg' g hφ hR
  have hd : 0 < 1 - 3 / 2 * K := by
    have : K < 2 / 3 := hK
    linarith
  have hT := mean_normSq_nonneg' g σT
  have h2 : 0 < 2 / 3 * (1 - (1 + J) ^ 2 / (1 - 3 / 2 * K)) * g.variance θ := by linarith
  have h3 : 0 < 1 - (1 + J) ^ 2 / (1 - 3 / 2 * K) := by
    have := pos_of_mul_pos_left h2 hvar.le
    linarith
  have h4 : (1 + J) ^ 2 < 1 - 3 / 2 * K := by
    rw [sub_pos, div_lt_one hd] at h3; exact h3
  exact ⟨by nlinarith, h4⟩

end CosmicBackreaction

end
