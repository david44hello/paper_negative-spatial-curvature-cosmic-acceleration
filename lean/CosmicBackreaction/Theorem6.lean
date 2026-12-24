-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Geometry.TheoremSix
public import CosmicBackreaction.Buchert

@[expose] public section

/-!
# Theorem 6: the Reilly–Bochner bound on a compact domain with boundary
-/

open scoped Manifold ContDiff
open MeasureTheory Set Filter Topology
open OAI.Yamabe.Manifolds (Smooth.of_contMDiff)

noncomputable section

namespace CosmicBackreaction

section Domain

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (g : Metric3 X) (U : SmoothDomain X)

/-- **The boundary integral exists.** For every `u` that is continuous on some layer `{-δ ≤ f ≤ 0}`, `δ > 0`, the
averages over the layers `{-ε < f < 0}` converge for `ε → 0` from above. -/
theorem boundaryIntegral_tendsto {u : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u {x | -δ ≤ U.f x ∧ U.f x ≤ 0}) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in U.layer ε, u x * g.gradNorm U.f x ∂g.vol) (𝓝[>] (0 : ℝ))
      (𝓝 (g.boundaryIntegral U u)) := by
  have := ChartedSpace.locallyCompactSpace Coord3 X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact boundaryIntegral_tendsto_aux hG U hδ hu

/-- The Riemannian volume exists and is unique on every second countable Hausdorff 3-manifold, compact or not, and
compact sets have finite volume. -/
theorem volume_exists_unique' :
    g.IsVolume g.vol ∧ (∀ μ : Measure X, g.IsVolume μ → μ = g.vol) ∧ ∀ C : Set X, IsCompact C → g.vol C < ⊤ := by
  have := ChartedSpace.locallyCompactSpace Coord3 X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  rw [hG.vol]
  have := locallyFinite_volume hG.smooth
  exact ⟨hG.isVolume, fun μ hμ ↦ Metric3.IsVolume.unique hμ hG.isVolume, fun C hC ↦ hC.measure_lt_top⟩

/-- **The divergence theorem.** For every smooth vector field `W` the boundary integral of `⟨W, ν⟩` is the volume
integral of `div W = DₖWᵏ` over the domain. The right side does not depend on the defining function `f`. So the
boundary integral is the area integral, because every smooth function on `∂𝒟` is of the form `⟨W, ν⟩` (this last fact is
not part of the theorem). -/
theorem boundaryIntegral_gauss (W : VecField X) :
    g.boundaryIntegral U (fun x ↦ ∑ i, ∑ j, g.coeff x (here x) i j * W.comp x i (here x) * g.normal U x j) =
      ∫ x in U.interior, ∑ k, covVector (g.coeff x) (W.comp x) k k (here x) ∂g.vol := by
  have := ChartedSpace.locallyCompactSpace Coord3 X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact boundaryIntegral_gauss_aux hG U W

/-- **Theorem 6.** On a compact domain `𝒟` with smooth boundary let `σ` be a smooth symmetric trace-free solution of
the momentum constraint, `Var_𝒟(θ) > 0`, and `φ` a solution of the Neumann problem. Write `K = K_φ^𝒟`, `H = H_φ^∂𝒟`,
`B = B_σ`. Then `K + H ≤ 2/3`, with equality if and only if `S = 0` on `𝒟`, which forces `B = -⅔ Var_𝒟(θ)`. If
`K + H < 2/3`, then `Q_𝒟 ≤ ⅔ [1 - (1 + 3B/(2 Var))² / (1 - (3/2)(K + H))] Var_𝒟(θ)`. -/
theorem theorem_6 {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.varianceOn U θ)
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
  have := ChartedSpace.locallyCompactSpace Coord3 X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_6_aux hG (Smooth.of_contMDiff hθ) hvar hφ htr hmom

/-- **Theorem 6, the sources of positive regional backreaction.** Under the hypotheses of `theorem_6`, on a
flat or non-negatively curved domain, `Q_𝒟 > 0` requires a negative shear flux, `B_σ < 0`, or a concave part of the boundary, `H < 0`. -/
theorem theorem_6_sources {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x))
    (hR : ∀ x ∈ U.carrier, ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, ricci (g.coeff x) i j (here x) * v i * v j)
    (hQ : 0 < g.backreactionOn U θ σ) :
    g.shearFlux U σ φ < 0 ∨ g.boundaryAlignment U θ φ < 0 := by
  by_contra h
  push Not at h
  obtain ⟨hB, hH⟩ := h
  have hK : 0 ≤ g.alignmentOn U θ φ := by
    have := ChartedSpace.locallyCompactSpace Coord3 X
    apply transfer g
    intro _ _ _ _ _ _ G hG
    exact alignmentOn_nonneg hG hvar hR
  obtain ⟨h1, -, h2, h3⟩ := theorem_6 g U hθ hvar hφ htr hmom
  rcases h1.lt_or_eq with hlt | heq
  · have hd : 0 < 1 - 3 / 2 * (g.alignmentOn U θ φ + g.boundaryAlignment U θ φ) := by linarith
    have h4 : (1 : ℝ) ≤ (1 + 3 * g.shearFlux U σ φ / (2 * g.varianceOn U θ)) ^ 2 /
        (1 - 3 / 2 * (g.alignmentOn U θ φ + g.boundaryAlignment U θ φ)) := by
      rw [le_div_iff₀ hd]
      have h5 : 0 ≤ 3 * g.shearFlux U σ φ / (2 * g.varianceOn U θ) := by positivity
      nlinarith
    have h6 := h3 hlt
    have h7 := mul_nonneg (sub_nonneg.mpr h4) hvar.le
    linarith
  · have h4 := h2 heq
    linarith

/-- **Theorem 6, flat domains.** Under the hypotheses of `theorem_6`, if `Rᵢⱼ = 0` on `𝒟` and `∇^∂ φ = 0` on `∂𝒟`,
then `K = H = B_σ = 0` and `Q_𝒟 ≤ 0`. For spherically symmetric balls in `ℝ³` see `theorem_6_ball`. -/
theorem theorem_6_flat {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x))
    (hflat : ∀ x ∈ U.carrier, ∀ i j, ricci (g.coeff x) i j (here x) = 0)
    (htan : ∀ x ∈ U.boundary, ∀ i, g.tangentialGradient U φ x i = 0) :
    g.alignmentOn U θ φ = 0 ∧ g.boundaryAlignment U θ φ = 0 ∧ g.shearFlux U σ φ = 0 ∧
      g.backreactionOn U θ σ ≤ 0 := by
  have hK : g.alignmentOn U θ φ = 0 := by
    have := ChartedSpace.locallyCompactSpace Coord3 X
    apply transfer g
    intro _ _ _ _ _ _ G hG
    rw [Metric3.alignmentOn, meanOn_congr hG U (u' := fun _ ↦ 0) fun x hx ↦ by
      simp [Metric3.ricciGradient, hflat x hx], meanOn_const hG, zero_div]
  have hH : g.boundaryAlignment U θ φ = 0 := by
    have := ChartedSpace.locallyCompactSpace Coord3 X
    apply transfer g
    intro _ _ _ _ _ _ G hG
    exact boundaryAlignment_zero hG U (Smooth.of_contMDiff hφ.1) htan
  have hB : g.shearFlux U σ φ = 0 := by
    have := ChartedSpace.locallyCompactSpace Coord3 X
    apply transfer g
    intro _ _ _ _ _ _ G hG
    exact shearFlux_zero hG U (Smooth.of_contMDiff hφ.1) σ hφ.2.2 htan
  refine ⟨hK, hH, hB, ?_⟩
  have h1 := (theorem_6 g U hθ hvar hφ htr hmom).2.2.2 (by rw [hK, hH]; norm_num)
  rw [hK, hH, hB] at h1
  simpa using h1

/-- **Theorem 6, regional acceleration.** For a comoving domain in irrotational dust, `ä_𝒟 > 0` requires
`Q_𝒟 > 4πG ⟨ρ⟩_𝒟`. -/
theorem theorem_6_acceleration (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I)
    (hacc : 0 < deriv (deriv (D.scaleOn U)) t) :
    4 * Real.pi * D.G * (D.γ t).meanOn U (D.ρ t) < (D.γ t).backreactionOn U (D.θ t) (D.σ t) := by
  have hV : 0 < (D.γ t).volumeOn U := by
    have := ChartedSpace.locallyCompactSpace Coord3 X
    apply transfer (D.γ t)
    intro _ _ _ _ _ _ G hG
    exact volumeOn_pos hG U
  have h1 := buchert_domain X D U t ht
  have h2 : 0 < deriv (deriv (D.scaleOn U)) t / D.scaleOn U t := div_pos hacc (Real.rpow_pos_of_pos hV _)
  linarith

end Domain

end CosmicBackreaction

end
