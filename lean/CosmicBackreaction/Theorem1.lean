-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Geometry.Setup
public import CosmicBackreaction.Geometry.Sphere
import CosmicBackreaction.Geometry.ObataProof

@[expose] public section

/-!
# Theorem 1: the exact remainder identity and the master bound

`Σ` is a closed connected smooth 3-manifold `X` with a smooth Riemannian metric `g`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set
open OAI.Yamabe.Manifolds (Smooth.of_contMDiff)

noncomputable section

namespace CosmicBackreaction

section Closed

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] (g : Metric3 X)

/-- On a closed connected 3-manifold the Riemannian volume exists, is unique, and is finite and positive. -/
theorem volume_exists_unique :
    g.IsVolume g.vol ∧ (∀ μ : Measure X, g.IsVolume μ → μ = g.vol) ∧
      0 < g.vol univ ∧ g.vol univ < ⊤ := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact volume_aux hG

/-- `Var(θ) > 0` says that the smooth function `θ` is not constant. -/
theorem variance_pos_iff {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) :
    0 < g.variance θ ↔ ∃ x y, θ x ≠ θ y := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact variance_pos_iff_aux hG (Smooth.of_contMDiff hθ)

/-- **Theorem 1, the potential.** For smooth `θ` the equation `Δφ = θ - ⟨θ⟩` has a smooth solution, unique
up to an additive constant, and `S` is the conformal Killing operator applied to the gradient of `φ`. -/
theorem theorem_1_potential {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) :
    ∃ φ : X → ℝ, g.IsPotential θ φ ∧
      (∀ φ' : X → ℝ, g.IsPotential θ φ' → ∃ c : ℝ, ∀ x, φ' x = φ x + c) ∧
      ∃ V : VecField X, (∀ (x : X) (v : TangentSpace (𝓡 3) x),
          g.inner x (V.vec x) v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x v) ∧
        ∀ x, g.shearPotential φ x (here x) = g.conformalKilling V x (here x) := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_potential_aux hG (Smooth.of_contMDiff hθ)

/-- **Theorem 1 (1).** For `Var(θ) > 0` one has `K ≤ 2/3`, that is `d ≥ 0`, with equality if and only if `S = 0`, that
is, `Dφ` is a non-trivial conformal gradient field, `D²φ = ⅓ (Δφ) g`. -/
theorem theorem_1_1 {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) :
    g.alignment θ φ ≤ 2 / 3 ∧ 0 ≤ g.gap θ φ ∧
    (g.alignment θ φ = 2 / 3 ↔ ∀ x, g.shearPotential φ x (here x) = 0) ∧
    (g.alignment θ φ = 2 / 3 ↔
      (∃ x i, g.gradient φ x i ≠ 0) ∧
        ∀ x, g.hessian φ x (here x) = (1 / 3 * g.laplacian φ x) • g.coeff x (here x)) := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_1_aux hG (Smooth.of_contMDiff hθ) hvar hφ

/-- **Theorem 1 (1), the eigenfunction case.** If `Var(θ) > 0`, `K = 2/3` and `-Δφ = λφ`, then
`(Σ, g)` is a round 3-sphere, and `λ = 3/r²` is its eigenvalue with `ℓ = 1`. -/
theorem theorem_1_1_obata {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ) (heq : g.alignment θ φ = 2 / 3) {l : ℝ}
    (heig : ∀ x, -g.laplacian φ x = l * φ x) :
    ∃ r : ℝ, g.IsRoundSphere r ∧ l = 3 / r ^ 2 := by
  have := secondCountable_of_compact X
  have hl : 0 < l := by
    apply transfer g
    intro _ _ _ _ _ _ G hG
    exact eigenvalue_pos hG hvar hφ heig
  have hc : (√(l / 3)) ^ 2 = l / 3 := Real.sq_sqrt (by positivity)
  have hc0 : 0 < √(l / 3) := Real.sqrt_pos.mpr (by positivity)
  have hH := ((theorem_1_1 g hθ hvar hφ).2.2.2.mp heq).2
  refine ⟨1 / √(l / 3), obata1962 X g φ _ hc0 hφ.1 ?_ fun x ↦ ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := (variance_pos_iff g hθ).mp hvar
    refine ⟨x, y, fun h ↦ hxy ?_⟩
    have hx := hφ.2 x
    have hy := hφ.2 y
    have ex := heig x
    have ey := heig y
    rw [h] at ex
    linarith
  · rw [hH x, hc]
    congr 1
    have := heig x
    linarith
  · rw [div_pow, one_pow, hc]
    field_simp

/-- **Theorem 1 (2), no solution when `S = 0`.** If `Var(θ) > 0` and the momentum constraint has a smooth
symmetric trace-free solution, then `K < 2/3`, that is `d > 0`, and `S` is not zero. -/
theorem theorem_1_2_strict {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) {σ : SymTensor X} (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) :
    g.alignment θ φ < 2 / 3 ∧ 0 < g.gap θ φ ∧ ∃ x, g.shearPotential φ x (here x) ≠ 0 := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_2_strict_aux hG (Smooth.of_contMDiff hθ) hvar hφ htr hmom

/-- **Theorem 1 (2).** Let `Var(θ) > 0`, and let `σ` be a smooth symmetric trace-free solution of the momentum
constraint with a York decomposition `σ = σL + σT`. Then `K < 2/3`, the two parts are orthogonal in `L²`, the backreaction
satisfies the exact remainder identity, and the inequalities follow, with both cases of equality. -/
theorem theorem_1_2 {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) {σ σL σT : SymTensor X} (htr : g.TraceFree σ)
    (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.alignment θ φ < 2 / 3 ∧ 0 < g.gap θ φ ∧
    g.mean (g.pairing σL.comp σT.comp) = 0 ∧
    g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) -
      g.mean (g.normSq fun x y ↦ σL.comp x y - (1 / (2 * g.gap θ φ)) • g.shearPotential φ x y) ∧
    2 / 3 * (g.variance θ / (1 - 3 / 2 * g.alignment θ φ)) ≤ g.mean (g.normSq σL.comp) ∧
    g.backreaction θ σ ≤ g.ceiling θ φ - g.mean (g.normSq σT.comp) ∧
    g.ceiling θ φ - g.mean (g.normSq σT.comp) ≤ g.ceiling θ φ ∧
    (g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) ↔
      ∀ x, σL.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
    (g.backreaction θ σ = g.ceiling θ φ ↔
      (∀ x, σL.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
        ∀ x, σT.comp x (here x) = 0) := by
  have hstrict := theorem_1_2_strict g hθ hvar hφ htr hmom
  refine ⟨hstrict.1, hstrict.2.1, ?_⟩
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_2_aux hG (Smooth.of_contMDiff hθ) hvar hφ htr hmom hY

/-- **Theorem 1 (2), the last sentence.** Let `Var(θ) > 0`. Whenever `d > 0`, the tensor field `S/(2d)` is smooth,
symmetric, trace-free and of the form `LW`, and it solves the momentum constraint if and only if `div S = (4/3) d Dθ`. No
solution of the constraint is assumed. -/
theorem theorem_1_2_shear {θ φ : X → ℝ} (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ)
    (hd : 0 < g.gap θ φ) :
    ∃ σ : SymTensor X,
      (∀ x, σ.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
      g.TraceFree σ ∧ (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      (g.MomentumConstraint θ σ ↔ ∀ x i, g.divergence (g.shearPotential φ) x i =
        4 / 3 * g.gap θ φ * partialCoord i (inChart θ x) (here x)) := by
  have := secondCountable_of_compact X
  have _ := hvar
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_2_shear_aux hG hφ hd

/-- **Theorem 1 (3).** If the smooth function `θ` has `Var(θ) = 0`, then `Q = -⟨|σ|²⟩ ≤ 0`. -/
theorem theorem_1_3 {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : g.variance θ = 0)
    (σ : SymTensor X) :
    g.backreaction θ σ = -g.mean (g.normSq σ.comp) ∧ -g.mean (g.normSq σ.comp) ≤ 0 := by
  have := secondCountable_of_compact X
  have _ := hθ
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_3_aux hG hvar σ

/-- **York decomposition (York 1973), used in Theorems 1 and 2.** Every smooth symmetric trace-free tensor
field on a closed 3-manifold has a York decomposition, and its two parts are unique. -/
theorem york_decomposition {σ : SymTensor X} (htr : g.TraceFree σ) :
    (∃ σL σT : SymTensor X, g.IsYork σ σL σT) ∧
    ∀ σL σT σL' σT' : SymTensor X, g.IsYork σ σL σT → g.IsYork σ σL' σT' →
      ∀ x, σL.comp x (here x) = σL'.comp x (here x) ∧ σT.comp x (here x) = σT'.comp x (here x) := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact york_decomposition_aux hG htr

/-- The hypotheses of Theorem 1 (2) can be met on every closed Riemannian 3-manifold. -/
theorem theorem_1_2_hypotheses : ∃ (θ φ : X → ℝ) (σ σL σT : SymTensor X),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ 0 < g.variance θ ∧ g.IsPotential θ φ ∧ g.TraceFree σ ∧
      g.MomentumConstraint θ σ ∧ g.IsYork σ σL σT := by
  have := secondCountable_of_compact X
  apply transfer g
  intro _ _ _ _ _ _ G hG
  exact theorem_1_2_hypotheses_aux hG

end Closed

/-- **Theorem 1 (1), the warped spheres.** Let `t` be the last coordinate on `S³` and `γ = u(t)² g₀` with
`u > 0` smooth and `g₀` the unit round metric. With `dr = u dt / √(1 - t²)` and `h = u √(1 - t²)` this is
`γ = dr² + h(r)² g_{S²}`, and `φ = F(t)` with `F' = u²` is the function with `φ'(r) = h(r)`. Then `S = 0` and
`K = 2/3`. -/
theorem theorem_1_1_warped {u F : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < u t) (hF : ∀ t, HasDerivAt F (u t ^ 2) t) (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      u ((p : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) :
    let φ : Sphere3 → ℝ := fun p ↦ F ((p : EuclideanSpace ℝ (Fin 4)) 3)
    let θ : Sphere3 → ℝ := g.laplacian φ
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ g.IsPotential θ φ ∧ 0 < g.variance θ ∧
      (∀ p, g.shearPotential φ p (here p) = 0) ∧ g.alignment θ φ = 2 / 3 := by
  intro φ θ
  have hS : ∀ p, g.shearPotential φ p (here p) = 0 := shear_warped hu hpos hF g hg
  have hFs : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t ↦ (hF t).differentiableAt, by rw [funext fun t ↦ (hF t).deriv]; exact hu.pow 2⟩
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun q : Sphere3 ↦ (q : EuclideanSpace ℝ (Fin 4))) := contMDiff_coe_sphere
    have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) ↦ F (v 3) :=
      hFs.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    exact h2.contMDiff.comp h1
  have hne : ∃ p q, φ p ≠ φ q := by
    let north : Sphere3 := ⟨EuclideanSpace.single 3 1, by simp⟩
    let south : Sphere3 := ⟨EuclideanSpace.single 3 (-1), by simp⟩
    refine ⟨north, south, ?_⟩
    have hmono : StrictMonoOn F (Icc (-1) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hFs.continuous.continuousOn fun t ht ↦ ?_
      rw [(hF t).deriv]
      exact pow_pos (hpos t (interior_subset ht)) 2
    have h1 : φ north = F 1 := by simp [φ, north]
    have h2 : φ south = F (-1) := by simp [φ, south]
    rw [h1, h2]
    exact (hmono (by simp) (by simp) (by norm_num)).ne'
  have := secondCountable_of_compact Sphere3
  have : ConnectedSpace Sphere3 := by
    refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have key : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g.laplacian φ) ∧ g.IsPotential (g.laplacian φ) φ ∧
      0 < g.variance (g.laplacian φ) ∧ g.alignment (g.laplacian φ) φ = 2 / 3 := by
    apply transfer g
    intro _ _ _ _ _ _ G hG
    exact of_shear_zero_aux hG (Smooth.of_contMDiff hφ) hne hS
  exact ⟨key.1, key.2.1, key.2.2.1, hS, key.2.2.2⟩

/-- **Theorem 1 (1), not all of them are round.** The metric with `u(t)² = (2 + t)²` for `|t| ≤ 1` exists and
is not isometric to a round sphere of any radius. -/
theorem theorem_1_1_nonround : ∃ g : Metric3 Sphere3,
    (∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      (2 + (p : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 *
        inner ℝ (sphereInclusion p v) (sphereInclusion p w)) ∧
    ∀ r : ℝ, ¬ g.IsRoundSphere r := by
  obtain ⟨g, hg⟩ := exists_warped (u := fun t ↦ 2 + t) (contDiff_const.add contDiff_id)
    fun t ht ↦ by have := ht.1; linarith
  exact ⟨g, hg, not_round g hg⟩

end CosmicBackreaction

end
