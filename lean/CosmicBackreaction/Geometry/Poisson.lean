-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Bochner
public import OAI.Yamabe.Elliptic.CovariantDerivative
public import OAI.Yamabe.Elliptic.FirstOrderBasic
public import OAI.Yamabe.Elliptic.Adjoint
public import OAI.Yamabe.Elliptic.FredholmTheory
public import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The Poisson equation on a closed connected manifold of dimension at most 4
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds OAI.Yamabe.Elliptic OAI.Yamabe.Sobolev Set Filter MeasureTheory
open scoped OAI.Yamabe.NormedInstances Topology
set_option maxSynthPendingDepth 8

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Unparameterized X] [RegularModel X ⊤] {g : Riemannian X}

theorem inner_mul (a b : ℝ) : inner ℝ a b = a * b := by simp [mul_comm]

omit [FiniteDimensional ℝ E] in
/-- A smooth function with vanishing differential is locally constant. -/
theorem isLocallyConstant_of_diff [Boundaryless X] {φ : X → ℝ} (hφ : Smooth ⊤ φ)
    (h : ∀ x, diff φ x = 0) : IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (show leafTarget x ∈ 𝓝 (coord x x) from Boundaryless.inside x)
  have hs (z) (hz : z ∈ Metric.ball (coord x x) r) : SmoothAt 1 (inverseCoord x) z :=
    (smoothOn_inverseCoord x z (hB hz)).smoothAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hB)
  have hc (z) (hz : z ∈ Metric.ball (coord x x) r) : SmoothAt 1 (φ ∘ inverseCoord x) z :=
    ((hφ _).of_le le_top).comp (hs z hz)
  have hconst {a b : E} (ha : a ∈ Metric.ball (coord x x) r) (hb : b ∈ Metric.ball (coord x x) r) :
      (φ ∘ inverseCoord x) a = (φ ∘ inverseCoord x) b :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := φ ∘ inverseCoord x)
    (convex_ball (coord x x) r).isPreconnected
    (fun z hz => ((hc z hz).contDiffAt.differentiableAt (by simp)).differentiableWithinAt)
    (fun z hz => by
      rw [← diff_selfModel, diff_comp ((hφ _).of_le le_top) (hs z hz), h, ContinuousLinearMap.zero_comp]
      rfl) ha hb
  filter_upwards [(continuousAt_coord (mem_chartSource x)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
    chartSource_mem x] with y hy hys
  have := hconst hy (Metric.mem_ball_self hr)
  simpa only [Function.comp_apply, inverseCoord_coord_plain hys, inverseCoord_coord_self] using this

/-- The differential of functions, as an operator of the library. -/
abbrev dOp (X : Type) {E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : (X → ℝ) → X → E →L[ℝ] ℝ :=
  (1 : VectorBundle X ℝ).covariantDerivative 0

omit [FiniteDimensional ℝ E] [Unparameterized X] [RegularModel X ⊤] in
theorem dOp_eq (u : X → ℝ) : dOp X u = diff u :=
  funext fun _ => Bundle.one_covariantDerivativeWithin_zero_conn

omit [Unparameterized X] in
/-- `-div` is the formal adjoint of `d`. -/
theorem adjoint_d (hg : g.SmoothMetric ⊤) :
    Adjoint g (1 : VectorBundle X ℝ) (tangentBundle X).dual (fun _ => Gram.std ℝ) (fun x => (g x).dual)
      (dOp X) (fun _ ξ v => ξ.smulRight v)
      (-(covariantDivergence g)) (-(fun x ξ α => α ((g x).inverse ξ))) where
  hg := hg
  hP := Bundle.regular_one
  hQ := (regular_tangentBundle X).hom Bundle.regular_one
  hh _ := Bundle.smoothFiberMetricWithin_const (.std ℝ)
  hk x := (hg x).dual
  op := firstOrder_covD Bundle.regular_one
    fun _ => Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero
  op' := (firstOrder_codiv Bundle.regular_one
    (fun _ => Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) hg).negative
  green {x u α} hu hα := by
    have hu' : SmoothAt 1 u x := Bundle.smoothSectionWithin_one.mp hu
    have hflux : flux (fun x => (g x).dual) (fun _ ξ v => ξ.smulRight v) u α =
        fun y => (g y).inverse ((u • α) y) := by
      funext y
      refine flux_eq fun ξ => ?_
      rw [(hg.isGram y).dual.symm, (hg.isGram y).dual_apply]
      simp [mul_comm]
    have hprod := Bundle.covariantDivergenceWithin_smul (P := (1 : VectorBundle X ℝ)) (g := g) (A := 0)
      (f := u) (α := α) uniqueDiffOnLeaves_univ (mem_univ x) Bundle.regularWithin_one (hg.isGram x) hu' hα
    have hsharp := divergenceWithin_sharp (g := g) (α := u • α) uniqueDiffOnLeaves_univ (mem_univ x)
      ((hg x).of_le le_top) (Bundle.SmoothSectionWithin.smul hu' hα)
    rw [hflux, show divergence g (fun y => (g y).inverse ((u • α) y)) x = _ from hsharp,
      show covariantDivergenceWithin g (u • α) univ x = _ from hprod, dOp_eq, (hg.isGram x).dual_apply]
    change α x (gradient g u x) - inner ℝ (u x) (-(covariantDivergence g α x)) =
      u x • covariantDivergence g α x + α x (gradient g u x)
    rw [inner_neg_right, smul_eq_mul, inner_mul]
    ring

variable [DimensionLEFour E] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X] [Boundaryless X]

/-- **Poisson equation:** on a closed connected Riemannian manifold of dimension at most 4,
`Δφ = f` has a smooth solution for every smooth `f` with `∫ f = 0`. -/
theorem exists_poisson [ConnectedSpace X] (hg : g.SmoothMetric ⊤) {f : X → ℝ} (hf : Smooth ⊤ f)
    (h0 : ∫ x, f x ∂g.volumeMeasure = 0) :
    ∃ φ : X → ℝ, Smooth ⊤ φ ∧ laplacian g φ = f := by
  have hA := adjoint_d (X := X) hg
  have hinj : ∀ (x : X) (ξ : E →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Injective ((fun _ ξ v => ξ.smulRight v : X → (E →L[ℝ] ℝ) → ℝ → E →L[ℝ] ℝ) x ξ) := by
    intro x ξ hξ a b hab
    obtain ⟨e, he⟩ := DFunLike.ne_iff.mp hξ
    have := DFunLike.congr_fun hab e
    simpa [show ξ e ≠ 0 from he] using this
  have hD (u : X → ℝ) : (-(covariantDivergence g)) (dOp X u) = -laplacian g u := by
    rw [dOp_eq, Pi.neg_apply]
    exact congrArg Neg.neg (laplacianWithin_eq_covariantDivergenceWithin (g := g) (f := u) (s := univ)).symm
  have hF : (1 : VectorBundle X ℝ).SmoothSection ⊤ (-f) := fun x =>
    (Bundle.smoothSectionWithin_one.mpr (hf x)).neg
  have : HighOrder 16 := ⟨le_rfl⟩
  have hs : (1 : VectorBundle X ℝ).SobolevSection 16 (-f) := hF.sob Bundle.regular_one
  let F := (1 : VectorBundle X ℝ).toSobolev 16 (-f)
  have hFv : F.val = -f := Bundle.val_toSobolev hs
  have hr : F ∈ (sobolevLaplacian 16 (1 : VectorBundle X ℝ) (tangentBundle X).dual (dOp X)
      (-(covariantDivergence g)) 0).range := by
    refine (hA.lap_mem_range hinj).mpr fun v hv hv0 => ?_
    rw [zero_smul, add_zero] at hv0
    have hDv : (tangentBundle X).dual.SmoothSection ⊤ (dOp X v) := fun x => hA.op.smooth (hv x)
    have hzero : l2Pairing g (fun x => (g x).dual) (dOp X v) (dOp X v) = 0 := by
      rw [hA.l2Pairing_eq (fun x => (hv x).of_le le_top) (fun x => (hDv x).of_le le_top), hv0,
        l2Pairing_zero_right]
    have hd : dOp X v = 0 := by
      by_contra hne
      exact (l2Pairing_self_pos hg hA.hQ hA.hk (fun x => (hDv x).of_le le_top) hne).ne' hzero
    have hlc := isLocallyConstant_of_diff (φ := v) (fun x => Bundle.smoothSectionWithin_one.mp (hv x))
      (fun x => by rw [← dOp_eq, hd]; rfl)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hvc (x : X) : v x = v x₀ := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
    rw [l2Pairing, show (⇑F : X → ℝ) = -f from hFv]
    simp_rw [hvc]
    change ∫ x, inner ℝ (-f x) (v x₀) ∂g.volumeMeasure = 0
    simp_rw [inner_mul]
    rw [integral_mul_const, integral_neg, h0]
    simp
  obtain ⟨u, hu⟩ := hr
  have hval := hA.sobolevLaplacian_val (m := 16) 0 u
  change sobolevLaplacian 16 (1 : VectorBundle X ℝ) (tangentBundle X).dual (dOp X)
    (-(covariantDivergence g)) 0 u = F at hu
  rw [hu, hFv] at hval
  have hsm : (1 : VectorBundle X ℝ).SmoothSection ⊤ u.val :=
    hA.lap_smooth hinj (t := 0)
      (Bundle.SobolevSection.smoothSection u.property Bundle.regular_one (k := 2) (by decide))
      (by rw [← hval]; exact hF)
  refine ⟨u.val, fun x => Bundle.smoothSectionWithin_one.mp (hsm x), ?_⟩
  rw [zero_smul, add_zero, hD] at hval
  exact (neg_injective hval).symm

end CosmicBackreaction

end
