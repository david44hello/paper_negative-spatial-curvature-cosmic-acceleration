-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.ScalarBridge
public import CosmicBackreaction.Geometry.Transfer
public import CosmicBackreaction.Geometry.TensorCalculus

@[expose] public section

/-!
# Transfer of tensor and vector fields, divergence and conformal Killing operator in charts
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

open OAI.Yamabe.Conformal (localInverse_chart localInverse_chart_symm)
open Tensorbridge

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  {g : Metric3 X} {G : Riemannian X}

namespace Tensorbridge

/-- The metric of Mathlib and the one of the library are the same field of bilinear forms. -/
theorem metric_agreement (hg : Agreement3 g G) : TangentAgreement (X := X) g.inner G :=
  agrees_iff.mp fun _ _ hy ↦ hg.coefficients hy

/-- The derivative of a function in the two models. -/
theorem mfderiv_function {φ : X → ℝ} (hφ : Smooth ⊤ φ) (x : X) (v : Coord3) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (tangentEquiv x v) = diff φ x v := by
  have hx := mem_chart_source Coord3 x
  have md := ((hφ x).contMDiffAt (𝓡 3) 𝓘(ℝ, ℝ)).mdifferentiableAt (by simp)
  have h1 : SmoothAt 1 φ ((chartAt Coord3 x).symm (chartAt Coord3 x x)) := (hφ _).of_le le_top
  have key := diff_comp (f := (chartAt Coord3 x).symm) (x := chartAt Coord3 x x) h1
    ((localInverse_chart_symm ((chartAt Coord3 x).map_source hx)).smoothAt.of_le le_top)
  rw [(chartAt Coord3 x).left_inv hx] at key
  have h2 : diff φ x v = (diff φ x ∘L diff (chartAt Coord3 x).symm (chartAt Coord3 x x)) (tangentEquiv x v) :=
    congrArg (diff φ x) ((tangentEquiv x).symm_apply_apply v).symm
  rw [h2, ← key, diff_selfModel, md.mfderiv]
  simp [writtenInExtChartAt]
  rfl

/-- The derivative of the inverse chart is invertible near each point of the target. -/
theorem eventually_invertible {x : X} {y : Coord3} (hy : y ∈ (chartAt Coord3 x).target) :
    ∀ᶠ z in 𝓝 y, (diff (chartAt Coord3 x).symm z).IsInvertible :=
  ((chartAt Coord3 x).open_target.eventually_mem hy).mono fun _ hz ↦
    Agreement3.invertible_inverseChartDifferential hz

omit [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X] in
/-- The conformal Killing operator is natural for local isometries. -/
theorem killing_pull (hG : G.SmoothMetric ⊤) {ψ : Coord3 → X} {y : Coord3} (hψ : SmoothAt ⊤ ψ y)
    (hi : (diff ψ y).IsInvertible) {w : X → Coord3} (hw : (tangentBundle X).SmoothSection ⊤ w)
    {w' : Coord3 → Coord3} (hw' : SmoothAt 1 w' y) (h : ∀ᶠ z in 𝓝 y, diff ψ z (w' z) = w (ψ z)) :
    killingField (G.pull ψ) w' y = (killingField G w (ψ y)).pull (diff ψ y) := by
  have hc := covField_pull hG hψ hi hw hw' h
  have ht : LinearMap.trace ℝ Coord3 (covField G w (ψ y)).toLinearMap =
      LinearMap.trace ℝ Coord3 (covField (G.pull ψ) w' y).toLinearMap := by
    obtain ⟨L, hL⟩ := hi
    rw [← LinearMap.trace_conj' (covField (G.pull ψ) w' y).toLinearMap L.toLinearEquiv]
    congr 1
    ext1 v
    have h1 := hc (L.symm v)
    rw [← hL] at h1
    exact ((h1.trans (congrArg (covField G w (ψ y)) (L.apply_symm_apply v)))).symm
  ext u v
  have h1 := hc u
  have h2 := hc v
  change G (ψ y) (diff ψ y (covField (G.pull ψ) w' y u)) (diff ψ y v) +
      G (ψ y) (diff ψ y (covField (G.pull ψ) w' y v)) (diff ψ y u) -
      (2 / 3 * LinearMap.trace ℝ Coord3 (covField (G.pull ψ) w' y).toLinearMap) *
        G (ψ y) (diff ψ y u) (diff ψ y v) =
    G (ψ y) (covField G w (ψ y) (diff ψ y u)) (diff ψ y v) +
      G (ψ y) (covField G w (ψ y) (diff ψ y v)) (diff ψ y u) -
      (2 / 3 * LinearMap.trace ℝ Coord3 (covField G w (ψ y)).toLinearMap) *
        G (ψ y) (diff ψ y u) (diff ψ y v)
  rw [h1, h2, ht]

end Tensorbridge

/-- Every smooth symmetric tensor field of Mathlib is an intrinsic one. -/
theorem exists_form (σ : SymTensor X) : ∃ τ : X → Gram Coord3, SmoothSym τ ∧ Agrees σ.comp τ := by
  let b : X → Gram Coord3 := σ.form
  let τ : X → Gram Coord3 := fun x ↦ (b x).pull (tangentEquiv x)
  have h : TangentAgreement (X := X) σ.form τ := fun _ _ _ ↦ rfl
  exact ⟨τ, ⟨h.smooth_iff.mp σ.smooth, fun x u v ↦ σ.symm x _ _⟩, agrees_iff.mpr h⟩

/-- Every intrinsic smooth symmetric field comes from a tensor field of Mathlib. -/
theorem exists_symTensor {τ : X → Gram Coord3} (hτ : SmoothSym τ) : ∃ σ : SymTensor X, Agrees σ.comp τ := by
  let b : X → Gram Coord3 := fun x ↦ (τ x).pull (tangentEquiv x).symm
  let q : ∀ x : X, TangentBilinear x := b
  have h : TangentAgreement q τ := by
    intro x u v
    change τ x ((tangentEquiv x).symm (tangentEquiv x u)) ((tangentEquiv x).symm (tangentEquiv x v)) = _
    rw [(tangentEquiv x).symm_apply_apply, (tangentEquiv x).symm_apply_apply]
  let σ : SymTensor X :=
    { form := q
      symm := fun x _ _ ↦ hτ.symm x _ _
      smooth := h.smooth_iff.mpr hτ.smooth }
  exact ⟨σ, agrees_iff.mpr h⟩

/-- Every smooth vector field of Mathlib is an intrinsic one. -/
theorem exists_field (W : VecField X) :
    ∃ w : X → Coord3, (tangentBundle X).SmoothSection ⊤ w ∧ VecAgrees W w := by
  let w : X → Coord3 := fun x ↦ (tangentEquiv x).symm (W.vec x)
  have h (x : X) : W.vec x = tangentEquiv x (w x) := ((tangentEquiv x).apply_symm_apply _).symm
  exact ⟨w, (smooth_vector_iff h).mp W.smooth, vecAgrees_iff.mpr h⟩

/-- Every intrinsic smooth vector field comes from a vector field of Mathlib. -/
theorem exists_vecField {w : X → Coord3} (hw : (tangentBundle X).SmoothSection ⊤ w) :
    ∃ W : VecField X, VecAgrees W w := by
  let W : VecField X :=
    { vec := fun x ↦ tangentEquiv x (w x)
      smooth := (smooth_vector_iff fun _ ↦ rfl).mpr hw }
  exact ⟨W, vecAgrees_iff.mpr fun _ ↦ rfl⟩

/-- A vector field of Mathlib that agrees with the intrinsic gradient is the gradient for `g`. -/
theorem inner_gradient (hg : Agreement3 g G) {φ : X → ℝ} (hφ : Smooth ⊤ φ) {V : VecField X}
    (hV : VecAgrees V (gradient G φ)) (x : X) (v : TangentSpace (𝓡 3) x) :
    g.inner x (V.vec x) v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x v := by
  obtain ⟨v, rfl⟩ := (tangentEquiv x).surjective v
  rw [vecAgrees_iff.mp hV x, mfderiv_function hφ]
  refine (metric_agreement hg x _ _).trans ?_
  exact DFunLike.congr_fun ((hg.smooth.isGram x).apply_inverse (diff φ x)) v

/-- The divergence in a chart is the intrinsic divergence. -/
theorem divergence_eq (hg : Agreement3 g G) {T : Components X} {τ : X → Gram Coord3} (hτ : SmoothSym τ)
    (h : Agrees T τ) (x : X) (i : Fin 3) :
    g.divergence T x i = divTensor G τ x (diff (chartAt Coord3 x).symm (here x) (e i)) := by
  have hx := mem_chart_source Coord3 x
  have hy : here x ∈ (chartAt Coord3 x).target := (chartAt Coord3 x).map_source hx
  have hψ := (localInverse_chart_symm hy).smoothAt
  have h1 := divTensor_pull hg.smooth hψ (eventually_invertible hy) hτ.smooth (e i)
  rw [show (chartAt Coord3 x).symm (here x) = x from (chartAt Coord3 x).left_inv hx] at h1
  rw [h1]
  exact divergence_in_coordinates (hg.local_agreement hy) ((smooth_pullForm hψ hτ.smooth).of_le le_top)
    (fun z u v ↦ hτ.symm _ _ _) (((chartAt Coord3 x).open_target.eventually_mem hy).mono fun z hz ↦ h x z hz) i

/-- The conformal Killing operator in a chart is the intrinsic one. -/
theorem agrees_killing (hg : Agreement3 g G) {W : VecField X} {w : X → Coord3}
    (hw : (tangentBundle X).SmoothSection ⊤ w) (h : VecAgrees W w) :
    Agrees (g.conformalKilling W) (killingField G w) := by
  intro x y hy
  have hψ := (localInverse_chart_symm hy).smoothAt
  let w' : Coord3 → Coord3 := fun z ↦
    diff (chartAt Coord3 x) ((chartAt Coord3 x).symm z) (w ((chartAt Coord3 x).symm z))
  have hw' : SmoothAt 1 w' y :=
    (((smoothAt_coords_iff ((chartAt Coord3 x).map_target hy)).mpr (hw _)).comp hψ).of_le le_top
  have hmem := (chartAt Coord3 x).open_target.eventually_mem hy
  have h1 : ∀ᶠ z in 𝓝 y, diff (chartAt Coord3 x).symm z (w' z) = w ((chartAt Coord3 x).symm z) :=
    hmem.mono fun z hz ↦ diff_symm_chart_apply hz _
  have h2 : ∀ᶠ z in 𝓝 y, ∀ k, W.comp x k z = coordProjection k (w' z) := by
    filter_upwards [hmem] with z hz k
    refine congrArg (coordProjection k) ((mfderiv_chart ((chartAt Coord3 x).map_target hz) _).trans ?_)
    rw [vecAgrees_iff.mp h]
    exact congrArg _ ((tangentEquiv _).symm_apply_apply _)
  rw [← killing_pull hg.smooth hψ (Agreement3.invertible_inverseChartDifferential hy) hw hw' h1]
  ext i j
  exact killing_in_coordinates (hg.local_agreement hy) hw' h2 i j

end CosmicBackreaction

end
