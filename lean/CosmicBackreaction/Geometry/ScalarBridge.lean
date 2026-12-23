-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Objects
public import CosmicBackreaction.Geometry.TensorCalculus
public import OAI.Yamabe.Manifolds.LaplacianPullback
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-!
# Chart formulas for functions: Hessian, trace, Laplacian, gradient, Ricci curvature
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  {g : Metric3 X} {G : Riemannian X}

private theorem scalarbridge_matrix3_injective : Function.Injective matrix3 := by
  intro b b' hb
  have hc (i j : Fin 3) : b (e i) (e j) = b' (e i) (e j) :=
    congrArg (fun M : Mat3 => M i j) hb
  have hv (u : Coord3) (j : Fin 3) : b u (e j) = b' u (e j) := by
    change b.flip (e j) u = b'.flip (e j) u
    rw [apply_sum_coords (b.flip (e j)) u,
      apply_sum_coords (b'.flip (e j)) u]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun r : ℝ => coordProjection i u * r) (hc i j)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [apply_sum_coords (b u) v, apply_sum_coords (b' u) v]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun r : ℝ => coordProjection j v * r) (hv u j)

/-- The point `x` lies in the target of its own chart. -/
theorem here_mem_target (x : X) : here x ∈ (chartAt Coord3 x).target := by
  exact (chartAt Coord3 x).map_source (mem_chart_source Coord3 x)

/-- The chart derivative at the centre is invertible. -/
theorem invertible_here (x : X) : (diff (chartAt Coord3 x).symm (here x)).IsInvertible := by
  exact Agreement3.invertible_inverseChartDifferential (here_mem_target x)

theorem agrees_coeff (h : Agreement3 g G) : Agrees g.coeff G := by
  intro x y hy
  simpa only [Riemannian.pull, Riemannian.pullWithin] using
    (h.coefficients (x := x) hy)

theorem Agrees.add {T T' : Components X} {τ τ' : X → Gram Coord3} (h : Agrees T τ) (h' : Agrees T' τ') :
    Agrees (fun x y ↦ T x y + T' x y) (fun x ↦ τ x + τ' x) := by
  intro x y hy
  change T x y + T' x y = _
  rw [h x y hy, h' x y hy]
  ext i j
  rfl

theorem Agrees.sub {T T' : Components X} {τ τ' : X → Gram Coord3} (h : Agrees T τ) (h' : Agrees T' τ') :
    Agrees (fun x y ↦ T x y - T' x y) (fun x ↦ τ x - τ' x) := by
  intro x y hy
  change T x y - T' x y = _
  rw [h x y hy, h' x y hy]
  ext i j
  rfl

theorem Agrees.smul {T : Components X} {τ : X → Gram Coord3} (c : ℝ) (h : Agrees T τ) :
    Agrees (fun x y ↦ c • T x y) (fun x ↦ c • τ x) := by
  intro x y hy
  change c • T x y = _
  rw [h x y hy]
  ext i j
  rfl

/-- Equality of components at the centre of the chart is equality of the forms. -/
theorem Agrees.eq_iff {T T' : Components X} {τ τ' : X → Gram Coord3} (h : Agrees T τ) (h' : Agrees T' τ')
    (x : X) : T x (here x) = T' x (here x) ↔ τ x = τ' x := by
  have hx : (chartAt Coord3 x).symm (here x) = x :=
    (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)
  have hT := h x (here x) (here_mem_target x)
  have hT' := h' x (here x) (here_mem_target x)
  simp only [hx] at hT hT'
  rw [hT, hT']
  constructor
  · intro hm
    have hp := scalarbridge_matrix3_injective hm
    have hs : Function.Surjective (diff (chartAt Coord3 x).symm (here x)) := by
      exact
        ((OAI.Yamabe.Conformal.localInverse_chart_symm
          (here_mem_target x)).of_le
            (show (1 : ℕ∞) ≤ ⊤ from le_top)).diff_bijective.2
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u', rfl⟩ := hs u
    obtain ⟨v', rfl⟩ := hs v
    exact congrArg (fun b : Gram Coord3 => b u' v') hp
  · intro hτ
    rw [hτ]

theorem Agrees.eq_zero_iff {T : Components X} {τ : X → Gram Coord3} (h : Agrees T τ) (x : X) :
    T x (here x) = 0 ↔ τ x = 0 := by
  have hz : Agrees (0 : Components X) (0 : X → Gram Coord3) := by
    intro z y hy
    ext i j
    rfl
  exact Agrees.eq_iff h hz x

/-- The trace in a chart is the metric trace. -/
theorem Agrees.trace (hg : Agreement3 g G) {T : Components X} {τ : X → Gram Coord3} (h : Agrees T τ)
    {x : X} {y : Coord3} (hy : y ∈ (chartAt Coord3 x).target) :
    g.trace T x y = Gram.trace (G ((chartAt Coord3 x).symm y)) (τ ((chartAt Coord3 x).symm y)) := by
  let ψ : Coord3 → X := (chartAt Coord3 x).symm
  let A : Coord3 →L[ℝ] Coord3 := diff ψ y
  let b : Gram Coord3 := (G (ψ y)).pull A
  let q : Gram Coord3 := (τ (ψ y)).pull A
  have hIso : IsGramIso b (G (ψ y)) A := by
    exact Riemannian.pullWithin_iso
      (h := G) (f := ψ) (s := univ) (x := y)
      (Agreement3.invertible_inverseChartDifferential hy)
  have hb : IsGram b :=
    hIso.isGram_of_target (hg.smooth.isGram (ψ y))
  have hc : g.coeff x y = matrix3 b := by
    simpa only [Riemannian.pull, Riemannian.pullWithin] using
      (hg.coefficients (x := x) hy)
  have hT : T x y = matrix3 q := h x y hy
  calc
    g.trace T x y =
        ∑ i, ∑ j, (matrix3 b)⁻¹ i j * q (e i) (e j) := by
      unfold Metric3.trace
      rw [hc, hT]
      rfl
    _ = Gram.trace b q := by
      rw [Gram.trace_of_sum b (l := coordProjection) sum_coords q]
      apply Finset.sum_congr rfl
      intro i hi
      rw [apply_sum_coords (q (e i)) (b.inverse (coordProjection i))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [inverse_matrix3_apply hb i j]
    _ = Gram.trace (G (ψ y)) (τ (ψ y)) := by
      have ht := hIso.trace_map hb
        (fun u => (show τ (ψ y) (A u) (A u) = q u u from rfl))
      exact ht.symm

/-- The dual metric evaluates a functional on the vector obtained by raising
the index of the other functional. -/
private theorem scalarbridge_dual_apply {b : Gram Coord3} (hb : IsGram b)
    (l m : Coord3 →L[ℝ] ℝ) :
    b.dual l m = l (b.inverse m) := by
  rw [hb.dual.symm, hb.dual_apply]

/-- In coordinates, the dual metric is contraction with the inverse metric
matrix. -/
private theorem scalarbridge_dual_coordinates {b : Gram Coord3} (hb : IsGram b)
    (l m : Coord3 →L[ℝ] ℝ) :
    b.dual l m =
      ∑ i, ∑ j, (matrix3 b)⁻¹ i j * l (e i) * m (e j) := by
  rw [scalarbridge_dual_apply hb, apply_sum_coords l (b.inverse m)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [raise_index hb i (b.inverse m)]
  simp only [hb.apply_inverse, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The inner product on bilinear forms contracts both covariant indices
with the inverse metric. -/
private theorem scalarbridge_hom_coordinates {b : Gram Coord3} (hb : IsGram b)
    (q q' : Gram Coord3) :
    b.hom b.dual q q' =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (matrix3 b)⁻¹ i k * (matrix3 b)⁻¹ j l *
          q (e i) (e j) * q' (e k) (e l) := by
  calc
    b.hom b.dual q q' =
        ∑ i, b.dual (q (e i)) (q' (b.inverse (coordProjection i))) := by
      exact (Gram.hom_apply b b.dual q q').trans
        (Gram.trace_of_sum b (l := coordProjection) sum_coords
          (b.dual.bilinearComp q q'))
    _ = ∑ i, ∑ k,
        (matrix3 b)⁻¹ i k * b.dual (q (e i)) (q' (e k)) := by
      apply Finset.sum_congr rfl
      intro i hi
      change
        (b.dual (q (e i)) ∘L q') (b.inverse (coordProjection i)) = _
      rw [apply_sum_coords (b.dual (q (e i)) ∘L q')
        (b.inverse (coordProjection i))]
      apply Finset.sum_congr rfl
      intro k hk
      exact congrArg
        (fun r : ℝ => r * b.dual (q (e i)) (q' (e k)))
        (inverse_matrix3_apply hb i k).symm
    _ = ∑ i, ∑ k, ∑ j, ∑ l,
        (matrix3 b)⁻¹ i k * (matrix3 b)⁻¹ j l *
          q (e i) (e j) * q' (e k) (e l) := by
      simp_rw [scalarbridge_dual_coordinates hb, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ i, ∑ j, ∑ k, ∑ l,
        (matrix3 b)⁻¹ i k * (matrix3 b)⁻¹ j l *
          q (e i) (e j) * q' (e k) (e l) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

/-- The pairing in a chart is the inner product of the forms. -/
theorem Agrees.pairing (hg : Agreement3 g G) {T T' : Components X} {τ τ' : X → Gram Coord3}
    (h : Agrees T τ) (h' : Agrees T' τ') (x : X) : g.pairing T T' x = formInner G τ τ' x := by
  let A : Coord3 →L[ℝ] Coord3 :=
    diff (chartAt Coord3 x).symm (here x)
  let b : Gram Coord3 := (G x).pull A
  let q : Gram Coord3 := (τ x).pull A
  let q' : Gram Coord3 := (τ' x).pull A
  have hx : (chartAt Coord3 x).symm (here x) = x :=
    (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)
  have hIso : IsGramIso b (G x) A :=
    IsGramIso.of_pull (G x) (invertible_here x)
  have hb : IsGram b :=
    hIso.isGram_of_target (hg.smooth.isGram x)
  have hc : g.coeff x (here x) = matrix3 b := by
    simpa only [hx] using
      (agrees_coeff hg x (here x) (here_mem_target x))
  have hT : T x (here x) = matrix3 q := by
    simpa only [hx] using
      (h x (here x) (here_mem_target x))
  have hT' : T' x (here x) = matrix3 q' := by
    simpa only [hx] using
      (h' x (here x) (here_mem_target x))
  have hdual (u v : Coord3) :
      b.dual (q u) (q' v) =
        (G x).dual (τ x (A u)) (τ' x (A v)) := by
    have hn : (G x).inverse (τ' x (A v)) =
        A (b.inverse (q' v)) := by
      apply hIso.sharp_natural hb
      intro w
      rfl
    rw [scalarbridge_dual_apply hb,
      scalarbridge_dual_apply (hg.smooth.isGram x), hn]
    rfl
  have ht :
      Gram.trace (G x) ((G x).dual.bilinearComp (τ x) (τ' x)) =
        Gram.trace b (b.dual.bilinearComp q q') :=
    hIso.trace_map hb (fun u => (hdual u u).symm)
  have hinner :
      b.hom b.dual q q' = (G x).hom (G x).dual (τ x) (τ' x) := by
    simpa only [Gram.hom_apply] using ht.symm
  calc
    g.pairing T T' x =
        ∑ i, ∑ j, ∑ k, ∑ l,
          (matrix3 b)⁻¹ i k * (matrix3 b)⁻¹ j l *
            q (e i) (e j) * q' (e k) (e l) := by
      unfold Metric3.pairing Metric3.inv
      rw [hc, hT, hT'] <;> rfl
    _ = b.hom b.dual q q' :=
      (scalarbridge_hom_coordinates hb q q').symm
    _ = formInner G τ τ' x := hinner

/-- The Hessian pulls back along an inverse chart as a bilinear form. -/
private theorem scalarbridge_hessian_pull (hg : Agreement3 g G)
    {φ : X → ℝ} (hφ : Smooth ⊤ φ) {x : X} {y : Coord3}
    (hy : y ∈ (chartAt Coord3 x).target) :
    hessian (G.pull (chartAt Coord3 x).symm) (φ ∘ (chartAt Coord3 x).symm) y =
      (show Gram Coord3 from hessian G φ ((chartAt Coord3 x).symm y)).pull
        (diff (chartAt Coord3 x).symm y) := by
  let ψ : Coord3 → X := (chartAt Coord3 x).symm
  have hψ : SmoothWithin 2 ψ univ y := by
    have hψ' : SmoothAt 2 ψ y :=
      (OAI.Yamabe.Conformal.localInverse_chart_symm hy).smoothAt.of_le le_top
    first
    | exact hψ'
    | exact hψ'.smoothWithin
  have hφw : SmoothWithin 2 φ univ (ψ y) := by
    have hφ' : SmoothAt 2 φ (ψ y) := (hφ (ψ y)).of_le le_top
    first
    | exact hφ'
    | exact hφ'.smoothWithin
  have hG : G.SmoothMetricWithin 1 univ (ψ y) :=
    (hg.smooth.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top)).smoothFiberMetricWithin
  have hi : ∀ᶠ z in 𝓝[univ] y,
      IsGramIso ((G.pull ψ) z) (G (ψ z)) (diffWithin ψ univ z) := by
    rw [nhdsWithin_univ]
    filter_upwards [(chartAt Coord3 x).open_target.mem_nhds hy] with z hz
    exact Riemannian.pullWithin_iso
      (h := G) (f := ψ) (s := univ) (x := z)
      (Agreement3.invertible_inverseChartDifferential hz)
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change hessianWithin (G.pull ψ) (φ ∘ ψ) univ y a b =
    hessianWithin G φ univ (ψ y) (diff ψ y a) (diff ψ y b)
  simpa only [Connection.pullWithin_zero, Bundle.pull_one] using
    (Bundle.hessianWithin_pull
      (g := G.pull ψ) (g' := G) (f := ψ)
      (P := (1 : VectorBundle X ℝ)) (A := 0)
      (s := univ) (t := univ) (x := y) (v := φ)
      uniqueDiffOnLeaves_univ (mem_univ y) uniqueDiffOnLeaves_univ
      hψ (Filter.Eventually.of_forall fun z => mem_univ (ψ z))
      hG hi Bundle.regularWithin_one
      (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
      (Bundle.smoothSectionWithin_one.mpr hφw) a b)

/-- In constant coordinate directions the connection correction is the
differential evaluated on the connection coefficient. -/
private theorem scalarbridge_chart_hessian_expansion (hg : Agreement3 g G)
    {φ : X → ℝ} (hφ : Smooth ⊤ φ) {x : X} {y : Coord3}
    (hy : y ∈ (chartAt Coord3 x).target) (i j : Fin 3) :
    hessian (G.pull (chartAt Coord3 x).symm) (inChart φ x) y (e i) (e j) =
      partialCoord i (partialCoord j (inChart φ x)) y -
        diff (inChart φ x) y
          ((G.pull (chartAt Coord3 x).symm).leviCivita y (e i) (e j)) := by
  let H : Riemannian Coord3 := G.pull (chartAt Coord3 x).symm
  let f : Coord3 → ℝ := inChart φ x
  have hψ : SmoothAt 2 (chartAt Coord3 x).symm y :=
    (OAI.Yamabe.Conformal.localInverse_chart_symm hy).smoothAt.of_le le_top
  have hf : SmoothWithin 2 f univ y := ((hφ _).of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)).comp hψ
  have hY : (tangentBundle Coord3).SmoothSectionWithin 1 (fun _ : Coord3 => e j) univ y := by
    rw [tangentBundle_self]; exact smoothWithin_const
  have hconst : (tangentBundle Coord3).covariantDerivativeWithin H.leviCivita
      (fun _ : Coord3 => e j) univ y (e i) = H.leviCivita y (e i) (e j) := by
    refine (Tensorbridge.covField_normed (H := H) (fun _ : Coord3 => e j) (e i)).trans ?_
    rw [show diff (fun _ : Coord3 => e j) y = 0 from diffWithin_const _ _ _]
    simp
  have ht := Bundle.hessianWithin_apply_field
    (P := (1 : VectorBundle Coord3 ℝ)) (g := H) (A := 0)
    (s := univ) (x := y) (v := f) (Y := fun _ : Coord3 => e j)
    uniqueDiffOnLeaves_univ (mem_univ y) Bundle.regularWithin_one
    (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
    (Bundle.smoothSectionWithin_one.mpr hf) hY (e i)
  have hp : partialCoord j f = fun z => diff f z (e j) := by
    funext z
    exact partialCoord_eq j f z
  change hessian H f y (e i) (e j) =
    partialCoord i (partialCoord j f) y - diff f y (H.leviCivita y (e i) (e j))
  rw [hp, partialCoord_eq]
  rw [hconst] at ht
  simp only [Bundle.one_covariantDerivativeWithin_zero_conn] at ht
  exact ht

/-- In constant coordinate frames the Hessian is the second derivative minus
the Christoffel correction. -/
private theorem scalarbridge_chart_hessian_component (hg : Agreement3 g G)
    {φ : X → ℝ} (hφ : Smooth ⊤ φ) {x : X} {y : Coord3}
    (hy : y ∈ (chartAt Coord3 x).target) (i j : Fin 3) :
    hessian (G.pull (chartAt Coord3 x).symm) (inChart φ x) y (e i) (e j) =
      g.hessian φ x y i j := by
  rw [scalarbridge_chart_hessian_expansion hg hφ hy i j]
  change
    partialCoord i (partialCoord j (inChart φ x)) y -
        diff (inChart φ x) y
          ((G.pull (chartAt Coord3 x).symm).leviCivita y (e i) (e j)) =
      partialCoord i (partialCoord j (inChart φ x)) y -
        ∑ k, christoffel (g.coeff x) k i j y *
          partialCoord k (inChart φ x) y
  congr 1
  rw [apply_sum_coords (diff (inChart φ x) y)
    ((G.pull (chartAt Coord3 x).symm).leviCivita y (e i) (e j))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [leviCivita_component (hg.local_agreement hy) i j k, partialCoord_eq]

theorem agrees_hessian (hg : Agreement3 g G) {φ : X → ℝ} (hφ : Smooth ⊤ φ) :
    Agrees (g.hessian φ) (hessian G φ) := by
  intro x y hy
  have hp := scalarbridge_hessian_pull hg hφ hy
  ext i j
  change g.hessian φ x y i j =
    hessian G φ ((chartAt Coord3 x).symm y)
      (diff (chartAt Coord3 x).symm y (e i))
      (diff (chartAt Coord3 x).symm y (e j))
  calc
    g.hessian φ x y i j =
        hessian (G.pull (chartAt Coord3 x).symm) (inChart φ x) y (e i) (e j) :=
      (scalarbridge_chart_hessian_component hg hφ hy i j).symm
    _ = _ := congrArg (fun b : Gram Coord3 => b (e i) (e j)) hp

theorem laplacian_eq (hg : Agreement3 g G) {φ : X → ℝ} (hφ : Smooth ⊤ φ) :
    g.laplacian φ = laplacian G φ := by
  funext x
  have hx : (chartAt Coord3 x).symm (here x) = x :=
    (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)
  have ht := Agrees.trace hg (agrees_hessian hg hφ) (here_mem_target x)
  calc
    g.laplacian φ x = Gram.trace (G x) (hessian G φ x) := by
      simpa only [Metric3.laplacian, hx] using ht
    _ = laplacian G φ x :=
      (laplacianWithin_eq_trace
        (g := G) (f := φ) (s := univ) (x := x)).symm

theorem agrees_shear (hg : Agreement3 g G) {φ : X → ℝ} (hφ : Smooth ⊤ φ) :
    Agrees (g.shearPotential φ) (shearField G φ) := by
  intro x y hy
  have hh := agrees_hessian hg hφ x y hy
  have hc := agrees_coeff hg x y hy
  have hΔ : g.trace (g.hessian φ) x y =
      laplacian G φ ((chartAt Coord3 x).symm y) := by
    calc
      g.trace (g.hessian φ) x y =
          Gram.trace (G ((chartAt Coord3 x).symm y))
            (hessian G φ ((chartAt Coord3 x).symm y)) :=
        Agrees.trace hg (agrees_hessian hg hφ) hy
      _ = laplacian G φ ((chartAt Coord3 x).symm y) :=
        (laplacianWithin_eq_trace
          (g := G) (f := φ) (s := univ)
          (x := (chartAt Coord3 x).symm y)).symm
  change (2 : ℝ) •
      (g.hessian φ x y -
        (1 / 3 * g.trace (g.hessian φ) x y) • g.coeff x y) = _
  rw [hh, hc, hΔ]
  ext i j
  rfl

theorem partial_eq_diff {f : X → ℝ} (hf : Smooth ⊤ f) (x : X) (i : Fin 3) :
    partialCoord i (inChart f x) (here x) = diff f x (diff (chartAt Coord3 x).symm (here x) (e i)) := by
  have hx : (chartAt Coord3 x).symm (here x) = x :=
    (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)
  rw [partialCoord_eq]
  change diff (f ∘ (chartAt Coord3 x).symm) (here x) (e i) = _
  rw [diff_comp ((hf _).of_le le_top)
      ((OAI.Yamabe.Conformal.localInverse_chart_symm
        (here_mem_target x)).smoothAt.of_le le_top),
    ContinuousLinearMap.comp_apply, hx]

/-- The chart components of the gradient. -/
theorem gradient_eq (hg : Agreement3 g G) {f : X → ℝ} (hf : Smooth ⊤ f) (x : X) :
    diff (chartAt Coord3 x).symm (here x) (∑ i, g.gradient f x i • e i) = gradient G f x := by
  let A : Coord3 →L[ℝ] Coord3 :=
    diff (chartAt Coord3 x).symm (here x)
  let b : Gram Coord3 := (G x).pull A
  let α : Coord3 →L[ℝ] ℝ := diff f x ∘L A
  have hx : (chartAt Coord3 x).symm (here x) = x :=
    (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)
  have hA : Function.Bijective A := by
    exact
      ((OAI.Yamabe.Conformal.localInverse_chart_symm
        (here_mem_target x)).of_le
          (show (1 : ℕ∞) ≤ ⊤ from le_top)).diff_bijective
  have hb : IsGram b :=
    (hg.smooth.isGram x).pull (A := A) hA.1
  have hc : g.coeff x (here x) = matrix3 b := by
    simpa only [hx] using
      (agrees_coeff hg x (here x) (here_mem_target x))
  have hp (j : Fin 3) :
      partialCoord j (inChart f x) (here x) = α (e j) := by
    exact partial_eq_diff hf x j
  have hi (i : Fin 3) :
      g.gradient f x i = coordProjection i (b.inverse α) := by
    rw [raise_index hb i (b.inverse α)]
    simp only [Metric3.gradient, Metric3.inv, hc, hp, hb.apply_inverse]
  have hv : (∑ i, g.gradient f x i • e i) = b.inverse α := by
    calc
      (∑ i, g.gradient f x i • e i) =
          ∑ i, coordProjection i (b.inverse α) • e i := by
        apply Finset.sum_congr rfl
        intro i hi'
        rw [hi i]
      _ = b.inverse α := sum_coords _
  change A (∑ i, g.gradient f x i • e i) = gradient G f x
  rw [hv]
  apply (hg.smooth.isGram x).ext_left
  intro u
  obtain ⟨v, rfl⟩ := hA.2 u
  change b (b.inverse α) v =
    (G x) ((G x).inverse (diff f x)) (A v)
  rw [hb.apply_inverse, (hg.smooth.isGram x).apply_inverse]
  rfl

/-- Evaluation of a bilinear form on vectors given by their coefficients. -/
private theorem scalarbridge_bilinear_sum (q : Gram Coord3)
    (A : Coord3 →L[ℝ] Coord3) (c d : Fin 3 → ℝ) :
    q (A (∑ i, c i • e i)) (A (∑ j, d j • e j)) =
      ∑ i, ∑ j, q (A (e i)) (A (e j)) * c i * d j := by
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The Ricci tensor of the coordinate space, in components. -/
theorem ricci_in_coordinates {y : Coord3} {H : Riemannian Coord3} {m : Coord3 → Mat3}
    (h : ∀ᶠ z in 𝓝 y, H.SmoothMetricAt ⊤ z ∧ m z = matrix3 (H z)) (i j : Fin 3) :
    ricci m i j y = H.ricci y (e i) (e j) := by
  have h2 : H.SmoothMetricAt 2 y := h.self_of_nhds.1.of_le le_top
  have hG : IsGram (H y) := h2.isGram
  obtain ⟨b, hb⟩ := hG.exists_frame
  let A : Coord3 →L[ℝ] Coord3 := ((H.curvature y).flip (e i)).flip (e j)
  have h1 : LinearMap.trace ℝ Coord3 A.toLinearMap = ∑ k, coordProjection k (H.curvature y (e k) (e i) (e j)) := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [← ricci_contraction h, ← h1, ← hG.trace_comp, hb.trace, Riemannian.ricciWithin_eq_sum hb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change H y (H.curvature y (b k) (e i) (e j)) (b k) = _
  rw [Bundle.SmoothFiberMetricWithin.curvatureWithin_skew h2 (mem_univ y) uniqueDiffOnLeaves_univ,
    Riemannian.curvatureWithin_swap, neg_apply, map_neg, neg_neg, hG.symm]

/-- The chart components of the Ricci tensor. -/
theorem ricci_component (hg : Agreement3 g G) (x : X) (i j : Fin 3) :
    ricci (g.coeff x) i j (here x) =
      G.ricci x (diff (chartAt Coord3 x).symm (here x) (e i)) (diff (chartAt Coord3 x).symm (here x) (e j)) := by
  have hy := here_mem_target x
  have hi := Agreement3.invertible_inverseChartDifferential hy
  have hs := (OAI.Yamabe.Conformal.localInverse_chart_symm hy).smoothAt
  have iso : IsGramIso (G.pull (chartAt Coord3 x).symm (here x)) (G ((chartAt Coord3 x).symm (here x)))
      (diff (chartAt Coord3 x).symm (here x)) := Riemannian.pullWithin_iso hi
  obtain ⟨b, hb⟩ := (iso.isGram_of_target (hg.smooth.isGram _)).exists_frame
  have hx : (chartAt Coord3 x).symm (here x) = x := (chartAt Coord3 x).left_inv (mem_chart_source Coord3 x)
  have key : G.ricci ((chartAt Coord3 x).symm (here x)) (diff (chartAt Coord3 x).symm (here x) (e i))
      (diff (chartAt Coord3 x).symm (here x) (e j)) = (G.pull (chartAt Coord3 x).symm).ricci (here x) (e i) (e j) := by
    rw [Riemannian.ricciWithin_eq_sum hb, Riemannian.ricciWithin_eq_sum (hb.map iso)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Riemannian.curvature_pull (hs.of_le le_top) hi ((hg.smooth _).of_le le_top)]
    rfl
  rw [hx] at key
  rw [ricci_in_coordinates (hg.local_agreement hy), key]

theorem ricciGradient_eq (hg : Agreement3 g G) {f : X → ℝ} (hf : Smooth ⊤ f) (x : X) :
    g.ricciGradient f x = G.ricci x (gradient G f x) (gradient G f x) := by
  let A : Coord3 →L[ℝ] Coord3 :=
    diff (chartAt Coord3 x).symm (here x)
  have hgrad : A (∑ i, g.gradient f x i • e i) = gradient G f x :=
    gradient_eq hg hf x
  calc
    g.ricciGradient f x =
        ∑ i, ∑ j, G.ricci x (A (e i)) (A (e j)) *
          g.gradient f x i * g.gradient f x j := by
      unfold Metric3.ricciGradient
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [ricci_component hg x i j]
    _ = G.ricci x
        (A (∑ i, g.gradient f x i • e i))
        (A (∑ j, g.gradient f x j • e j)) :=
      (scalarbridge_bilinear_sum (G.ricci x) A
        (g.gradient f x) (g.gradient f x)).symm
    _ = G.ricci x (gradient G f x) (gradient G f x) := by
      rw [hgrad]

end CosmicBackreaction

end
