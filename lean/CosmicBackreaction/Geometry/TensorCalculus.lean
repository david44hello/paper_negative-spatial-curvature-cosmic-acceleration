-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Objects
public import OAI.Yamabe.Manifolds.LaplacianPullback

@[expose] public section

/-!
# Covariant derivatives of vector fields and bilinear forms: pullback and coordinates

First, the derivatives `∇w`, `∇τ` and the divergence of `τ` are natural for a local diffeomorphism
`ψ : ℝ³ → X` with the pulled back metric. Second, on `ℝ³` they are given by the usual formulas with the
Christoffel symbols.
-/

noncomputable section

namespace CosmicBackreaction.Tensorbridge

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

/-- The covariant derivative of a field of bilinear forms. -/
abbrev covForm {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] (G : Riemannian X)
    (τ : X → Gram Coord3) : X → Coord3 →L[ℝ] Gram Coord3 :=
  (tangentBundle X).dual.derivativeOneForm G (G.leviCivita.hom 0) τ

section Pull

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  {G : Riemannian X} {ψ : Coord3 → X} {y : Coord3}

/-- The pullback of a field of bilinear forms. -/
abbrev pullForm (ψ : Coord3 → X) (τ : X → Gram Coord3) : Coord3 → Gram Coord3 :=
  fun z ↦ (τ (ψ z)).pull (diff ψ z)

theorem smooth_diff (hψ : SmoothAt ⊤ ψ y) :
    ((tangentBundle Coord3).hom ((tangentBundle X).pull ψ)).SmoothSectionAt ⊤ (diff ψ) y :=
  hψ.smoothSectionAt_diff (m := ⊤) le_top

theorem frame_one (x : X) : (tangentBundle X).frame x x = 1 := tangentBundle_frame_self x

theorem frame_dual_one (x : X) : (tangentBundle X).dual.frame x x = 1 := by
  rw [Bundle.frame_hom, frame_one]; ext; rfl

/-- The derivative of a vector field is natural for local isometries. -/
theorem covField_pull (hG : G.SmoothMetric ⊤) (hψ : SmoothAt ⊤ ψ y) (hi : (diff ψ y).IsInvertible)
    {w : X → Coord3} (hw : (tangentBundle X).SmoothSection ⊤ w) {w' : Coord3 → Coord3}
    (hw' : SmoothAt 1 w' y) (h : ∀ᶠ z in 𝓝 y, diff ψ z (w' z) = w (ψ z)) (u : Coord3) :
    diff ψ y (covField (G.pull ψ) w' y u) = covField G w (ψ y) (diff ψ y u) := by
  have hψ1 : SmoothAt 1 ψ y := hψ.of_le le_top
  have hd := Riemannian.parallel_pull (h := G) (hψ.of_le le_top) hi ((hG _).of_le le_top)
  have h1 := Bundle.covariantDerivativeWithin_pullWithin' (A := G.leviCivita) (P := tangentBundle X)
    (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hψ1 (.of_forall fun _ ↦ mem_univ _)
    ((hw (ψ y)).of_le le_top)
  have hw1 : (tangentBundle Coord3).SmoothSectionAt 1 w' y := by
    rw [tangentBundle_self]; exact hw'
  have h2 := Bundle.covariantDerivativeWithin_apply (P := tangentBundle Coord3)
    (Q := (tangentBundle X).pull ψ) (mem_univ y) uniqueDiffOnLeaves_univ (frame_one y) (frame_one (ψ y))
    ((smooth_diff hψ).of_le le_top) hw1 (G.pull ψ).leviCivita (Connection.pull ψ G.leviCivita) u
  have h3 : ((tangentBundle Coord3).hom ((tangentBundle X).pull ψ)).covariantDerivativeWithin
      ((G.pull ψ).leviCivita.hom (Connection.pull ψ G.leviCivita)) (diff ψ) univ y = 0 := hd
  rw [h3, zero_apply, zero_apply, zero_add] at h2
  rw [← h2, Bundle.covariantDerivativeWithin_congr (w := w ∘ ψ) (mem_univ y) rfl
    (h.filter_mono nhdsWithin_le_nhds)]
  exact DFunLike.congr_fun h1 u

variable {τ : X → Gram Coord3}

theorem smooth_pullForm (hψ : SmoothAt ⊤ ψ y) (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ) :
    SmoothAt ⊤ (pullForm ψ τ) y := by
  have h1 : ((tangentBundle X).pull ψ).gram.SmoothSectionAt ⊤ (τ ∘ ψ) y := (hτ (ψ y)).pull hψ
  have h : (tangentBundle Coord3).gram.SmoothSectionAt ⊤ (pullForm ψ τ) y :=
    Bundle.SmoothSectionWithin.gram_pull h1 (smooth_diff hψ)
  rw [tangentBundle_self, Bundle.gram, Bundle.hom_one_one, Bundle.hom_one_one] at h
  exact h

/-- Differentiation of a bilinear form whose second argument is transported by a parallel map `D`. -/
theorem covariantDerivative_transport {P Q : VectorBundle Coord3 Coord3} {A B : VectorConnection Coord3 Coord3}
    (hP : P.frame y y = 1) (hQ : Q.frame y y = 1) {D : Coord3 → Coord3 →L[ℝ] Coord3}
    (hD : (P.hom Q).SmoothSectionWithin 1 D univ y)
    (hd : (P.hom Q).covariantDerivativeWithin (A.hom B) D univ y = 0)
    {α : Coord3 → Gram Coord3} (hα : (P.hom Q.dual).SmoothSectionWithin 1 α univ y) (u a b : Coord3) :
    (P.hom P.dual).covariantDerivativeWithin (A.hom (A.hom 0)) (fun z ↦ ((α z).flip ∘L D z).flip) univ y u a b =
      (P.hom Q.dual).covariantDerivativeWithin (A.hom (B.hom 0)) α univ y u a (D y b) := by
  have hR : P.dual.frame y y = 1 := by
    rw [Bundle.frame_hom, hP]; ext; rfl
  have h2 := Bundle.covariantDerivativeWithin_flip (P := P) (Q := Q) (R := (1 : VectorBundle Coord3 ℝ))
    (A := A) (B := B) (C := 0) (mem_univ y) uniqueDiffOnLeaves_univ hα u
  have h3 := Bundle.covariantDerivativeWithin_comp (P := P) (Q := Q) (R := P.dual)
    (mem_univ y) uniqueDiffOnLeaves_univ hP hQ hR hα.clm_flip hD A B (A.hom 0) u
  rw [hd, zero_apply, ContinuousLinearMap.comp_zero, add_zero, h2] at h3
  have hβ : (P.hom P.dual).SmoothSectionWithin 1 (fun z ↦ (α z).flip ∘L D z) univ y := hα.clm_flip.clm_comp hD
  have h4 := Bundle.covariantDerivativeWithin_flip (P := P) (Q := P) (R := (1 : VectorBundle Coord3 ℝ))
    (A := A) (B := A) (C := 0) (mem_univ y) uniqueDiffOnLeaves_univ hβ u
  rw [h4, h3]
  rfl

omit [RegularModel X ⊤] in
/-- The pulled back connection on the dual bundle. -/
theorem pull_dual_connection (A : VectorConnection X Coord3) :
    Connection.pullWithin ψ univ (A.hom (0 : VectorConnection X ℝ)) =
      VectorConnection.hom (Connection.pullWithin ψ univ A) 0 := by
  rw [VectorConnection.pullWithin_hom, Connection.pullWithin_zero]

/-- The derivative of a field of bilinear forms, with the first two arguments pulled back. -/
theorem covForm_pull_left (hG : G.SmoothMetric ⊤) (hψ : SmoothAt ⊤ ψ y)
    (hi : ∀ᶠ z in 𝓝 y, (diff ψ z).IsInvertible)
    (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ) (u a : Coord3) :
    ((tangentBundle Coord3).hom ((tangentBundle X).pull ψ).dual).covariantDerivativeWithin
        ((G.pull ψ).leviCivita.hom (VectorConnection.hom (Connection.pull ψ G.leviCivita) 0))
        (Connection.pull ψ τ) univ y u a =
      covForm G τ (ψ y) (diff ψ y u) (diff ψ y a) := by
  have h1 := Bundle.derivativeOneFormWithin_pull (g := G.pull ψ) (g' := G) (f := ψ)
    (P := (tangentBundle X).dual) (A := G.leviCivita.hom 0) (α := τ) (s := univ) (t := univ) (x := y)
    uniqueDiffOnLeaves_univ (mem_univ y) uniqueDiffOnLeaves_univ (hψ.of_le le_top)
    (.of_forall fun _ ↦ mem_univ _) ((hG _).of_le le_top)
    ((hi.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ Riemannian.pullWithin_iso hz)
    ((regular_tangentBundle X (ψ y)).regularWithin.hom Bundle.regularWithin_one) ((hτ (ψ y)).of_le le_top) u a
  rw [pull_dual_connection] at h1
  exact h1

/-- The derivative of a field of bilinear forms is natural for local isometries. -/
theorem covForm_pull (hG : G.SmoothMetric ⊤) (hψ : SmoothAt ⊤ ψ y)
    (hi : ∀ᶠ z in 𝓝 y, (diff ψ z).IsInvertible)
    (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ) (u a b : Coord3) :
    covForm (G.pull ψ) (pullForm ψ τ) y u a b =
      covForm G τ (ψ y) (diff ψ y u) (diff ψ y a) (diff ψ y b) := by
  have hD := (smooth_diff hψ).of_le (le_top : (1 : ℕ∞) ≤ ⊤)
  have hd : ((tangentBundle Coord3).hom ((tangentBundle X).pull ψ)).covariantDerivativeWithin
      ((G.pull ψ).leviCivita.hom (Connection.pull ψ G.leviCivita)) (diff ψ) univ y = 0 :=
    Riemannian.parallel_pull (h := G) (hψ.of_le le_top) hi.self_of_nhds ((hG _).of_le le_top)
  have h1 : ((tangentBundle X).pull ψ).gram.SmoothSectionAt 1 (τ ∘ ψ) y :=
    ((hτ (ψ y)).of_le le_top).pull (hψ.of_le le_top)
  have hα : ((tangentBundle Coord3).hom ((tangentBundle X).pull ψ).dual).SmoothSectionWithin 1
      (Connection.pull ψ τ) univ y := Bundle.SmoothSectionWithin.clm_comp h1 hD
  rw [← covForm_pull_left hG hψ hi hτ u a]
  exact covariantDerivative_transport (frame_one y) (frame_one (ψ y)) hD hd hα u a b

/-- The divergence is natural for local isometries. -/
theorem divTensor_pull (hG : G.SmoothMetric ⊤) (hψ : SmoothAt ⊤ ψ y)
    (hi : ∀ᶠ z in 𝓝 y, (diff ψ z).IsInvertible)
    (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ) (a : Coord3) :
    divTensor G τ (ψ y) (diff ψ y a) = divTensor (G.pull ψ) (pullForm ψ τ) y a := by
  have iso : IsGramIso (G.pull ψ y) (G (ψ y)) (diff ψ y) := Riemannian.pullWithin_iso hi.self_of_nhds
  obtain ⟨b, hb⟩ := (iso.isGram_of_target (hG.isGram _)).exists_frame
  change Gram.trace (G (ψ y)) (covForm G τ (ψ y)) _ =
    Gram.trace (G.pull ψ y) (covForm (G.pull ψ) (pullForm ψ τ) y) a
  rw [hb.trace, (hb.map iso).trace, sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (covForm_pull hG hψ hi hτ _ _ _).symm

end Pull

section Coordinates

variable {H : Riemannian Coord3} {m T : Coord3 → Mat3} {τ : Coord3 → Gram Coord3} {y : Coord3}

/-- The covariant derivative of a vector field on the coordinate space. -/
theorem covField_normed (w : Coord3 → Coord3) (u : Coord3) :
    covField H w y u = diff w y u + H.leviCivita y u (w y) := by
  rw [covField, tangentBundle_self, Bundle.covariantDerivative, Bundle.one_covariantDerivativeWithin]
  rfl

/-- The covariant derivative of a field of bilinear forms on the coordinate space. -/
theorem covForm_normed (u a b : Coord3) :
    covForm H τ y u a b =
      diff τ y u a b - τ y (H.leviCivita y u a) b - τ y a (H.leviCivita y u b) := by
  rw [covForm, Bundle.derivativeOneForm, Bundle.derivativeOneFormWithin, tangentBundle_self, Bundle.dual,
    Bundle.hom_one_one, Bundle.hom_one_one, Bundle.one_covariantDerivativeWithin, add_apply, add_apply, add_apply]
  change diff τ y u a b + ((0 : ℝ) - τ y a (H.leviCivita y u b) - τ y (H.leviCivita y u a) b) = _
  ring

section Fields

variable (h : ∀ᶠ z in 𝓝 y, H.SmoothMetricAt ⊤ z ∧ m z = matrix3 (H z))
include h

/-- The coordinate formula for the derivative of a vector field. -/
theorem covVector_eq {W : Fin 3 → Coord3 → ℝ} {w : Coord3 → Coord3} (hw : SmoothAt 1 w y)
    (hW : ∀ᶠ z in 𝓝 y, ∀ k, W k z = coordProjection k (w z)) (i k : Fin 3) :
    covVector m W i k y = coordProjection k (covField H w y (e i)) := by
  have h1 : (W k) =ᶠ[𝓝 y] fun z ↦ coordProjection k (w z) := hW.mono fun z hz ↦ hz k
  have h2 : diff (fun z ↦ coordProjection k (w z)) y (e i) = coordProjection k (diff w y (e i)) :=
    diffWithin_clm_apply (mem_univ _) uniqueDiffOnLeaves_univ hw (coordProjection k) (e i)
  have h3 : coordProjection k (H.leviCivita y (e i) (w y)) = ∑ l, christoffel m k i l y * W l y := by
    refine (apply_sum_coords (coordProjection k ∘L H.leviCivita y (e i)) (w y)).trans ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, leviCivita_component h, hW.self_of_nhds l, mul_comm]
  rw [covVector, covField_normed, map_add, partialCoord_eq, diff_congr h1, h2, h3]

/-- The coordinate formula for the derivative of a field of bilinear forms. -/
theorem covTensor_eq (hτ : SmoothAt 1 τ y) (hT : ∀ᶠ z in 𝓝 y, T z = matrix3 (τ z)) (k i j : Fin 3) :
    covTensor m T k i j y = covForm H τ y (e k) (e i) (e j) := by
  have h1 : (fun z ↦ T z i j) =ᶠ[𝓝 y] fun z ↦ τ z (e i) (e j) := hT.mono fun z hz ↦ by
    change T z i j = _
    rw [hz]; rfl
  have h2 : diff (fun z ↦ τ z (e i) (e j)) y (e k) = diff τ y (e k) (e i) (e j) :=
    diffWithin_clm_apply (mem_univ _) uniqueDiffOnLeaves_univ hτ
      (.comp (.apply ℝ ℝ (e j)) (.apply ℝ _ (e i))) (e k)
  have h3 : τ y (H.leviCivita y (e k) (e i)) (e j) = ∑ l, christoffel m l k i y * T y l j := by
    rw [← ContinuousLinearMap.flip_apply, apply_sum_coords]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [leviCivita_component h, hT.self_of_nhds]; rfl
  have h4 : τ y (e i) (H.leviCivita y (e k) (e j)) = ∑ l, christoffel m l k j y * T y i l := by
    rw [apply_sum_coords]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [leviCivita_component h, hT.self_of_nhds]; rfl
  rw [covTensor, covForm_normed, partialCoord_eq, diff_congr h1, h2, h3, h4, Finset.sum_add_distrib]
  ring

omit h in
/-- The derivative of a symmetric field is symmetric. -/
theorem covForm_symm (hτ : SmoothAt 1 τ y) (hs : ∀ z u v, τ z u v = τ z v u) (u a b : Coord3) :
    covForm H τ y u a b = covForm H τ y u b a := by
  have h2 (a b : Coord3) : diff (fun z ↦ τ z a b) y u = diff τ y u a b :=
    diffWithin_clm_apply (mem_univ _) uniqueDiffOnLeaves_univ hτ (.comp (.apply ℝ ℝ b) (.apply ℝ _ a)) u
  rw [covForm_normed, covForm_normed, ← h2, ← h2,
    show (fun z ↦ τ z a b) = fun z ↦ τ z b a from funext fun z ↦ hs z a b,
    hs y _ b, hs y a]
  ring

/-- The inverse matrix is symmetric. -/
theorem inverse_symm (i j : Fin 3) : (m y)⁻¹ i j = (m y)⁻¹ j i := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  have ht : (m y).transpose = m y := by
    rw [h.self_of_nhds.2]; ext i j; exact hb.symm _ _
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv (m y)) j) i
  rw [ht] at this
  exact this

/-- The coordinate formula for the divergence. -/
theorem divergence_in_coordinates (hτ : SmoothAt 1 τ y) (hs : ∀ z u v, τ z u v = τ z v u)
    (hT : ∀ᶠ z in 𝓝 y, T z = matrix3 (τ z)) (i : Fin 3) :
    ∑ j, ∑ k, (m y)⁻¹ j k * covTensor m T k i j y = divTensor H τ y (e i) := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  change _ = Gram.trace (H y) (covForm H τ y) (e i)
  rw [Gram.trace_of_sum _ (l := coordProjection) sum_coords, sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ContinuousLinearMap.flip_apply, apply_sum_coords]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inverse_symm h, h.self_of_nhds.2, inverse_matrix3_apply hb, covTensor_eq h hτ hT, covForm_symm hτ hs]
  rfl

/-- The coordinate formula for the conformal Killing operator. -/
theorem killing_in_coordinates {W : Fin 3 → Coord3 → ℝ} {w : Coord3 → Coord3} (hw : SmoothAt 1 w y)
    (hW : ∀ᶠ z in 𝓝 y, ∀ k, W k z = coordProjection k (w z)) (i j : Fin 3) :
    ∑ k, (m y j k * covVector m W i k y + m y i k * covVector m W j k y) -
        2 / 3 * m y i j * ∑ k, covVector m W k k y =
      killingField H w y (e i) (e j) := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  have h1 (i j : Fin 3) : ∑ k, m y j k * covVector m W i k y = H y (covField H w y (e i)) (e j) := by
    rw [hb.symm, apply_sum_coords]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covVector_eq h hw hW, h.self_of_nhds.2, mul_comm]; rfl
  have h2 : ∑ k, covVector m W k k y = LinearMap.trace ℝ Coord3 (covField H w y).toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covVector_eq h hw hW]
    simp [coordProjection, e, EuclideanSpace.inner_single_left]
  rw [Finset.sum_add_distrib, h1, h1, h2, show m y i j = H y (e i) (e j) by rw [h.self_of_nhds.2]; rfl, killingField]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

end Fields

end Coordinates

end CosmicBackreaction.Tensorbridge

end
