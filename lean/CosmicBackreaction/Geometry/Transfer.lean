-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Objects
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
public import OAI.Yamabe.Manifolds.Bundle.Bundle
public import OAI.Yamabe.Manifolds.BundleTangentRegularity

@[expose] public section

/-!
# The two models of a tangent space

The differential of the preferred chart identifies the tangent space of the library with the one of
Mathlib. Fields of bilinear forms and vector fields are transported by this identification, and
smoothness can be tested on the coordinates in both settings.
-/

noncomputable section

namespace CosmicBackreaction.Tensorbridge

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology
open OAI.Yamabe.Conformal (localInverse_chart localInverse_chart_symm)
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

local notation "chart" => chartAt Coord3
local notation "Tx" => TangentSpace (𝓡 3)

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]

/-! ## Bilinear forms -/

/-- Fibre of the bundle of bilinear forms. -/
abbrev TangentBilinear (x : X) := Tx x →L[ℝ] Tx x →L[ℝ] Bundle.Trivial X ℝ x

abbrev bilinearTrivialization (x : X) :=
    trivializationAt (Gram Coord3) (TangentBilinear (X := X)) x

/-- The bilinear form in the trivialization at `x`. -/
def chartBilinear (q : ∀ x : X, TangentBilinear x) (x z : X) : Gram Coord3 :=
  (bilinearTrivialization x ⟨z, q z⟩).2

/-- Smoothness of a field of bilinear forms in the sense of Mathlib. -/
def SmoothBilinearSection (q : ∀ x : X, TangentBilinear x) :=
  ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Gram Coord3)) ∞
    (fun z ↦ (⟨z, q z⟩ : Bundle.TotalSpace (Gram Coord3) (TangentBilinear (X := X))))

variable {x z : X} {y : Coord3}

theorem mem_bilinearTrivialization (hz : z ∈ (chart x).source) :
    z ∈ (bilinearTrivialization x).baseSet :=
  ⟨hz, hz, Set.mem_univ _⟩

theorem symm_trivialization_eq_mfderiv (hy : y ∈ (chart x).target) (u : Coord3) :
    (trivializationAt Coord3 Tx x).symm ((chart x).symm y) u =
      mfderiv (𝓡 3) (𝓡 3) (chart x).symm y u := by
  rw [← (trivializationAt Coord3 Tx x).symmL_apply (R := ℝ) ((chart x).map_target hy)]
  rw [TangentBundle.symmL_trivializationAt ((chart x).map_target hy)]
  simp
  congr 2
  exact (chart x).right_inv hy

theorem chartBilinear_apply (q : ∀ x : X, TangentBilinear x) (hy : y ∈ (chart x).target)
    (u v : Coord3) :
    chartBilinear q x ((chart x).symm y) u v =
      q _ (mfderiv (𝓡 3) (𝓡 3) (chart x).symm y u)
        (mfderiv (𝓡 3) (𝓡 3) (chart x).symm y v) := by
  have ht : _ ∈ (trivializationAt Coord3 Tx x).baseSet := (chart x).map_target hy
  have hr : (chart x).symm y ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) x).baseSet := mem_univ _
  refine (inCoordinates_apply_eq₂ (ϕ := q _) (v := u) (w := v) ht ht hr).trans ?_
  rw [symm_trivialization_eq_mfderiv hy, symm_trivialization_eq_mfderiv hy]
  simp

variable [Space X] [CompatibleCharts (𝓡 3) X]

/-- Smoothness of the section can be tested in each local trivialization. -/
theorem smoothBilinear_iff (q : ∀ x : X, TangentBilinear x) :
    SmoothBilinearSection q ↔ ∀ (x z : X),
      z ∈ (chart x).source → SmoothAt ⊤ (chartBilinear q x) z := by
  constructor
  · intro h x z hz
    apply SmoothAt.of_eventually_contMDiffAt (I := 𝓡 3) (J := 𝓘(ℝ, Gram Coord3))
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    exact ((bilinearTrivialization x).contMDiffAt_section_iff
      (mem_bilinearTrivialization hz)).mp (h z)
  · intro h x
    have hx := mem_chart_source Coord3 x
    exact ((bilinearTrivialization x).contMDiffAt_section_iff
      (mem_bilinearTrivialization hx)).mpr
      ((h x x hx).contMDiffAt _ _)

variable [Model X Coord3] [RegularModel X ⊤]

/-- Identify the tangent models using the preferred chart at the base point. -/
def tangentEquiv (z : X) : Coord3 ≃L[ℝ] Coord3 :=
  ((localInverse_chart (mem_chart_source Coord3 z)).of_le le_top).diffEquiv

theorem mfderiv_symm_chart (hy : y ∈ (chart x).target) (u : Coord3) :
    mfderiv (𝓡 3) (𝓡 3) (chart x).symm y u =
      tangentEquiv ((chart x).symm y) (diff (chart x).symm y u) := by
  -- Both compute the derivative of a chart transition.
  let z := (chart x).symm y
  have h := (localInverse_chart_symm hy).smoothAt
  have md := (h.contMDiffAt (𝓡 3) (𝓡 3)).mdifferentiableAt (by simp)
  change _ = (diff (chart z) z ∘L diff (chart x).symm y) u
  rw [← diff_comp (f := (chart x).symm)
      ((localInverse_chart (mem_chart_source Coord3 z)).smoothAt.of_le le_top) (h.of_le le_top),
    diff_selfModel, md.mfderiv]
  simp [writtenInExtChartAt, z]
  rfl

/-- The field `q` of Mathlib and the field `τ` of the library are the same field. -/
def TangentAgreement (q : ∀ x : X, TangentBilinear x) (τ : X → Gram Coord3) :=
  ∀ (z : X) (u v : Coord3), q z (tangentEquiv z u) (tangentEquiv z v) = τ z u v

variable {q : ∀ x : X, TangentBilinear x} {τ : X → Gram Coord3}

theorem TangentAgreement.pull (h : TangentAgreement q τ) (hy : y ∈ (chart x).target)
    (u v : Coord3) :
    q _ (mfderiv (𝓡 3) (𝓡 3) (chart x).symm y u)
        (mfderiv (𝓡 3) (𝓡 3) (chart x).symm y v) =
      (τ ((chart x).symm y)).pull (diff (chart x).symm y) u v := by
  rw [mfderiv_symm_chart hy, mfderiv_symm_chart hy]
  exact h _ _ _

/-- The differential of the chart at `x`, at a point `z` of its domain. -/
def chartDifferentialEquiv (hz : z ∈ (chart x).source) : Coord3 ≃L[ℝ] Coord3 :=
  ((localInverse_chart hz).of_le le_top).diffEquiv

theorem TangentAgreement.coeff (h : TangentAgreement q τ)
    (hz : z ∈ (chart x).source) (u v : Coord3) :
    chartBilinear q x z u v = τ z ((chartDifferentialEquiv hz).symm u)
      ((chartDifferentialEquiv hz).symm v) := by
  have hy := (chart x).map_source hz
  have he : chartBilinear q x ((chart x).symm (chart x z)) u v =
      τ ((chart x).symm (chart x z)) ((chartDifferentialEquiv hz).symm u)
      ((chartDifferentialEquiv hz).symm v) :=
      (chartBilinear_apply q hy u v).trans (h.pull hy u v)
  rwa [(chart x).left_inv hz] at he

theorem smoothSection_diff_chart (hz : z ∈ (chart x).source) :
    ((tangentBundle X).hom 1).SmoothSectionAt ⊤ (diff (chart x)) z := by
  simpa only [tangentBundle_self, Bundle.pull_one] using
    (localInverse_chart hz).smoothAt.smoothSectionAt_diff (m := ⊤) le_top

theorem TangentAgreement.local_iff (h : TangentAgreement q τ)
    (hz : z ∈ (chart x).source) :
    SmoothAt ⊤ (chartBilinear q x) z ↔ (tangentBundle X).gram.SmoothSectionAt ⊤ τ z := by
  -- Both pullbacks are along bundle maps that are smooth here.
  have hd := smoothSection_diff_chart hz
  have h1 : (1 : VectorBundle X Coord3).gram = 1 := by
    rw [Bundle.gram, Bundle.hom_one_one, Bundle.hom_one_one]
  rw [← Bundle.smoothSectionAt_one, ← h1]
  constructor
  · intro hq
    apply Bundle.SmoothSectionAt.congr_of_eventuallyEq (Bundle.SmoothSectionWithin.gram_pull hq hd)
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    ext u v
    change τ z u v = chartBilinear q x z (chartDifferentialEquiv hz u) (chartDifferentialEquiv hz v)
    rw [h.coeff hz, (chartDifferentialEquiv hz).symm_apply_apply,
      (chartDifferentialEquiv hz).symm_apply_apply]
  · intro hG
    apply Bundle.SmoothSectionAt.congr_of_eventuallyEq
      (Bundle.SmoothSectionWithin.gram_pull hG (hd.clm_inverse ⟨chartDifferentialEquiv hz, rfl⟩))
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    change _ = (τ z).pull ((chartDifferentialEquiv hz).toContinuousLinearMap.inverse)
    rw [ContinuousLinearMap.inverse_equiv]
    ext
    exact h.coeff hz _ _

/-- Corresponding fields are smooth together. -/
theorem TangentAgreement.smooth_iff (h : TangentAgreement q τ) :
    SmoothBilinearSection q ↔ (tangentBundle X).gram.SmoothSection ⊤ τ := by
  rw [smoothBilinear_iff]
  exact ⟨fun hq x ↦ (h.local_iff (mem_chart_source Coord3 x)).mp (hq _ _ (mem_chart_source Coord3 x)),
    fun hτ _ z hz ↦ (h.local_iff hz).mpr (hτ z)⟩

/-! ## Vector fields -/

/-- The derivative of the chart at `x` in the two models. -/
theorem mfderiv_chart (hz : z ∈ (chart x).source) (v : Coord3) :
    mfderiv (𝓡 3) (𝓡 3) (chart x) z v = diff (chart x) z ((tangentEquiv z).symm v) := by
  have hc := mem_chart_source Coord3 z
  have h := (localInverse_chart hz).smoothAt
  have md := (h.contMDiffAt (𝓡 3) (𝓡 3)).mdifferentiableAt (by simp)
  have h' : SmoothAt 1 (chart x) ((chart z).symm (chart z z)) := by
    rw [(chart z).left_inv hc]; exact h.of_le le_top
  have key := diff_comp (f := (chart z).symm) (x := chart z z) h'
    ((localInverse_chart_symm ((chart z).map_source hc)).smoothAt.of_le le_top)
  rw [(chart z).left_inv hc] at key
  change _ = (diff (chart x) z ∘L diff (chart z).symm (chart z z)) v
  rw [← key, diff_selfModel, md.mfderiv]
  simp [writtenInExtChartAt]
  rfl

/-- The inverse chart undoes the chart, for the derivatives of the library. -/
theorem diff_symm_chart_apply (hy : y ∈ (chart x).target) (v : Coord3) :
    diff (chart x).symm y (diff (chart x) ((chart x).symm y) v) = v :=
  ((localInverse_chart_symm hy).of_le (m := 1) le_top).diff_right v

omit [Space X] [CompatibleCharts (𝓡 3) X] [Model X Coord3] [RegularModel X ⊤] in
/-- A section of the tangent bundle in the trivialization at `x`. -/
theorem trivialization_apply (W : ∀ x : X, Tx x) (hz : z ∈ (chart x).source) :
    (trivializationAt Coord3 Tx x ⟨z, W z⟩).2 = mfderiv (𝓡 3) (𝓡 3) (chart x) z (W z) := by
  have h := DFunLike.congr_fun
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) (x₀ := x) hz) (W z)
  refine Eq.trans ?_ h
  have hb : z ∈ (trivializationAt Coord3 Tx x).baseSet := hz
  exact ((trivializationAt Coord3 Tx x).linearMapAt_apply (R := ℝ) (W z) |>.trans (ite_eq_left hb)).symm

/-- The coordinates of a vector field are smooth exactly when the field is. -/
theorem smoothAt_coords_iff {w : X → Coord3} (hz : z ∈ (chart x).source) :
    SmoothAt ⊤ (fun z ↦ diff (chart x) z (w z)) z ↔ (tangentBundle X).SmoothSectionAt ⊤ w z := by
  have hd := smoothSection_diff_chart hz
  rw [← Bundle.smoothSectionAt_one]
  constructor
  · intro h
    apply Bundle.SmoothSectionAt.congr_of_eventuallyEq
      (Bundle.SmoothSectionWithin.clm_apply (hd.clm_inverse ⟨chartDifferentialEquiv hz, rfl⟩) h)
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz
    change w z = (chartDifferentialEquiv hz).toContinuousLinearMap.inverse (chartDifferentialEquiv hz (w z))
    rw [ContinuousLinearMap.inverse_equiv]
    exact ((chartDifferentialEquiv hz).symm_apply_apply _).symm
  · intro h
    exact Bundle.SmoothSectionWithin.clm_apply hd h

/-- The vector field `W` of Mathlib and the field `w` of the library are smooth together, if `W` is the
image of `w` under the identification of the tangent spaces. -/
theorem smooth_vector_iff {W : ∀ x : X, Tx x} {w : X → Coord3} (h : ∀ x, W x = tangentEquiv x (w x)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle (𝓡 3) X)) ↔
      (tangentBundle X).SmoothSection ⊤ w := by
  have he (x z : X) (hz : z ∈ (chart x).source) :
      (trivializationAt Coord3 Tx x ⟨z, W z⟩).2 = diff (chart x) z (w z) := by
    rw [trivialization_apply W hz, h z]
    exact (mfderiv_chart hz _).trans (by rw [(tangentEquiv z).symm_apply_apply])
  have hev (x z : X) (hz : z ∈ (chart x).source) :
      (fun z ↦ (trivializationAt Coord3 Tx x ⟨z, W z⟩).2) =ᶠ[𝓝 z] fun z ↦ diff (chart x) z (w z) := by
    filter_upwards [(chart x).open_source.mem_nhds hz] with z hz using he x z hz
  constructor
  · intro hW x
    have hx := mem_chart_source Coord3 x
    rw [← smoothAt_coords_iff hx]
    apply SmoothAt.of_eventually_contMDiffAt (I := 𝓡 3) (J := 𝓡 3)
    filter_upwards [(chart x).open_source.mem_nhds hx] with z hz
    have hz' : z ∈ (trivializationAt Coord3 Tx x).baseSet := hz
    exact (((trivializationAt Coord3 Tx x).contMDiffAt_section_iff hz').mp (hW z)).congr_of_eventuallyEq
      (hev x z hz).symm
  · intro hw x
    have hx := mem_chart_source Coord3 x
    have hx' : x ∈ (trivializationAt Coord3 Tx x).baseSet := hx
    refine ((trivializationAt Coord3 Tx x).contMDiffAt_section_iff hx').mpr ?_
    exact (((smoothAt_coords_iff hx).mpr (hw x)).contMDiffAt (𝓡 3) (𝓡 3)).congr_of_eventuallyEq
      (hev x x hx)

omit [Space X] [CompatibleCharts (𝓡 3) X] [Model X Coord3] [RegularModel X ⊤] in
/-- The coordinates of `W`, collected to a vector. -/
theorem sum_comp (W : VecField X) (x : X) (y : Coord3) :
    ∑ k, W.comp x k y • e k = mfderiv (𝓡 3) (𝓡 3) (chart x) ((chart x).symm y) (W.vec ((chart x).symm y)) :=
  sum_coords _

/-- Agreement in all charts is agreement under the identification of the tangent spaces. -/
theorem vecAgrees_iff {W : VecField X} {w : X → Coord3} :
    VecAgrees W w ↔ ∀ x, W.vec x = tangentEquiv x (w x) := by
  have key {x : X} {y : Coord3} (hy : y ∈ (chart x).target) :
      diff (chart x).symm y (∑ k, W.comp x k y • e k) =
        (tangentEquiv ((chart x).symm y)).symm (W.vec ((chart x).symm y)) := by
    rw [sum_comp]
    exact (congrArg _ (mfderiv_chart ((chart x).map_target hy) _)).trans (diff_symm_chart_apply hy _)
  constructor
  · intro h x
    have hx := mem_chart_source Coord3 x
    have h1 := (key ((chart x).map_source hx)).symm.trans (h x _ ((chart x).map_source hx))
    rw [(chart x).left_inv hx] at h1
    exact ((tangentEquiv x).symm_apply_eq).mp h1
  · intro h x y hy
    rw [key hy, h]
    exact (tangentEquiv _).symm_apply_apply _

/-! ## Agreement of forms -/

/-- A bilinear form is determined by its matrix. -/
theorem matrix3_injective : Function.Injective matrix3 := by
  intro b b' h
  have hij (i j : Fin 3) : b (e i) (e j) = b' (e i) (e j) := congrFun (congrFun h i) j
  ext u v
  rw [← sum_coords u, ← sum_coords v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, hij]

/-- Agreement of the chart components is agreement under the identification of the tangent spaces. -/
theorem agrees_iff {b : ∀ x : X, Tx x →L[ℝ] Tx x →L[ℝ] ℝ} {τ : X → Gram Coord3} :
    Agrees (components b) τ ↔ TangentAgreement b τ := by
  constructor
  · intro h x u v
    have hx := mem_chart_source Coord3 x
    have hy := (chart x).map_source hx
    let ψ := (chart x).symm
    have h1 (u v : Coord3) : b (ψ (chart x x)) (tangentEquiv (ψ (chart x x)) (diff ψ (chart x x) u))
        (tangentEquiv (ψ (chart x x)) (diff ψ (chart x x) v)) =
        τ (ψ (chart x x)) (diff ψ (chart x x) u) (diff ψ (chart x x) v) := by
      let q : Gram Coord3 := b (ψ (chart x x))
      have h2 : matrix3 (q.pull ((tangentEquiv (ψ (chart x x))).toContinuousLinearMap ∘L diff ψ (chart x x))) =
          matrix3 ((τ (ψ (chart x x))).pull (diff ψ (chart x x))) := by
        rw [← h x _ hy]
        ext i j
        exact (congrArg₂ (fun a c : Coord3 ↦ q a c) (mfderiv_symm_chart hy (e i))
          (mfderiv_symm_chart hy (e j))).symm
      exact DFunLike.congr_fun (DFunLike.congr_fun (matrix3_injective h2) u) v
    have h3 := h1 (diff (chart x) (ψ (chart x x)) u) (diff (chart x) (ψ (chart x x)) v)
    rw [diff_symm_chart_apply hy, diff_symm_chart_apply hy] at h3
    rwa [show ψ (chart x x) = x from (chart x).left_inv hx] at h3
  · intro h x y hy
    ext i j
    exact h.pull hy _ _

end CosmicBackreaction.Tensorbridge

end
