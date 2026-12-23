-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Defs
public import CosmicBackreaction.Geometry.Bochner
public import OAI.Yamabe.Conformal.MetricTransfer
public import OAI.Yamabe.Manifolds.Bundle.CoordinateCurvature
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
public import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
public import OAI.Yamabe.Manifolds.Riemannian.Regularity
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

@[expose] public section

/-
Copy for dimension 3 of the chart formulas for the scalar curvature and the volume in dimension 4 of the library
openai/math (https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0, see
OAI_LICENSE; files MetricAgreement, CoordinateScalar and CoordinateVolume in the folder OAI/Yamabe/Conformal there).
Changed: the dimension, and the names.
-/

/-!
# The chart bridge in dimension 3

The chart formulas of `Defs.lean` agree with the intrinsic objects of the library.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

open OAI.Yamabe.Conformal (localInverse_chart localInverse_chart_symm)

local notation "Mat" => Mat3

/-- `|du|²` in the chart at `x`. -/
def Metric3.gradSq {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]
    (g : Metric3 X) (u : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, (g.coeff x (here x))⁻¹ i j * partialCoord i (inChart u x) (here x) *
    partialCoord j (inChart u x) (here x)

/-- Matrix of a bilinear form. -/
def matrix3 (b : Gram Coord3) : Mat := Matrix.of fun i j ↦ b (e i) (e j)

section
variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]

/-- The intrinsic metric is smooth and the coefficient matrices agree in every chart. -/
structure Agreement3 (g : Metric3 X) (G : Riemannian X) : Prop where
  smooth : G.SmoothMetric ⊤
  coefficients {x : X} {y : Coord3} (hy : y ∈ (chartAt Coord3 x).target) :
    g.coeff x y = matrix3 (G.pull (chartAt Coord3 x).symm y)

end

/-- Coordinate functional. -/
abbrev coordProjection (i : Fin 3) : Coord3 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem sum_coords (v : Coord3) : ∑ i, coordProjection i v • e i = v := by
  simpa [coordProjection, e] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

theorem apply_sum_coords (L : Coord3 →L[ℝ] ℝ) (v : Coord3) :
    L v = ∑ i, coordProjection i v * L (e i) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L (sum_coords v).symm

section Matrix

variable {b : Gram Coord3}

theorem inverse_matrix3_apply (hb : IsGram b) (i j : Fin 3) :
    (matrix3 b)⁻¹ i j = coordProjection j (b.inverse (coordProjection i)) := by
  have he : (matrix3 b)⁻¹ =
      Matrix.of fun i j => coordProjection j (b.inverse (coordProjection i)) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [matrix3, Matrix.of_apply, hb.symm _ (e j)]
    rw [← apply_sum_coords, hb.symm, hb.apply_inverse]
    simp [coordProjection, e]
  rw [he]; rfl

/-- Raise the index. -/
theorem raise_index (hb : IsGram b) (i : Fin 3) (v : Coord3) :
    coordProjection i v = ∑ j, (matrix3 b)⁻¹ i j * b v (e j) := by
  simp only [inverse_matrix3_apply hb]
  rw [← apply_sum_coords, hb.symm, hb.apply_inverse]

end Matrix

theorem partialCoord_eq (i : Fin 3) (f : Coord3 → ℝ) (y : Coord3) :
    partialCoord i f y = diff f y (e i) := by
  rw [partialCoord, diff_selfModel]

section Coordinates

variable {y : Coord3} {H : Riemannian Coord3} {m : Coord3 → Mat}
  (h : ∀ᶠ z in 𝓝 y, H.SmoothMetricAt ⊤ z ∧ m z = matrix3 (H z))

include h

/-- Christoffel symbols are precisely connection coefficients. -/
theorem leviCivita_component (i j k : Fin 3) :
    coordProjection k (H.leviCivita y (e i) (e j)) = christoffel m k i j y := by
  have h1 : H.SmoothMetricAt 1 y := h.self_of_nhds.1.of_le le_top
  have hc (a b) : (fun z => m z a b) =ᶠ[𝓝 y] fun z => H z (e a) (e b) := by
    filter_upwards [h] with z hz
    rw [hz.2]; rfl
  have hc' (a b) : (fun z => m z a b) =ᶠ[𝓝 y] fun z => H z (e b) (e a) := by
    filter_upwards [h] with z hz
    rw [hz.2]
    exact hz.1.isGram.symm _ _
  rw [raise_index h1.isGram, christoffel]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [partialCoord_eq]
  rw [diff_congr (hc' l j), diff_congr (hc i l), diff_congr (hc i j),
    h.self_of_nhds.2, h1.coordinate_koszul]
  ring

theorem deriv_leviCivita_component (i j k a : Fin 3) :
    coordProjection k (diff (fun z => H.leviCivita z (e i) (e j)) y (e a)) =
      partialCoord a (christoffel m k i j) y := by
  have h2 : H.SmoothMetricAt (1 + 1) y := h.self_of_nhds.1.of_le le_top
  have hc : christoffel m k i j =ᶠ[𝓝 y] fun z => coordProjection k (H.leviCivita z (e i) (e j)) :=
    (eventually_eventually_nhds.mpr h).mono fun _ hz => (leviCivita_component hz i j k).symm
  rw [partialCoord_eq, diff_congr hc]
  exact (diffWithin_clm_apply (mem_univ _) uniqueDiffOnLeaves_univ
    (((h2.smoothAt_leviCivita_normed 1).clm_apply smoothAt_const).clm_apply smoothAt_const)
    (coordProjection k) (e a)).symm

theorem iterated_leviCivita_component (a i j k : Fin 3) :
    coordProjection k (H.leviCivita y (e a) (H.leviCivita y (e i) (e j))) =
      ∑ l, christoffel m k a l y * christoffel m l i j y := by
  rw [← ContinuousLinearMap.comp_apply, apply_sum_coords]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousLinearMap.comp_apply, leviCivita_component h, leviCivita_component h, mul_comm]

theorem ricci_contraction (i j : Fin 3) :
    ∑ k, coordProjection k (H.curvature y (e k) (e i) (e j)) = ricci m i j y := by
  have h2 : H.SmoothMetricAt 2 y := h.self_of_nhds.1.of_le le_top
  simp only [ricci, h2.curvature_normed, map_add, map_sub, deriv_leviCivita_component h,
    iterated_leviCivita_component h, Finset.sum_sub_distrib]

theorem scalar_in_coordinates :
    ∑ i, ∑ j, (m y)⁻¹ i j * ricci m i j y = H.scalar y := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  simp only [← ricci_contraction h, Finset.mul_sum]
  -- Sum over the curvature index first.
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Riemannian.scalar, Riemannian.scalarWithin,
    Gram.trace_of_sum _ (l := coordProjection) sum_coords]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Riemannian.ricciWithin_apply, hb.symm, hb.apply_inverse,
    Gram.trace_of_sum _ (l := coordProjection) sum_coords, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.self_of_nhds.2]
  simp only [inverse_matrix3_apply hb]
  exact (apply_sum_coords ((coordProjection k).comp (H.curvature y (e k) (e i))) _).symm

theorem gradSq_in_coordinates (f : Coord3 → ℝ) :
    ∑ i, ∑ j, (m y)⁻¹ i j * partialCoord i f y * partialCoord j f y =
      diff f y ((H y).inverse (diff f y)) := by
  have hb : IsGram (H y) := h.self_of_nhds.1.isGram
  rw [h.self_of_nhds.2, apply_sum_coords]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_index hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialCoord_eq, partialCoord_eq, hb.apply_inverse]
  ring

end Coordinates

namespace Agreement3

-- Only the following local-manifold hypotheses are needed.
variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  {g : Metric3 X} {G : Riemannian X} {x : X} {y : Coord3}

local notation "chart" => chartAt Coord3

theorem invertible_inverseChartDifferential (hy : y ∈ (chart x).target) :
    (diff (chart x).symm y).IsInvertible :=
  ⟨((localInverse_chart_symm hy).of_le (m := 1) le_top).diffEquiv, rfl⟩

theorem local_agreement (h : Agreement3 g G) (hy : y ∈ (chart x).target) :
    ∀ᶠ z in 𝓝 y, (G.pull (chart x).symm).SmoothMetricAt ⊤ z ∧
      g.coeff x z = matrix3 (G.pull (chart x).symm z) := by
  filter_upwards [(chart x).open_target.mem_nhds hy] with z hz
  exact ⟨(h.smooth _).pullRiem (localInverse_chart_symm hz).smoothAt
    (invertible_inverseChartDifferential hz).injective, h.coefficients hz⟩

theorem scalar_chart (h : Agreement3 g G) (hy : y ∈ (chart x).target) :
    ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * ricci (g.coeff x) i j y = G.scalar ((chart x).symm y) := by
  rw [scalar_in_coordinates (local_agreement h hy)]
  exact Riemannian.scalar_pull ((localInverse_chart_symm hy).smoothAt.of_le le_top)
    (invertible_inverseChartDifferential hy) ((h.smooth _).of_le le_top)

theorem scalar (h : Agreement3 g G) : g.scalarCurvature = G.scalar := by
  funext x
  have hx := mem_chart_source Coord3 x
  have key := scalar_chart h ((chart x).map_source hx)
  rw [(chart x).left_inv hx] at key
  exact key

theorem gradSq_chart (h : Agreement3 g G) {u : X → ℝ} (hu : Smooth ⊤ u)
    (hy : y ∈ (chart x).target) :
    ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i (u ∘ (chart x).symm) y *
        partialCoord j (u ∘ (chart x).symm) y =
      diff u ((chart x).symm y) (gradient G u ((chart x).symm y)) := by
  rw [gradSq_in_coordinates (local_agreement h hy),
    diff_comp ((hu _).of_le le_top) ((localInverse_chart_symm hy).smoothAt.of_le le_top)]
  have iso : IsGramIso (G.pull (chart x).symm y) (G ((chart x).symm y))
      (diff (chart x).symm y) := Riemannian.pullWithin_iso (invertible_inverseChartDifferential hy)
  rw [ContinuousLinearMap.comp_apply, ← iso.sharp_natural
    (local_agreement h hy).self_of_nhds.1.isGram
    (m := diff u ((chart x).symm y)) (fun _ => rfl)]
  rfl

theorem gradSq (h : Agreement3 g G) {u : X → ℝ} (hu : Smooth ⊤ u) (x : X) :
    g.gradSq u x = diff u x (gradient G u x) := by
  have hx := mem_chart_source Coord3 x
  have key := gradSq_chart h hu ((chart x).map_source hx)
  rw [(chart x).left_inv hx] at key
  exact key

end Agreement3


namespace Metric3.IsVolume

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X]
  [IsManifold (𝓡 3) ∞ X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Uniqueness: measures agree if they agree on each chart. -/
theorem unique {g : Metric3 X} {μ ν : Measure X}
    (hμ : g.IsVolume μ) (hν : g.IsVolume ν) : μ = ν := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : X ↦ (chartAt Coord3 x).source) fun x ↦
      (chartAt Coord3 x).open_source.mem_nhds (mem_chart_source _ x)
  refine Measure.ext_of_biUnion_eq_univ hs hcov fun x _ ↦ ?_
  ext t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
  let c := chartAt Coord3 x
  have hm : MeasurableSet (c.target ∩ c.symm ⁻¹' t) := by
    rw [← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image'
      (c.continuousOn_symm.domRestrict.measurable ht)
  have heq : t ∩ c.source = c.symm '' (c.target ∩ c.symm ⁻¹' t) := by
    rw [image_inter_preimage, c.symm_image_target_eq_source, inter_comm]
  rw [heq]
  exact (hμ x _ hm inter_subset_left).trans (hν x _ hm inter_subset_left).symm

end Metric3.IsVolume

namespace Agreement3


venue X Coord3
variable [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
variable {g : Metric3 X} {G : Riemannian X}

/-- Chart formula for the volume measure. -/
theorem isVolume (h : Agreement3 g G) : g.IsVolume G.volumeMeasure := by
  intro x s hs hsub
  let c := chartAt Coord3 x
  let H := G.pull c.symm
  have hd : Module.finrank ℝ Coord3 = Module.finrank ℝ Coord3 := rfl
  have hsmooth : SmoothOn 1 c.symm c.target :=
    fun _ hy ↦ ((localInverse_chart_symm hy).smoothAt.of_le le_top).smoothWithin
  -- Transfer to coordinates.
  have cov : ChangeOfVariables H.volumeMeasure G.volumeMeasure c.symm s (fun _ ↦ 1) := by
    refine Riemannian.cov_isometry_subset hd
      (uniqueDiffOnLeaves_of_isOpen c.open_target) hsmooth hsub hs
      (c.symm.injOn.mono hsub) fun y hy ↦ ?_
    rw [Riemannian.pullWithin, diffWithin_of_mem _ (c.open_target.mem_nhds (hsub hy))]
    rfl
  have eq : G.volumeMeasure (c.symm '' s) = H.volumeMeasure s := by simpa using cov.measure_image
  rw [eq]
  -- Volume in a Euclidean space, using the coordinate frame.
  rw [Riemannian.volumeMeasure_apply_unitFrame
    (Density.UnitFrame.orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)) H hs]
  refine setLIntegral_congr_fun hs fun y hy ↦ ?_
  rw [h.coefficients (hsub hy), Gram.density, Gram.gramMatrix, Density.col_ofCol]
  simp only [matrix3, EuclideanSpace.basisFun_apply, e, H, c]

theorem volume_unique (h : Agreement3 g G) : ∃! μ, g.IsVolume μ :=
  ⟨G.volumeMeasure, h.isVolume, fun _ h' ↦ Metric3.IsVolume.unique h' h.isVolume⟩

theorem vol (h : Agreement3 g G) : g.vol = G.volumeMeasure :=
  Metric3.IsVolume.unique (Classical.epsilon_spec h.volume_unique.exists) h.isVolume

end Agreement3



end CosmicBackreaction

end
