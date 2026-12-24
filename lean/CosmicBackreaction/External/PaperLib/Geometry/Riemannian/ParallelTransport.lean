-- Taken from https://github.com/google-deepmind/formal-papers at bad099820035, module PaperLib.Geometry.Riemannian.ParallelTransport. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.Cutoff
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ParametricFDeriv
public import CosmicBackreaction.External.TauCeti.Analysis.Normed.Operator.LinearIsometry
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.Alternating.Basic
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.FiberBundle.Separation
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# Parallel Transport Along Geodesics and Orthogonal-Group Fixed-Point Infrastructure

Smooth parallel sections, linear-isometric parallel transport, normal-complement restriction, and
orientation preservation along smooth geodesic segments on boundaryless Riemannian manifolds, plus
Synge's orthogonal-group fixed-point lemma and Euclidean sharpness witnesses.

## Main declarations
* `TauCeti.Manifold.exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo`,
  `TauCeti.Manifold.IsGeodesicCurveOn.exists_parallelSection_Icc`,
  `TauCeti.Manifold.IsGeodesicCurve.exists_parallelSection_univ`,
  `TauCeti.Manifold.geodesicParallelSection`, `TauCeti.Manifold.geodesicParallelTransport`,
  `TauCeti.Manifold.geodesicNormalParallelTransport`,
  `TauCeti.Manifold.orientation_map_geodesicParallelTransport`: smooth parallel sections,
  isometric parallel transport, normal-complement restriction, and orientation preservation.
* `LinearIsometry.abs_det_eq_one`, `LinearIsometryEquiv.abs_det_eq_one`,
  `LinearIsometryEquiv.det_eq_one_or_eq_neg_one`,
  `LinearIsometryEquiv.det_sub_id_eq_zero_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometryEquiv.hasEigenvalue_one_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one`,
  `LinearIsometryEquiv.hasEigenvalue_one_of_odd_finrank_of_det_eq_one`,
  `LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one`,
  `LinearIsometryEquiv.hasEigenvalue_one_of_even_finrank_of_det_eq_neg_one`,
  `LinearIsometry.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometry.exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one`,
  `LinearIsometry.exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one`,
  `LinearIsometryEquiv.orthogonalComplementSingletonEquiv`,
  `LinearIsometryEquiv.det_orthogonalComplementSingletonEquiv`,
  `LinearIsometryEquiv.orientation_map_eq_self_iff_det_eq_one`,
  `LinearIsometryEquiv.orientation_map_eq_neg_self_iff_det_eq_neg_one`,
  `TauCeti.exists_linearIsometryEquiv_fin_three_det_eq_one_fixed`,
  `TauCeti.exists_linearIsometryEquiv_fin_two_det_eq_neg_one_fixed`,
  `TauCeti.exists_linearIsometryEquiv_fin_two_det_eq_one_no_fixed`: Synge's orthogonal-group
  fixed-point infrastructure, orthogonal-complement determinant, orientation signs, and witnesses.

## References

* Taha Shafa, Melkior Ornik, *Guaranteed Reachability on Riemannian Manifolds for Unknown
  Nonlinear Systems*, arXiv:2404.09850 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### Parallel transport along smooth geodesic segments and all-time geodesics -/

namespace TauCeti.Manifold

section ParallelTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
omit [I.Boundaryless] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem alongCurveWithin_tangentSpaceCast_eq_zero
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {s : Set ℝ} {t : ℝ}
    (heq : EqOn γ₁ γ₂ s) (ht : t ∈ s) (hzero : alongCurveWithin cov γ₁ V₁ s t = 0) :
    alongCurveWithin cov γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev_sec : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t)) s :=
    fun u hu ↦ by
      have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
          TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
        TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun z : TangentBundle I M ↦
        (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.snd) htot
  have hinchart : alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin cov γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s
        (γ₂ t) t := by
    have hchart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) s :=
      fun u hu ↦ congrArg (extChartAt I (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev_sec (hev_sec ht), hev_sec ht,
      derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]; rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin cov γ₁ V₁ s (γ₁ t) t =
      alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t := by rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : M), q = γ₂ t → ∀ x : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q x)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) x) := by
    intro q hq x; subst hq; rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem diffWithin_sectionCoord_of_contMDiffOn
    {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t :=
  differentiableWithinAt_sectionCoord γ W ((hW t ht).mdifferentiableWithinAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem diffAt_sectionCoord_of_contMDiffOn_open
    {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : IsOpen s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t :=
  differentiableAt_sectionCoord γ W
    (((hW t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)

private theorem exists_local_parallelLinearMap_Ioo
    {δ : ℝ → M} {c d : ℝ} (hδ : IsGeodesicCurveOn I δ (Ioo c d)) {r : ℝ} (hr : r ∈ Ioo c d) :
    ∃ ε > 0, Ioo (r - ε) (r + ε) ⊆ Ioo c d ∧
      ∃ P : ∀ t, TangentSpace I (δ r) →ₗ[ℝ] TangentSpace I (δ t),
        (∀ v, P r v = v) ∧ (∀ t ∈ Ioo (r - ε) (r + ε), Function.Surjective (P t)) ∧
        (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (δ t) (P t v)) (Ioo (r - ε) (r + ε))) ∧
        ∀ v, ∀ t ∈ Ioo (r - ε) (r + ε),
          alongCurve (leviCivitaConnection I M) δ (P · v) t = 0 := by
  obtain ⟨R, hR, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) (δ r)
  set w : TangentSpace I (δ r) := curveVelocity I δ r
  have hmem0 : (0 : ℝ) • w ∈ Metric.ball (0 : TangentSpace I (δ r)) R := by simp [hR]
  obtain ⟨δ₁, hδ₁, hball⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)) 0 hmem0
  set ε : ℝ := min (δ₁ / 2) (min ((r - c) / 2) ((d - r) / 2))
  have hε : 0 < ε := lt_min (half_pos hδ₁) (lt_min (by linarith [hr.1]) (by linarith [hr.2]))
  have hsubIcc : Icc (r - ε) (r + ε) ⊆ Ioo c d := fun t ht ↦ by
    have h1 : ε ≤ (r - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε ≤ (d - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩
  have hseg : ∀ u ∈ Icc (-ε) ε, u • w ∈ Metric.ball (0 : TangentSpace I (δ r)) R := fun u hu ↦ by
    apply hball; rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by linarith [hu.1, min_le_left (δ₁ / 2) (min ((r - c) / 2) ((d - r) / 2))],
      by linarith [hu.2, min_le_left (δ₁ / 2) (min ((r - c) / 2) ((d - r) / 2))]⟩
  have hneg_lt : -ε < ε := by linarith
  have h0seg : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I (δ r))
  have hexp_eq : ∀ s ∈ Ioo c d, riemannianExp I M (δ r) ((s - r) • w) = δ s := fun s hs ↦ by
    rw [riemannianExp_smul]; have hfrom := hδ.isGeodesicCurveOnFrom_comp_add_const hr
    exact (hfrom.eqOn_maximalGeodesic_of_isPreconnected isPreconnected_Ioo
      ⟨sub_lt_sub_right hs.1 r, sub_lt_sub_right hs.2 r⟩).trans (by simp [Function.comp_apply])
  let P : ∀ s : ℝ, TangentSpace I (δ r) →ₗ[ℝ] TangentSpace I (δ s) := fun s ↦
    (tangentSpaceCast I (riemannianExp I M (δ r) ((s - r) • w)) (δ s)).toLinearMap.comp
      (hU.radialParallelLinearMap b w hneg_lt.le hseg (s - r))
  refine ⟨ε, hε, Ioo_subset_Icc_self.trans hsubIcc, P, fun v ↦ ?_, fun t ht y ↦ ?_,
    fun v t ht ↦ ?_, fun v t ht ↦ ?_⟩
  · change tangentSpaceCast I _ (δ r) (hU.radialParallelLinearMap b w hneg_lt.le hseg (r - r) v) = v
    rw [sub_self, hU.radialParallelLinearMap_apply_zero b w hneg_lt.le hseg v]
    exact eq_of_heq (TauCeti.heq_tangentSpaceCast (by simp) v)
  · have htIcc : t - r ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨z, hz⟩ :=
      (tangentSpaceCast I (riemannianExp I M (δ r) ((t - r) • w)) (δ t)).surjective y
    obtain ⟨x, hx⟩ := (hU.radialParallelIsometry b w hneg_lt hseg h0seg htIcc).surjective z
    refine ⟨x, ?_⟩
    change tangentSpaceCast I _ (δ t) (hU.radialParallelLinearMap b w hneg_lt.le hseg (t - r) x) = y
    rw [← hU.radialParallelIsometry_apply b w hneg_lt hseg h0seg htIcc x, hx, hz]
  · have htIcc : t - r ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let Wrad (u : ℝ) := hU.radialParallelLinearMap b w hneg_lt.le hseg u v
    have hrad := (hU.contMDiffAt_radialParallelLinearMap_apply b w hneg_lt.le hseg v
      (hseg _ htIcc)).comp t (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine (hrad.congr_of_eventuallyEq (Filter.Eventually.mono
      (isOpen_Ioo.mem_nhds (Ioo_subset_Icc_self.trans hsubIcc ht)) fun s hs ↦ ?_)).contMDiffWithinAt
    exact (TotalSpace.ext (hexp_eq s hs)
      (TauCeti.heq_tangentSpaceCast (hexp_eq s hs) (Wrad (s - r))).symm).symm
  · have htIcc : t - r ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let γrad (u : ℝ) := riemannianExp I M (δ r) (u • w)
    let Wrad : ∀ u : ℝ, TangentSpace I (γrad u) :=
      fun u ↦ hU.radialParallelLinearMap b w hneg_lt.le hseg u v
    have hrad_zero : alongCurve (leviCivitaConnection I M) γrad Wrad (t - r) = 0 := by
      rw [show Wrad = fun u ↦ b.normalFrameExpansion (U := Metric.ball 0 R) (γrad u)
        (hU.radialParallelCoefficients b w hneg_lt.le hseg u v) from
        funext fun u ↦ hU.radialParallelLinearMap_apply b w hneg_lt.le hseg u v]
      exact hU.alongCurve_radialParallel_eq_zero b w hneg_lt.le hseg v htIcc
    have hshift : HasDerivAt (fun s : ℝ ↦ s - r) 1 t := (hasDerivAt_id t).sub_const r
    have hWrad_lift :=
      hU.contMDiffAt_radialParallelLinearMap_apply b w hneg_lt.le hseg v (hseg _ htIcc)
    have hγrad_smooth : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γrad (t - r) :=
      (Bundle.contMDiff_proj (TangentSpace I : M → Type _) (IB := I) (n := ∞)).contMDiffAt.comp
        (t - r) hWrad_lift
    have hcomp := alongCurve_comp (leviCivitaConnection I M) γrad Wrad (fun s : ℝ ↦ s - r)
      hshift.differentiableAt
      (((contMDiffAt_extChartAt' (mem_chart_source H (γrad (t - r)))).comp (t - r)
        hγrad_smooth).contDiffAt.differentiableAt (by simp))
      (differentiableAt_sectionCoord γrad Wrad (hWrad_lift.mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
    have hnhds := isOpen_Ioo.mem_nhds (Ioo_subset_Icc_self.trans hsubIcc ht)
    rw [hshift.deriv, one_smul, hrad_zero, ← alongCurveWithin_univ,
      ← alongCurveWithin_inter _ _ _ hnhds, univ_inter] at hcomp
    rw [← alongCurveWithin_univ, ← alongCurveWithin_inter _ _ _ hnhds, univ_inter]
    exact alongCurveWithin_tangentSpaceCast_eq_zero _ (γ₁ := γrad ∘ fun s ↦ s - r) (γ₂ := δ)
      (V₁ := fun s ↦ Wrad (s - r)) hexp_eq (Ioo_subset_Icc_self.trans hsubIcc ht) hcomp

omit [I.Boundaryless] [T2Space M] in
private theorem glue_parallelSection_Ioo
    {δ : ℝ → M} {c d α β α' β' y : ℝ} (hδ : IsGeodesicCurveOn I δ (Ioo c d))
    (hJ : Ioo α β ⊆ Ioo c d) (hy₁ : y ∈ Ioo α β) (hy₂ : y ∈ Ioo α' β')
    {V₁ V₂ : ∀ t, TangentSpace I (δ t)}
    (hV₁_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (δ t) (V₁ t)) (Ioo α β))
    (hV₁_par : ∀ t ∈ Ioo α β, alongCurve (leviCivitaConnection I M) δ V₁ t = 0)
    (hV₂_y : V₂ y = V₁ y)
    (hV₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (δ t) (V₂ t)) (Ioo α' β'))
    (hV₂_par : ∀ t ∈ Ioo α' β', alongCurve (leviCivitaConnection I M) δ V₂ t = 0) :
    ∃ V : ∀ t, TangentSpace I (δ t), EqOn V V₁ (Ioo α β) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Ioo α (max β β')) ∧
      ∀ t ∈ Ioo α (max β β'), alongCurve (leviCivitaConnection I M) δ V t = 0 := by
  set L := max α α'
  have hover_eq : Ioo α β ∩ Ioo α' β' = Ioo L (min β β') := Ioo_inter_Ioo
  have heq_over : EqOn V₁ V₂ (Ioo L (min β β')) := fun t ht ↦
    (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero isPreconnected_Ioo
      (fun _ hs ↦ ((hδ.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds (hJ (hover_eq ▸ hs).1)))).mdifferentiableAt (by norm_num))
      (fun _ hs ↦ diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hV₁_smooth (hover_eq ▸ hs).1)
      (fun _ hs ↦ diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hV₂_smooth (hover_eq ▸ hs).2)
      (fun s hs ↦ hV₁_par s (hover_eq ▸ hs).1) (fun s hs ↦ hV₂_par s (hover_eq ▸ hs).2)
      ⟨max_lt hy₁.1 hy₂.1, lt_min hy₁.2 hy₂.2⟩ ht hV₂_y.symm
  rcases le_or_gt β' β with hβ'β | hββ'
  · exact ⟨V₁, eqOn_refl _ _, by rwa [max_eq_left hβ'β], by rwa [max_eq_left hβ'β]⟩
  · classical
    let V : ∀ t, TangentSpace I (δ t) := fun t ↦ if t < β then V₁ t else V₂ t
    have hV_eq₁ : EqOn V V₁ (Ioo α β) := fun _ ht ↦ ite_eq_left ht.2
    have hV_eq₂ : EqOn V V₂ (Ioo L β') := fun _ ht ↦ by
      dsimp only [V]; split_ifs with hlt
      · exact heq_over ⟨ht.1, lt_min hlt ht.2⟩
      · rfl
    have hunion : Ioo α (max β β') = Ioo α β ∪ Ioo L β' := by
      rw [max_eq_right hββ'.le]; ext t; simp only [mem_Ioo, mem_union, L]
      exact ⟨fun ⟨h1, h2⟩ ↦ if htb : t < β then Or.inl ⟨h1, htb⟩
          else Or.inr ⟨max_lt h1 (by linarith [hy₁.2, hy₂.1]), h2⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hββ'⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨(le_max_left _ _).trans_lt h1, h2⟩)⟩
    refine ⟨V, hV_eq₁, fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> rw [hunion] at ht <;>
      rcases ht with ht1 | ht2
    · exact (((hV₁_smooth t ht1).contMDiffAt (isOpen_Ioo.mem_nhds ht1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht1)
          fun s hs ↦ congrArg (TotalSpace.mk' E (δ s)) (hV_eq₁ hs))).contMDiffWithinAt
    · have ht2' : t ∈ Ioo α' β' := ⟨(le_max_right _ _).trans_lt ht2.1, ht2.2⟩
      exact (((hV₂_smooth t ht2').contMDiffAt (isOpen_Ioo.mem_nhds ht2')).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht2)
          fun s hs ↦ congrArg (TotalSpace.mk' E (δ s)) (hV_eq₂ hs))).contMDiffWithinAt
    · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht1) hV_eq₁)]
      exact hV₁_par t ht1
    · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht2) hV_eq₂)]
      exact hV₂_par t ⟨(le_max_right _ _).trans_lt ht2.1, ht2.2⟩

/-- **Existence of smooth parallel sections on an open neighborhood `(α, β)` of `[a, b]`** inside an
open-interval geodesic `δ` on `(c, d)`. -/
theorem exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo
    {δ : ℝ → M} {c d a b : ℝ} (hδ : IsGeodesicCurveOn I δ (Ioo c d))
    (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo c d) (v : TangentSpace I (δ a)) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ Ioo α β ⊆ Ioo c d ∧ ∃ V : ∀ t, TangentSpace I (δ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Ioo α β) ∧
      ∀ t ∈ Ioo α β, alongCurve (leviCivitaConnection I M) δ V t = 0 := by
  let S : Set ℝ := {y ∈ Icc a b | ∃ α β : ℝ, α < a ∧ y < β ∧ Ioo α β ⊆ Ioo c d ∧
    ∃ V : ∀ t, TangentSpace I (δ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Ioo α β) ∧
      ∀ t ∈ Ioo α β, alongCurve (leviCivitaConnection I M) δ V t = 0}
  obtain ⟨ε₀, hε₀_pos, hε₀_sub, P₀, hP₀_a, -, hP₀_smooth, hP₀_par⟩ :=
    exists_local_parallelLinearMap_Ioo hδ (hsub ⟨le_rfl, hab⟩)
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, a - ε₀, a + ε₀, by linarith, by linarith, hε₀_sub,
    (P₀ · v), hP₀_a v, hP₀_smooth v, hP₀_par v⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hy ↦ hy.1.2⟩
  set y₀ := sSup S
  have ha_le_y₀ : a ≤ y₀ := le_csSup hS_bdd haS
  have hy₀_le_b : y₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ hy ↦ hy.1.2
  obtain ⟨ε₁, hε₁_pos, hε₁_sub, P₁, -, hP₁_surj, hP₁_smooth, hP₁_par⟩ :=
    exists_local_parallelLinearMap_Ioo hδ (hsub ⟨ha_le_y₀, hy₀_le_b⟩)
  obtain ⟨y, hyS, hy_gt⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp (by linarith : y₀ - ε₁ / 2 < y₀)
  have hy_le_y₀ : y ≤ y₀ := le_csSup hS_bdd hyS
  obtain ⟨hy_Icc, α, β, hα_lt_a, hy_lt_β, hαβ_sub, V₁, hV₁_a, hV₁_smooth, hV₁_par⟩ := hyS
  have hy_in_1 : y ∈ Ioo α β := ⟨hα_lt_a.trans_le hy_Icc.1, hy_lt_β⟩
  have hy_in_2 : y ∈ Ioo (y₀ - ε₁) (y₀ + ε₁) := ⟨by linarith, by linarith⟩
  obtain ⟨w₀, hw₀⟩ := hP₁_surj y hy_in_2 (V₁ y)
  obtain ⟨V, hV_eq₁, hV_smooth, hV_par⟩ := glue_parallelSection_Ioo hδ hαβ_sub hy_in_1 hy_in_2
    hV₁_smooth hV₁_par hw₀ (hP₁_smooth w₀) (hP₁_par w₀)
  have hsub_glued : Ioo α (max β (y₀ + ε₁)) ⊆ Ioo c d := fun t ht ↦ by
    rcases lt_or_ge t β with htb | hbt
    · exact hαβ_sub ⟨ht.1, htb⟩
    · have hmax := ht.2
      have ht_lt : t < y₀ + ε₁ := by
        rcases le_or_gt β (y₀ + ε₁) with hle | hgt
        · rwa [max_eq_right hle] at hmax
        · exact absurd (hmax.trans_le (max_eq_left hgt.le).le) (not_lt.mpr hbt)
      exact hε₁_sub ⟨by linarith [hy_in_1.2, hy_in_2.1], ht_lt⟩
  have hV_a : V a = v := (hV_eq₁ ⟨hα_lt_a, hy_Icc.1.trans_lt hy_lt_β⟩).trans hV₁_a
  have hy₀_eq_b : y₀ = b := by
    by_contra hne
    have hy'_gt : y₀ < min b (y₀ + ε₁ / 2) := lt_min (lt_of_le_of_ne hy₀_le_b hne) (by linarith)
    exact not_le_of_gt hy'_gt <| le_csSup hS_bdd
      ⟨⟨ha_le_y₀.trans hy'_gt.le, min_le_left _ _⟩, α, max β (y₀ + ε₁), hα_lt_a,
        (min_le_right _ _).trans_lt
          ((by linarith : y₀ + ε₁ / 2 < y₀ + ε₁).trans_le (le_max_right _ _)),
        hsub_glued, V, hV_a, hV_smooth, hV_par⟩
  exact ⟨α, max β (y₀ + ε₁), hα_lt_a,
    by rw [← hy₀_eq_b]; exact (by linarith : y₀ < y₀ + ε₁).trans_le (le_max_right _ _),
    hsub_glued, V, hV_a, hV_smooth, hV_par⟩

/-- **Existence of smooth parallel sections along a geodesic segment** `γ` on `[a, b]` (`a ≤ b`). -/
theorem IsGeodesicCurveOn.exists_parallelSection_Icc
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) t = 0 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun t ↦ tangentSpaceCast I (γ a) (γ t) v,
      eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v), ?_, fun t ht ↦ ?_⟩
    · rw [Icc_self]; exact (contMDiffOn_const (c := TotalSpace.mk' E (γ a) v)).congr fun t ht ↦ by
        rw [mem_singleton_iff] at ht; subst ht
        exact TotalSpace.ext rfl (TauCeti.heq_tangentSpaceCast rfl v)
    · rw [Icc_self, mem_singleton_iff] at ht; subst ht
      refine alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ fun hu ↦ ?_
      rw [Icc_self] at hu
      exact one_ne_zero (hu.eq_deriv _ (hasDerivWithinAt_id t {t})
        ((hasDerivWithinAt_const t {t} t).congr (fun _ hx ↦ mem_singleton_iff.mp hx) rfl))
  · obtain ⟨c, hc, d, hd, δ, hδ, heq⟩ :=
      (hγ.mono isOpen_Ioo.uniqueDiffOn Ioo_subset_Icc_self)
        |>.exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab_lt hγ.continuousOn
    have hsub : Icc a b ⊆ Ioo c d := fun t ht ↦ ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩
    let vδ : TangentSpace I (δ a) := tangentSpaceCast I (γ a) (δ a) v
    obtain ⟨α, β, hα, hβ, -, Vδ, hVδ_a, hVδ_smooth, hVδ_par⟩ :=
      exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo hδ hab hsub vδ
    have hIcc_sub : Icc a b ⊆ Ioo α β := fun t ht ↦ ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
    refine ⟨fun t ↦ tangentSpaceCast I (δ t) (γ t) (Vδ t), ?_,
      (hVδ_smooth.mono hIcc_sub).congr fun t ht ↦
        TotalSpace.ext (heq ht).symm (TauCeti.heq_tangentSpaceCast (heq ht) (Vδ t)),
      fun t ht ↦ ?_⟩
    · dsimp only; rw [hVδ_a]
      exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (heq ⟨le_rfl, hab⟩) vδ).trans
        (TauCeti.heq_tangentSpaceCast (heq ⟨le_rfl, hab⟩).symm v))
    · have ht_in : t ∈ Ioo α β := hIcc_sub ht
      have hcoord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) δ Vδ (δ t)) univ t :=
        (diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hVδ_smooth ht_in).differentiableWithinAt
      have hwithin_δ : alongCurveWithin (leviCivitaConnection I M) δ Vδ (Icc a b) t = 0 := by
        rw [alongCurveWithin_subset _ δ Vδ (subset_univ _) (uniqueDiffOn_Icc hab_lt t ht) hcoord
          (((contMDiffAt_extChartAt' (mem_chart_source H (δ t))).comp t
            (hδ.contMDiffOn_infty.contMDiffAt (isOpen_Ioo.mem_nhds (hsub ht)))).contDiffAt
            |>.differentiableAt (by simp)).differentiableWithinAt,
          alongCurveWithin_univ, hVδ_par t ht_in]
      exact alongCurveWithin_tangentSpaceCast_eq_zero _ heq ht hwithin_δ

/-- Canonical smooth parallel section along a geodesic `γ` on `[a, b]` (`a ≤ b`) from `v`. -/
def geodesicParallelSection {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hab : a ≤ b) (v : TangentSpace I (γ a)) (t : ℝ) : TangentSpace I (γ t) :=
  (hγ.exists_parallelSection_Icc hab v).choose t

/-- At the initial endpoint `a`, `geodesicParallelSection` equals the initial vector `v`. -/
@[simp, grind =] theorem geodesicParallelSection_apply_left {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    geodesicParallelSection hγ hab v a = v := (hγ.exists_parallelSection_Icc hab v).choose_spec.1

/-- `geodesicParallelSection` lifts to a `C^∞` curve into the tangent bundle on `[a, b]`. -/
theorem contMDiffOn_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (geodesicParallelSection hγ hab v t)) (Icc a b) :=
  (hγ.exists_parallelSection_Icc hab v).choose_spec.2.1

/-- `geodesicParallelSection` is Levi–Civita parallel along `γ` on `[a, b]`. -/
theorem alongCurveWithin_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    alongCurveWithin (leviCivitaConnection I M) γ (geodesicParallelSection hγ hab v)
      (Icc a b) t = 0 := (hγ.exists_parallelSection_Icc hab v).choose_spec.2.2 t ht

/-- Uniqueness of parallel sections along a geodesic segment `[a, b]` (`a ≤ b`). -/
theorem eq_geodesicParallelSection_of_alongCurveWithin_eq_zero {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) {v : TangentSpace I (γ a)}
    {W : ∀ t, TangentSpace I (γ t)}
    (hW_coord : ∀ t ∈ Icc a b,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc a b) t)
    (hW_par : ∀ t ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ W (Icc a b) t = 0)
    (hWa : W a = v) {t : ℝ} (ht : t ∈ Icc a b) : W t = geodesicParallelSection hγ hab v t :=
  (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurveWithin_eq_zero
    isPreconnected_Icc hγ.mdifferentiableOn hW_coord
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hab v) hs)
    hW_par (fun _ hs ↦ alongCurveWithin_geodesicParallelSection hγ hab v hs)
    ⟨le_rfl, hab⟩ ht (hWa.trans (geodesicParallelSection_apply_left hγ hab v).symm)

/-- Parallel sections along a geodesic segment preserve pointwise inner products on `[a, b]`. -/
theorem inner_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v w : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪geodesicParallelSection hγ hab v t, geodesicParallelSection hγ hab w t⟫_ℝ = ⟪v, w⟫_ℝ := by
  have hconst := (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
    isPreconnected_Icc hγ.mdifferentiableOn
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hab v) hs)
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hab w) hs)
    (fun _ hs ↦ alongCurveWithin_geodesicParallelSection hγ hab v hs)
    (fun _ hs ↦ alongCurveWithin_geodesicParallelSection hγ hab w hs) ht ⟨le_rfl, hab⟩
  rwa [geodesicParallelSection_apply_left, geodesicParallelSection_apply_left] at hconst

/-- Parallel sections along a geodesic segment preserve norms pointwise on `[a, b]`. -/
@[simp, grind =] theorem norm_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) : ‖geodesicParallelSection hγ hab v t‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using inner_geodesicParallelSection hγ hab v v ht

/-- Additivity of `geodesicParallelSection` in the initial tangent vector on `[a, b]`. -/
theorem geodesicParallelSection_add {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v w : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) : geodesicParallelSection hγ hab (v + w) t =
      geodesicParallelSection hγ hab v t + geodesicParallelSection hγ hab w t := by
  have hcoord (u : TangentSpace I (γ a)) (s : ℝ) (hs : s ∈ Icc a b) :=
    diffWithin_sectionCoord_of_contMDiffOn (contMDiffOn_geodesicParallelSection hγ hab u) hs
  exact (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ hab
    (fun s hs ↦ by rw [sectionCoord_fun_add]; exact (hcoord v s hs).add (hcoord w s hs))
    (fun s hs ↦ by
      rw [alongCurveWithin_add _ γ _ _ _ (hcoord v s hs) (hcoord w s hs),
        alongCurveWithin_geodesicParallelSection hγ hab v hs,
        alongCurveWithin_geodesicParallelSection hγ hab w hs, add_zero])
    (by rw [geodesicParallelSection_apply_left, geodesicParallelSection_apply_left]) ht).symm

/-- Scalar homogeneity of `geodesicParallelSection` in the initial tangent vector on `[a, b]`. -/
theorem geodesicParallelSection_smul {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (c : ℝ) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    geodesicParallelSection hγ hab (c • v) t = c • geodesicParallelSection hγ hab v t := by
  have hcoord (s : ℝ) (hs : s ∈ Icc a b) :=
    diffWithin_sectionCoord_of_contMDiffOn (contMDiffOn_geodesicParallelSection hγ hab v) hs
  exact (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ hab
    (fun s hs ↦ by
      rw [sectionCoord_fun_smul γ _ (fun _ ↦ c) (γ s)]
      exact (differentiableWithinAt_const c).smul (hcoord s hs))
    (fun s hs ↦ by
      rw [alongCurveWithin_const_smul, alongCurveWithin_geodesicParallelSection hγ hab v hs,
        smul_zero])
    (by rw [geodesicParallelSection_apply_left]) ht).symm

/-- Parallel transport of the zero initial vector vanishes identically on `[a, b]`. -/
@[simp, grind =] theorem geodesicParallelSection_zero {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    geodesicParallelSection hγ hab 0 t = 0 := by
  simpa using geodesicParallelSection_smul hγ hab 0 0 ht

end ParallelTransport
end TauCeti.Manifold

/-! ### Orthogonal-group fixed points, orthogonal-complement determinants, and orientation signs -/

/-! ### Domain-authentic Euclidean witnesses and parity sharpness -/

end
