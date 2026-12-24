-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Defs
import CosmicBackreaction.External.PaperLib.Geometry.Riemannian.ObataRigidityExtra
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Distance
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Laplacian
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

@[expose] public section

/-!
# Proof of `Obata1962`

Proves `CosmicBackreaction.Obata1962` from Obata's sphere rigidity theorem
`TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq`.
-/

open Bundle Filter Manifold Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CosmicBackreaction

section CoordinateBridge

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y]
  (h : Metric3 Y)

private abbrev stdBasis : Basis (Fin 3) ℝ Coord3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private lemma stdBasis_apply (i : Fin 3) : stdBasis i = e i := by
  ext j
  simp [stdBasis, e, EuclideanSpace.basisFun_apply]

private def coordFrame (x : Y) (i : Fin 3) : Π z : Y, TangentSpace (𝓡 3) z :=
  (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).localFrame stdBasis i

private lemma coordFrame_eq_symmL (x : Y) (z : Y) (i : Fin 3) :
    coordFrame x i z =
      (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).symmL ℝ z (stdBasis i) := by
  rw [coordFrame, ← TauCeti.Manifold.symmL_basis_eq_localFrame stdBasis i]

private lemma coordFrame_eq_mfderiv_chart_symm (x : Y) {z : Y}
    (hz : z ∈ (chartAt Coord3 x).source) (i : Fin 3) :
    coordFrame x i z =
      mfderiv (𝓡 3) (𝓡 3) (chartAt Coord3 x).symm (chartAt Coord3 x z) (e i) := by
  rw [coordFrame_eq_symmL x z i, stdBasis_apply]
  have h2 := congrArg (fun L : Coord3 →L[ℝ] TangentSpace (𝓡 3) z ↦ L (e i))
    (TangentBundle.symmL_trivializationAt (I := 𝓡 3) (x₀ := x) (x := z) hz)
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    Set.range_id, mfderivWithin_univ] at h2
  exact h2

private lemma inner_coordFrame_eq_coeff (x : Y) {z : Y}
    (hz : z ∈ (chartAt Coord3 x).source) (i j : Fin 3) :
    letI : RiemannianBundle (fun y : Y ↦ TangentSpace (𝓡 3) y) := ⟨h.toRiemannianMetric⟩
    inner ℝ (coordFrame x i z) (coordFrame x j z) =
      h.coeff x (chartAt Coord3 x z) i j := by
  let _ : RiemannianBundle (fun y : Y ↦ TangentSpace (𝓡 3) y) := ⟨h.toRiemannianMetric⟩
  change h.inner z (coordFrame x i z) (coordFrame x j z) = h.coeff x (chartAt Coord3 x z) i j
  rw [coordFrame_eq_mfderiv_chart_symm x hz i, coordFrame_eq_mfderiv_chart_symm x hz j]
  simp only [Metric3.coeff, components, Matrix.of_apply]
  have hcongr : ∀ a b : Y, a = b → ∀ u v : Coord3, h.inner a u v = h.inner b u v := by
    rintro a _ rfl u v; rfl
  exact hcongr z _ ((chartAt Coord3 x).left_inv hz).symm _ _

private lemma mvfderiv_coordFrame_eq_partialCoord (x : Y) {z : Y}
    (hz : z ∈ (chartAt Coord3 x).source) (u : Y → ℝ) (i : Fin 3) :
    mvfderiv (𝓡 3) u z (coordFrame x i z) = partialCoord i (inChart u x) (chartAt Coord3 x z) := by
  have hf := TauCeti.fderivWithin_comp_extChartAt_symm (I := 𝓡 3) (f := u) (x := z) x
    (by simpa using hz)
  have hf_app := congrArg (fun L : Coord3 →L[ℝ] ℝ ↦ L (stdBasis i)) hf
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at hf_app
  have hsymm : (tangentCoordChange (𝓡 3) x z z : Coord3 →L[ℝ] Coord3) (stdBasis i) =
      (coordFrame x i z : Coord3) := by
    have hcore := congrArg (fun L : Coord3 →L[ℝ] Coord3 ↦ L (stdBasis i))
      (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 3) (b₀ := x) (b := z) hz)
    exact hcore.symm.trans (coordFrame_eq_symmL x z i).symm
  have hcomp :
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u z ∘L tangentCoordChange (𝓡 3) x z z : Coord3 →L[ℝ] ℝ)
        (stdBasis i)) =
      mvfderiv (𝓡 3) u z (coordFrame x i z) := by
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u z (tangentCoordChange (𝓡 3) x z z (stdBasis i)) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u z (coordFrame x i z)
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u z) hsymm
  rw [hcomp] at hf_app
  change mvfderiv (𝓡 3) u z (coordFrame x i z) = fderiv ℝ (inChart u x) (chartAt Coord3 x z) (e i)
  rw [← stdBasis_apply]
  exact hf_app.symm

private lemma hessian_tauceti_eq_metric3_hessian
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : Y) (i j : Fin 3) :
    letI : RiemannianBundle (fun y : Y ↦ TangentSpace (𝓡 3) y) := ⟨h.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡 3) ∞ Coord3 (fun y : Y ↦ TangentSpace (𝓡 3) y) :=
      Bundle.instIsContMDiffRiemannianBundle h
    letI : IsContMDiffRiemannianBundle (𝓡 3) 1 Coord3 (fun y : Y ↦ TangentSpace (𝓡 3) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    TauCeti.Manifold.hessian (𝓡 3) f x (coordFrame x i x) (coordFrame x j x) =
      h.hessian f x (here x) i j := by
  let _ : RiemannianBundle (fun y : Y ↦ TangentSpace (𝓡 3) y) := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ Coord3 (fun y : Y ↦ TangentSpace (𝓡 3) y) :=
    Bundle.instIsContMDiffRiemannianBundle h
  let _ : IsContMDiffRiemannianBundle (𝓡 3) 1 Coord3 (fun y : Y ↦ TangentSpace (𝓡 3) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : IsManifold (𝓡 3) ((∞ : ℕ∞ω) + 1) Y := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold (𝓡 3) ((1 : ℕ∞ω) + 1) Y := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold (𝓡 3) (minSmoothness ℝ 2) Y := IsManifold.of_le (n := ∞) (by simp)
  have hx : x ∈ (chartAt Coord3 x).source := mem_chart_source Coord3 x
  have hbase : x ∈ (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet]
  have hX_cont (k : Fin 3) : ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Coord3)) ∞
      (fun z ↦ TotalSpace.mk' Coord3 z (coordFrame x k z))
      (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).baseSet := by
    let _ : ContMDiffVectorBundle ∞ Coord3 (TangentSpace (𝓡 3) : Y → Type _) (𝓡 3) :=
      TangentBundle.contMDiffVectorBundle
    exact (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).contMDiffOn_localFrame_baseSet
      (n := ∞) stdBasis k
  have hX_diff (k : Fin 3) {z : Y} (hz : z ∈ (chartAt Coord3 x).source) :
      MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Coord3))
        (fun y ↦ TotalSpace.mk' Coord3 y (coordFrame x k y)) z := by
    have hzb : z ∈ (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hz
    exact ((hX_cont k z hzb).contMDiffAt
      ((trivializationAt Coord3 (TangentSpace (𝓡 3)) x).open_baseSet.mem_nhds hzb)).mdifferentiableAt
      (by simp)
  have hgrad_diff : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Coord3))
      (fun y ↦ TotalSpace.mk' Coord3 y (TauCeti.Manifold.mgradient (𝓡 3) f y)) x :=
    TauCeti.Manifold.mdifferentiableAt_mgradient ((hf.of_le (by simp)) x)
  have hprod := (CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := 𝓡 3) (M := Y)).mvfderiv_inner_eq
    (coordFrame x i) hgrad_diff (hX_diff j hx)
  have hsymm_mem : ∀ᶠ y in 𝓝 (here x), (chartAt Coord3 x).symm y ∈ (chartAt Coord3 x).source ∧
      y ∈ (chartAt Coord3 x).target := by
    have hsymm_cont : ContinuousAt (chartAt Coord3 x).symm (here x) :=
      (chartAt Coord3 x).continuousOn_symm.continuousAt
        ((chartAt Coord3 x).open_target.mem_nhds ((chartAt Coord3 x).map_source hx))
    have hx_symm : (chartAt Coord3 x).symm (here x) ∈ (chartAt Coord3 x).source := by
      simp [here, (chartAt Coord3 x).left_inv hx]
    exact Filter.inter_mem
      (hsymm_cont.preimage_mem_nhds ((chartAt Coord3 x).open_source.mem_nhds hx_symm))
      ((chartAt Coord3 x).open_target.mem_nhds ((chartAt Coord3 x).map_source hx))
  have hlhs : mvfderiv (𝓡 3) (fun y ↦ inner ℝ (TauCeti.Manifold.mgradient (𝓡 3) f y) (coordFrame x j y))
      x (coordFrame x i x) = partialCoord i (partialCoord j (inChart f x)) (here x) := by
    rw [mvfderiv_coordFrame_eq_partialCoord x hx _ i]
    have hev2 : inChart (fun y ↦ inner ℝ (TauCeti.Manifold.mgradient (𝓡 3) f y) (coordFrame x j y)) x
        =ᶠ[𝓝 (here x)] partialCoord j (inChart f x) := by
      filter_upwards [hsymm_mem] with y ⟨hy_src, hy_tgt⟩
      have h2 : inner ℝ (TauCeti.Manifold.mgradient (𝓡 3) f ((chartAt Coord3 x).symm y))
          (coordFrame x j ((chartAt Coord3 x).symm y)) =
          partialCoord j (inChart f x) (chartAt Coord3 x ((chartAt Coord3 x).symm y)) := by
        rw [TauCeti.Manifold.inner_mgradient, mvfderiv_coordFrame_eq_partialCoord x hy_src f j]
      simpa [inChart, (chartAt Coord3 x).right_inv hy_tgt] using h2
    change partialCoord i _ (here x) = partialCoord i _ (here x)
    simp only [partialCoord, hev2.fderiv_eq]
  have hkoszul (k : Fin 3) :
      2 * inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 3) Y (coordFrame x j) x (coordFrame x i x))
        (coordFrame x k x) =
      partialCoord i (fun z ↦ h.coeff x z k j) (here x) +
      partialCoord j (fun z ↦ h.coeff x z i k) (here x) -
      partialCoord k (fun z ↦ h.coeff x z i j) (here x) := by
    have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul (I := 𝓡 3) (M := Y)
      (hX_diff i hx) (hX_diff j hx) (hX_diff k hx)
    rw [hk, TauCeti.Manifold.koszul_apply]
    have hbr_ij : VectorField.mlieBracket (𝓡 3) (coordFrame x i) (coordFrame x j) x = 0 :=
      TauCeti.Manifold.mlieBracket_localFrame_trivializationAt stdBasis x (by simp) i j
    have hbr_jk : VectorField.mlieBracket (𝓡 3) (coordFrame x j) (coordFrame x k) x = 0 :=
      TauCeti.Manifold.mlieBracket_localFrame_trivializationAt stdBasis x (by simp) j k
    have hbr_ik : VectorField.mlieBracket (𝓡 3) (coordFrame x i) (coordFrame x k) x = 0 :=
      TauCeti.Manifold.mlieBracket_localFrame_trivializationAt stdBasis x (by simp) i k
    simp only [hbr_ij, hbr_jk, hbr_ik, inner_zero_left, add_zero, sub_zero]
    have hderiv_g (a b d : Fin 3) :
        mvfderiv (𝓡 3) (fun y ↦ inner ℝ (coordFrame x b y) (coordFrame x d y)) x (coordFrame x a x) =
        partialCoord a (fun z ↦ h.coeff x z b d) (here x) := by
      rw [mvfderiv_coordFrame_eq_partialCoord x hx _ a]
      have hev_g : inChart (fun y ↦ inner ℝ (coordFrame x b y) (coordFrame x d y)) x
          =ᶠ[𝓝 (here x)] (fun z ↦ h.coeff x z b d) := by
        filter_upwards [hsymm_mem] with y ⟨hy_src, hy_tgt⟩
        simp only [inChart, Function.comp_apply, inner_coordFrame_eq_coeff h x hy_src b d,
          (chartAt Coord3 x).right_inv hy_tgt]
      change partialCoord a _ (here x) = partialCoord a _ (here x)
      simp only [partialCoord, hev_g.fderiv_eq]
    rw [hderiv_g i j k, hderiv_g j k i, hderiv_g k i j]
    have hsym (a b : Fin 3) : (fun z ↦ h.coeff x z a b) = (fun z ↦ h.coeff x z b a) := by
      funext z
      simp only [Metric3.coeff, components, Matrix.of_apply]
      exact h.symm _ _ _
    rw [hsym j k, hsym k i]
  let B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).basisAt stdBasis hbase
  have hB_eq (l : Fin 3) : B l = coordFrame x l x :=
    ((trivializationAt Coord3 (TangentSpace (𝓡 3)) x).localFrame_apply_of_mem_baseSet
      stdBasis hbase (i := l)).symm
  let w : TangentSpace (𝓡 3) x :=
    CovariantDerivative.leviCivitaConnection (𝓡 3) Y (coordFrame x j) x (coordFrame x i x)
  have hw_expand : w = ∑ l, B.repr w l • coordFrame x l x := by
    conv_lhs => rw [← B.sum_repr w]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hB_eq]
  let G : Mat3 := h.coeff x (here x)
  have hG_gram : G = Matrix.gram ℝ (fun l ↦ B l) := by
    ext a b
    rw [Matrix.gram_apply, hB_eq a, hB_eq b, inner_coordFrame_eq_coeff h x hx a b]
    rfl
  have hG_posdef : G.PosDef := by
    rw [hG_gram]
    exact Matrix.posDef_gram_of_linearIndependent B.linearIndependent
  have hG_inv_mul : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_posdef.det_pos.ne')
  have hcoeff_w (l : Fin 3) : B.repr w l = christoffel (h.coeff x) l i j (here x) := by
    have hinner_w (k : Fin 3) :
        inner ℝ w (coordFrame x k x) = ∑ m, B.repr w m * G m k := by
      conv_lhs => rw [hw_expand]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_smul_left, inner_coordFrame_eq_coeff h x hx m k]
      rfl
    have hmul : ∑ k, G⁻¹ l k * inner ℝ w (coordFrame x k x) = B.repr w l := by
      simp_rw [hinner_w, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ m, ∑ k, G⁻¹ l k * (B.repr w m * G m k) =
          B.repr w m * (G⁻¹ * G) l m := by
        intro m
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hGsym : G m k = G k m := by
          simp only [G, Metric3.coeff, components, Matrix.of_apply]
          exact h.symm _ _ _
        rw [hGsym]; ring
      simp_rw [h1, hG_inv_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hmul]
    simp only [christoffel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hkoszul k
    have hhalf : inner ℝ w (coordFrame x k x) =
        (partialCoord i (fun z ↦ h.coeff x z k j) (here x) +
         partialCoord j (fun z ↦ h.coeff x z i k) (here x) -
         partialCoord k (fun z ↦ h.coeff x z i j) (here x)) / 2 := by
      linarith
    rw [hhalf]; ring
  have hterm2 : inner ℝ (TauCeti.Manifold.mgradient (𝓡 3) f x) w =
      ∑ l, christoffel (h.coeff x) l i j (here x) * partialCoord l (inChart f x) (here x) := by
    rw [TauCeti.Manifold.inner_mgradient, hw_expand, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, hcoeff_w l, mvfderiv_coordFrame_eq_partialCoord x hx f l]
    rfl
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient]
  change inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 3) Y
      (TauCeti.Manifold.mgradient (𝓡 3) f) x (coordFrame x i x)) (coordFrame x j x) =
    partialCoord i (partialCoord j (inChart f x)) (here x) -
      ∑ k, christoffel (h.coeff x) k i j (here x) * partialCoord k (inChart f x) (here x)
  linarith [hprod, hlhs, hterm2]

end CoordinateBridge

private lemma exists_isometry_sphere_of_finrank_eq
    {n m : ℕ} (hnm : n = m) {r : ℝ} (hr : 0 < r)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y]
    [RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 3) x)]
    (Ψ : TauCeti.RiemannianIsometry (𝓡 3) (𝓡 n) Y
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr))) :
    Nonempty (TauCeti.RiemannianIsometry (𝓡 3) (𝓡 m) Y
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) r hr))) := by
  subst hnm
  exact ⟨Ψ⟩

private lemma hessian_eq_of_metric3_hessian_eq
    {Y : Type} [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y]
    (h : Metric3 Y) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (hhess : ∀ y, h.hessian f y (here y) = (-(c ^ 2) * f y) • h.coeff y (here y)) :
    letI : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡 3) ∞ Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
      Bundle.instIsContMDiffRiemannianBundle h
    letI : IsContMDiffRiemannianBundle (𝓡 3) 1 Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∀ (x : Y) (v w : TangentSpace (𝓡 3) x),
      TauCeti.Manifold.hessian (𝓡 3) f x v w = -(c ^ 2) * f x * inner ℝ v w := by
  let _ : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
    Bundle.instIsContMDiffRiemannianBundle h
  let _ : IsContMDiffRiemannianBundle (𝓡 3) 1 Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x v w
  have hx : x ∈ (chartAt Coord3 x).source := mem_chart_source Coord3 x
  have hbase : x ∈ (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet]
  let B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    (trivializationAt Coord3 (TangentSpace (𝓡 3)) x).basisAt stdBasis hbase
  have hB_eq (l : Fin 3) : B l = coordFrame x l x :=
    ((trivializationAt Coord3 (TangentSpace (𝓡 3)) x).localFrame_apply_of_mem_baseSet
      stdBasis hbase (i := l)).symm
  have hv : v = ∑ i, B.repr v i • coordFrame x i x := by
    conv_lhs => rw [← B.sum_repr v]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hB_eq]
  have hw : w = ∑ j, B.repr w j • coordFrame x j x := by
    conv_lhs => rw [← B.sum_repr w]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB_eq]
  rw [hv, hw, ← ModelWithCorners.hessianForm_apply]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum, ModelWithCorners.hessianForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessian_tauceti_eq_metric3_hessian h hf x j i]
  have hmat := congrFun (congrFun (hhess x) j) i
  simp only [Matrix.smul_apply, smul_eq_mul] at hmat
  rw [hmat, inner_coordFrame_eq_coeff h x hx j i]
  simp only [here]
  ring

private lemma pullback_inner_of_riemannianIsometry_withMetric
    {Y Z : Type} [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y]
    [TopologicalSpace Z] [ChartedSpace Coord3 Z] [IsManifold (𝓡 3) ∞ Z]
    (h : Metric3 Y)
    (gZ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ Coord3 (fun p : Z ↦ TangentSpace (𝓡 3) p))
    (Ψ : letI : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      TauCeti.RiemannianIsometry (𝓡 3) (𝓡 3) Y (TauCeti.WithMetric gZ)) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z, ∀ (x : Y) (v w : TangentSpace (𝓡 3) x),
      h.inner x v w =
        gZ.inner (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v) (mfderiv (𝓡 3) (𝓡 3) Φ x w) := by
  let _ : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
  let Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z := Ψ.toDiffeomorph.trans (TauCeti.WithMetric.diffeomorph gZ ∞)
  have hΦ_eq : (Φ : Y → Z) = TauCeti.WithMetric.ofWithMetric ∘ Ψ := by
    funext y
    simp [Φ, TauCeti.WithMetric.coe_diffeomorph]
  refine ⟨Φ, fun x v w ↦ ?_⟩
  have hcongr : ∀ {f g : Y → Z}, f = g →
      gZ.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
      gZ.inner (g x) (mfderiv (𝓡 3) (𝓡 3) g x v) (mfderiv (𝓡 3) (𝓡 3) g x w) := by
    rintro f _ rfl; rfl
  rw [hcongr hΦ_eq]
  have hisom := Ψ.inner_mfderiv x v w
  have hinner_wm : inner ℝ (mfderiv (𝓡 3) (𝓡 3) Ψ x v) (mfderiv (𝓡 3) (𝓡 3) Ψ x w) =
      gZ.inner (Ψ x).ofWithMetric
        (mfderiv (𝓡 3) (𝓡 3) TauCeti.WithMetric.ofWithMetric (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x v))
        (mfderiv (𝓡 3) (𝓡 3) TauCeti.WithMetric.ofWithMetric (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x w)) :=
    TauCeti.WithMetric.inner_def (Ψ x) _ _
  have hof_diff : MDifferentiableAt (𝓡 3) (𝓡 3) TauCeti.WithMetric.ofWithMetric (Ψ x) := by
    simpa [TauCeti.WithMetric.coe_diffeomorph] using
      (TauCeti.WithMetric.diffeomorph gZ ∞).contMDiff.mdifferentiable (by simp) (Ψ x)
  have hcomp : mfderiv (𝓡 3) (𝓡 3) (TauCeti.WithMetric.ofWithMetric ∘ Ψ) x =
      (mfderiv (𝓡 3) (𝓡 3) TauCeti.WithMetric.ofWithMetric (Ψ x)).comp
        (mfderiv (𝓡 3) (𝓡 3) Ψ x) :=
    mfderiv_comp x hof_diff (Ψ.mdifferentiableAt x)
  change inner ℝ v w =
    gZ.inner ((TauCeti.WithMetric.ofWithMetric ∘ Ψ) x)
      (mfderiv (𝓡 3) (𝓡 3) (TauCeti.WithMetric.ofWithMetric ∘ Ψ) x v)
      (mfderiv (𝓡 3) (𝓡 3) (TauCeti.WithMetric.ofWithMetric ∘ Ψ) x w)
  rw [← hisom, hinner_wm, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- **Obata's sphere rigidity theorem (1962, Theorem A)** for closed 3-manifolds, proved from
`TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq`. -/
theorem obata1962 (Y : Type) [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] (h : Metric3 Y) (f : Y → ℝ) (c : ℝ)
    (hc : 0 < c) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hnc : ∃ y z, f y ≠ f z)
    (hhess : ∀ y, h.hessian f y (here y) = (-(c ^ 2) * f y) • h.coeff y (here y)) :
    h.IsRoundSphere (1 / c) := by
  let _ : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
    Bundle.instIsContMDiffRiemannianBundle h
  let _ : IsContMDiffRiemannianBundle (𝓡 3) 1 Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : IsContinuousRiemannianBundle Coord3 (fun x : Y ↦ TangentSpace (𝓡 3) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 3) (n := ∞) (F := Coord3)
  let _ : MetricSpace Y := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 3) Y
  have hfin : Module.finrank ℝ Coord3 = 3 := finrank_euclideanSpace_fin
  have hn : 2 ≤ Module.finrank ℝ Coord3 := by omega
  have hk : 0 < c ^ 2 := sq_pos_of_pos hc
  have hhess_tc := hessian_eq_of_metric3_hessian_eq h hf c hhess
  obtain ⟨Ψ0⟩ := TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq
    (I := 𝓡 3) hn hk hf hnc hhess_tc
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Coord3 + 1))) =
      Module.finrank ℝ Coord3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Ψ⟩ := exists_isometry_sphere_of_finrank_eq hfin (one_div_pos.mpr (Real.sqrt_pos.mpr hk)) Ψ0
  obtain ⟨Φ, hΦ⟩ := pullback_inner_of_riemannianIsometry_withMetric h _ Ψ
  refine ⟨one_div_pos.mpr hc, Φ, fun x v w ↦ ?_⟩
  rw [hΦ x v w, TauCeti.sphereRoundMetricOfRadius_inner, Real.sqrt_sq hc.le,
    TauCeti.inner_tangentSpace_sphere]
  rfl

end CosmicBackreaction

end
