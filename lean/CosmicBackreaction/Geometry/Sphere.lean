-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.TensorBridge

@[expose] public section

/-!
# Conformally round metrics on `S³`

In the stereographic charts of Mathlib a metric `u(t)² g₀` is a multiple of the Euclidean one. Hessians and
curvature at the centre of the chart follow from two derivatives of the factor.
-/

noncomputable section

namespace CosmicBackreaction

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

/-- The last coordinate `t` on `S³`. -/
def height (p : Sphere3) : ℝ := (p : EuclideanSpace ℝ (Fin 4)) 3

namespace Sphere

/-! ## Metrics `W δ` on `ℝ³` -/

section Conformal

theorem partialCoord_entry {W : Coord3 → ℝ} (i l j : Fin 3) (y : Coord3) :
    partialCoord i (fun z ↦ (W z • (1 : Mat3)) l j) y = (1 : Mat3) l j * partialCoord i W y := by
  by_cases h : l = j
  · subst h
    have he : (fun z ↦ (W z • (1 : Mat3)) l l) = W := by funext z; simp
    rw [he, Matrix.one_apply_eq, one_mul]
  · have he : (fun z ↦ (W z • (1 : Mat3)) l j) = fun _ ↦ 0 := by funext z; simp [h]
    rw [he]; simp [h, partialCoord]

theorem inv_smul_one {a : ℝ} (ha : a ≠ 0) : (a • (1 : Mat3))⁻¹ = a⁻¹ • (1 : Mat3) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, one_mul]

/-- The Christoffel symbols of the metric `W δ`. -/
theorem christoffel_conformal {W : Coord3 → ℝ} {y : Coord3} (hW : W y ≠ 0) (k i j : Fin 3) :
    christoffel (fun z ↦ W z • 1) k i j y =
      ((1 : Mat3) k j * partialCoord i W y + (1 : Mat3) k i * partialCoord j W y -
        (1 : Mat3) i j * partialCoord k W y) / (2 * W y) := by
  unfold christoffel
  simp only [partialCoord_entry]
  simp only [inv_smul_one hW, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> field_simp

/-- The derivative of a quotient at a zero of the numerator. -/
theorem partialCoord_div {N V : Coord3 → ℝ} {y : Coord3} (hN : DifferentiableAt ℝ N y)
    (hV : DifferentiableAt ℝ V y) (h0 : N y = 0) (hy : V y ≠ 0) (a : Fin 3) :
    partialCoord a (fun z ↦ N z / V z) y = partialCoord a N y / V y := by
  have h := hN.hasFDerivAt.mul ((hasFDerivAt_inv hy).comp y hV.hasFDerivAt)
  have h' : (fun z ↦ N z / V z) = N * (fun x ↦ x⁻¹) ∘ V := by
    funext z; simp [div_eq_mul_inv]
  unfold partialCoord
  rw [h', h.fderiv]
  simp [h0, div_eq_inv_mul]

/-- The Ricci tensor of `W δ` at a critical point of `W` where the second derivatives of `W` are `2 b δ`. -/
theorem ricci_conformal {W : Coord3 → ℝ} {y : Coord3} {b : ℝ} (hW : ∀ z, W z ≠ 0)
    (hd : DifferentiableAt ℝ W y) (h1 : ∀ i, partialCoord i W y = 0)
    (hd' : ∀ i, DifferentiableAt ℝ (partialCoord i W) y)
    (h2 : ∀ a i, partialCoord a (partialCoord i W) y = 2 * b * (1 : Mat3) a i) (i j : Fin 3) :
    ricci (fun z ↦ W z • 1) i j y = -(4 * b / W y) * (1 : Mat3) i j := by
  have hc (k i j : Fin 3) : christoffel (fun z ↦ W z • 1) k i j = fun z ↦
      ((1 : Mat3) k j * partialCoord i W z + (1 : Mat3) k i * partialCoord j W z -
        (1 : Mat3) i j * partialCoord k W z) / (2 * W z) :=
    funext fun z ↦ christoffel_conformal (hW z) k i j
  have h0 (k i j : Fin 3) : christoffel (fun z ↦ W z • 1) k i j y = 0 := by
    rw [hc]; simp [h1]
  have hp (a k i j : Fin 3) : partialCoord a (christoffel (fun z ↦ W z • 1) k i j) y =
      ((1 : Mat3) k j * (2 * b * (1 : Mat3) a i) + (1 : Mat3) k i * (2 * b * (1 : Mat3) a j) -
        (1 : Mat3) i j * (2 * b * (1 : Mat3) a k)) / (2 * W y) := by
    have e1 := (((hd' i).hasFDerivAt.const_mul ((1 : Mat3) k j)).add
      ((hd' j).hasFDerivAt.const_mul ((1 : Mat3) k i))).sub
      ((hd' k).hasFDerivAt.const_mul ((1 : Mat3) i j))
    rw [hc]
    refine (partialCoord_div (N := fun z ↦ (1 : Mat3) k j * partialCoord i W z +
      (1 : Mat3) k i * partialCoord j W z - (1 : Mat3) i j * partialCoord k W z)
      (V := fun z ↦ 2 * W z) e1.differentiableAt (hd.const_mul 2) (by simp [h1])
      (mul_ne_zero two_ne_zero (hW y)) a).trans ?_
    congr 1
    refine (DFunLike.congr_fun e1.fderiv (e a)).trans ?_
    rw [← h2, ← h2, ← h2]
    rfl
  have := hW y
  simp only [ricci, h0, hp, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> field_simp <;> ring

theorem hasFDerivAt_normSq (y : Coord3) :
    HasFDerivAt (fun z : Coord3 ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
  (hasStrictFDerivAt_norm_sq y).hasFDerivAt

theorem inner_e (y : Coord3) (i : Fin 3) : inner ℝ y (e i) = y i := by
  simp [e, EuclideanSpace.inner_single_right]

theorem e_apply (a i : Fin 3) : (e a) i = (1 : Mat3) a i := by
  simp [e, Matrix.one_apply, eq_comm]

theorem inner_e_e (i j : Fin 3) : inner ℝ (e i) (e j) = (1 : Mat3) i j := by
  rw [inner_e, e_apply]

/-- The derivatives of a function of `‖y‖²`. -/
theorem partialCoord_radial {q q' : ℝ → ℝ} (hq : ∀ s, 0 ≤ s → HasDerivAt q (q' s) s) (i : Fin 3)
    (y : Coord3) : partialCoord i (fun z ↦ q (‖z‖ ^ 2)) y = q' (‖y‖ ^ 2) * (2 * y i) := by
  have h := (hq (‖y‖ ^ 2) (by positivity)).comp_hasFDerivAt y (hasFDerivAt_normSq y)
  refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
  simp [inner_e]

/-- The product of a function that is differentiable at `0` and a coordinate. -/
theorem hasFDerivAt_mul_coord {f : Coord3 → ℝ} (hf : DifferentiableAt ℝ f 0) (i : Fin 3) :
    HasFDerivAt (fun y ↦ f y * y i) (f 0 • (EuclideanSpace.proj i : Coord3 →L[ℝ] ℝ)) 0 := by
  have h := hf.hasFDerivAt.mul ((EuclideanSpace.proj i : Coord3 →L[ℝ] ℝ).hasFDerivAt (x := 0))
  refine HasFDerivAt.congr_fderiv h ?_
  ext v
  simp

/-- The Ricci tensor at the centre of a rotationally symmetric metric `q(‖y‖²) δ`. -/
theorem ricci_radial {W : Coord3 → ℝ} {q q' : ℝ → ℝ} (hWq : ∀ y, W y = q (‖y‖ ^ 2)) (hW : ∀ z, W z ≠ 0)
    (hq : ∀ s, 0 ≤ s → HasDerivAt q (q' s) s) (hq' : DifferentiableAt ℝ q' 0) (i j : Fin 3) :
    ricci (fun z ↦ W z • 1) i j 0 = -(4 * q' 0 / W 0) * (1 : Mat3) i j := by
  have hW' : W = fun z ↦ q (‖z‖ ^ 2) := funext hWq
  have hp (i : Fin 3) : partialCoord i W = fun y ↦ 2 * q' (‖y‖ ^ 2) * y i := by
    funext y; rw [hW', partialCoord_radial hq]; ring
  have hqd : DifferentiableAt ℝ (fun z : Coord3 ↦ 2 * q' (‖z‖ ^ 2)) 0 := by
    have h : DifferentiableAt ℝ q' (‖(0 : Coord3)‖ ^ 2) := by simpa using hq'
    exact (h.comp (0 : Coord3) (hasFDerivAt_normSq 0).differentiableAt).const_mul 2
  have hm (i : Fin 3) := hasFDerivAt_mul_coord hqd i
  refine ricci_conformal hW ?_ (fun i ↦ by rw [hp]; simp) (fun i ↦ ?_) (fun a i ↦ ?_) i j
  · rw [hW']
    exact ((hq _ (by positivity)).comp_hasFDerivAt (0 : Coord3) (hasFDerivAt_normSq 0)).differentiableAt
  · rw [hp]; exact (hm i).differentiableAt
  · rw [hp]
    refine (DFunLike.congr_fun (hm i).fderiv (e a)).trans ?_
    simp [e_apply]

/-- The trace-free part of a multiple of the metric vanishes. -/
theorem trace_free_smul_one {a l : ℝ} (ha : a ≠ 0) :
    (2 : ℝ) • (l • (1 : Mat3) - (1 / 3 * ∑ i, ∑ j, (a • (1 : Mat3))⁻¹ i j * (l • (1 : Mat3)) i j) •
      (a • (1 : Mat3))) = 0 := by
  have h : ∑ i, ∑ j, (a • (1 : Mat3))⁻¹ i j * (l • (1 : Mat3)) i j = 3 * (l / a) := by
    simp [inv_smul_one ha, Matrix.one_apply]
    field_simp
  rw [h, smul_smul, ← sub_smul]
  have : l - 1 / 3 * (3 * (l / a)) * a = 0 := by field_simp; ring
  rw [this, zero_smul, smul_zero]

end Conformal

/-! ## The stereographic charts -/

section Chart

/-- The space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The factor `4 / (‖y‖² + 4)` of the stereographic chart. -/
def factor (y : Coord3) : ℝ := 4 / (‖y‖ ^ 2 + 4)

theorem factor_pos (y : Coord3) : 0 < factor y := by unfold factor; positivity

theorem factor_zero : factor 0 = 1 := by norm_num [factor]

theorem norm_sq_eq (y : Coord3) : ‖y‖ ^ 2 + 4 = 4 / factor y := by
  unfold factor; field_simp

theorem contDiff_factor : ContDiff ℝ ∞ factor :=
  contDiff_const.div ((contDiff_norm_sq ℝ).add contDiff_const) fun y ↦ by positivity

theorem hasFDerivAt_factor (y : Coord3) :
    HasFDerivAt factor ((-(factor y ^ 2 / 2)) • innerSL ℝ y) y := by
  have hn : HasFDerivAt (fun z : Coord3 ↦ ‖z‖ ^ 2 + 4) (2 • innerSL ℝ y) y :=
    (hasFDerivAt_normSq y).add_const 4
  have h4 : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
  have h := ((hasDerivAt_inv h4).const_mul 4).comp_hasFDerivAt y hn
  have he : factor = (fun x : ℝ ↦ 4 * x⁻¹) ∘ fun z : Coord3 ↦ ‖z‖ ^ 2 + 4 := by
    funext z; simp [factor, div_eq_mul_inv]
  rw [he]
  refine HasFDerivAt.congr_fderiv h ?_
  ext v
  simp
  field_simp
  ring

theorem inner_self_sphere (p : Sphere3) : inner ℝ (p : E4) (p : E4) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]

/-- The parametrization `y ↦ f L y + (2 f - 1) p` of the sphere, `f = 4 / (‖y‖² + 4)`. -/
def param (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) (y : Coord3) : E4 := factor y • L y + (2 * factor y - 1) • p

/-- The inverse of the chart at `p`, as a map into `ℝ⁴`. -/
theorem exists_chart_formula (p : Sphere3) : (chartAt Coord3 p).target = univ ∧
    ∃ L : Coord3 →ₗᵢ[ℝ] E4, (∀ y, inner ℝ (L y) (p : E4) = 0) ∧
      ∀ y, (((chartAt Coord3 p).symm y : Sphere3) : E4) = param L p y := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hc : chartAt Coord3 p = stereographic' 3 (-p) := rfl
  rw [hc]
  refine ⟨stereographic'_target _, ?_⟩
  let U : (Submodule.span ℝ {((-p : Sphere3) : E4)})ᗮ ≃ₗᵢ[ℝ] Coord3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere (-p))).repr
  refine ⟨(Submodule.span ℝ {((-p : Sphere3) : E4)})ᗮ.subtypeₗᵢ.comp U.symm.toLinearIsometry, ?_, ?_⟩
  · intro y
    have h : inner ℝ ((U.symm y : _) : E4) (-(p : E4)) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm y).2
    rw [inner_neg_right, neg_eq_zero] at h
    exact h
  · intro y
    refine (stereographic'_symm_apply (-p) y).trans ?_
    have hn : ‖(U.symm y : E4)‖ = ‖y‖ := U.symm.norm_map y
    have key (w v : E4) (hw : ‖w‖ = ‖y‖) (hv : v = -(p : E4)) :
        (‖w‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • w + (‖w‖ ^ 2 + 4)⁻¹ • (‖w‖ ^ 2 - 4) • v =
          factor y • w + (2 * factor y - 1) • (p : E4) := by
      have h4 : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
      rw [hw, hv, smul_smul, smul_smul, smul_neg, ← neg_smul, factor]
      congr 2
      · field_simp
      · field_simp; ring
    exact key _ _ hn rfl

/-- The chart at `p` has its centre at `0`. -/
theorem here_eq (p : Sphere3) : here p = 0 := by
  obtain ⟨-, L, hL, hc⟩ := exists_chart_formula p
  have h := hc (here p)
  rw [here, (chartAt Coord3 p).left_inv (mem_chart_source _ p), param] at h
  have h' := congrArg (fun v : E4 ↦ inner ℝ v (p : E4)) h
  simp only [inner_add_left, real_inner_smul_left, hL, inner_self_sphere] at h'
  have hf : factor (chartAt Coord3 p p) = 1 := by linarith
  have hn := norm_sq_eq (chartAt Coord3 p p)
  rw [hf] at hn
  have : ‖chartAt Coord3 p p‖ = 0 := by nlinarith [norm_nonneg (chartAt Coord3 p p)]
  exact norm_eq_zero.mp this

theorem hasFDerivAt_param (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) (y : Coord3) : HasFDerivAt (param L p)
    (factor y • L.toContinuousLinearMap + ((-(factor y ^ 2 / 2)) • innerSL ℝ y).smulRight (L y) +
      ((2 : ℝ) • ((-(factor y ^ 2 / 2)) • innerSL ℝ y)).smulRight p) y :=
  ((hasFDerivAt_factor y).smul L.toContinuousLinearMap.hasFDerivAt).add
    ((((hasFDerivAt_factor y).const_mul 2).sub_const 1).smul_const p)

/-- The parametrization is conformal with the factor `f`. -/
theorem inner_fderiv_param {L : Coord3 →ₗᵢ[ℝ] E4} {p : E4} (hL : ∀ y, inner ℝ (L y) p = 0)
    (hp : inner ℝ p p = (1 : ℝ)) (y a b : Coord3) :
    inner ℝ (fderiv ℝ (param L p) y a) (fderiv ℝ (param L p) y b) = factor y ^ 2 * inner ℝ a b := by
  have hL' (y) : inner ℝ p (L y) = 0 := by rw [real_inner_comm, hL]
  have hn := norm_sq_eq y
  have hf := (factor_pos y).ne'
  rw [(hasFDerivAt_param L p y).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hL, hL', hp,
    LinearIsometry.inner_map_map, smul_eq_mul]
  rw [real_inner_self_eq_norm_sq, eq_sub_of_add_eq hn, real_inner_comm a y]
  field_simp
  ring

theorem mfderiv_chart (p : Sphere3) {F : Coord3 → E4}
    (hF : ∀ y, (((chartAt Coord3 p).symm y : Sphere3) : E4) = F y) (y a : Coord3) :
    sphereInclusion ((chartAt Coord3 p).symm y)
      (mfderiv (𝓡 3) (𝓡 3) (chartAt Coord3 p).symm y a) = fderiv ℝ F y a := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hy : y ∈ (chartAt Coord3 p).target := by rw [(exists_chart_formula p).1]; trivial
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (chartAt Coord3 p).symm y :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas Coord3 p) hy
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (fun q : Sphere3 ↦ (q : E4)) ((chartAt Coord3 p).symm y) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp y h2 h1
  have he : (fun q : Sphere3 ↦ (q : E4)) ∘ (chartAt Coord3 p).symm = F := funext hF
  rw [he, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h a).symm

/-- The round metric in the chart at `p` is `f² δ`. -/
theorem inner_chart (p : Sphere3) (y a b : Coord3) :
    inner ℝ (sphereInclusion ((chartAt Coord3 p).symm y) (mfderiv (𝓡 3) (𝓡 3) (chartAt Coord3 p).symm y a))
      (sphereInclusion ((chartAt Coord3 p).symm y) (mfderiv (𝓡 3) (𝓡 3) (chartAt Coord3 p).symm y b)) =
      factor y ^ 2 * inner ℝ a b := by
  obtain ⟨-, L, hL, hc⟩ := exists_chart_formula p
  rw [mfderiv_chart p hc, mfderiv_chart p hc]
  exact inner_fderiv_param hL (inner_self_sphere p) y a b

/-- In the chart at `p` the metric `u(t)² g₀` is a multiple of the Euclidean one. -/
theorem coeff_warped {u : ℝ → ℝ} (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      u (height p) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (p : Sphere3) :
    g.coeff p = fun y ↦ ((u (height ((chartAt Coord3 p).symm y)) * factor y) ^ 2) • (1 : Mat3) := by
  funext y
  ext i j
  change g.inner _ _ _ = _
  rw [hg, inner_chart, inner_e_e, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The height in the chart at `p`. -/
def heightChart (l : Coord3 →L[ℝ] ℝ) (c : ℝ) (y : Coord3) : ℝ := factor y * l y + (2 * factor y - 1) * c

theorem exists_height_formula (p : Sphere3) : ∃ l : Coord3 →L[ℝ] ℝ,
    ∀ y, height ((chartAt Coord3 p).symm y) = heightChart l (height p) y := by
  obtain ⟨-, L, -, hc⟩ := exists_chart_formula p
  refine ⟨(EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).comp L.toContinuousLinearMap, fun y ↦ ?_⟩
  rw [height, hc]
  simp [param, heightChart, height]

theorem contDiff_heightChart (l : Coord3 →L[ℝ] ℝ) (c : ℝ) : ContDiff ℝ ∞ (heightChart l c) :=
  (contDiff_factor.mul l.contDiff).add
    (((contDiff_const.mul contDiff_factor).sub contDiff_const).mul contDiff_const)

theorem height_mem (p : Sphere3) : height p ∈ Icc (-1 : ℝ) 1 := by
  have h' := PiLp.norm_apply_le (p : E4) 3
  rw [norm_eq_of_mem_sphere p, Real.norm_eq_abs] at h'
  exact abs_le.mp h'

end Chart

/-! ## The Hessian of a function of the height -/

section Hessian

variable (l : Coord3 →L[ℝ] ℝ) (c : ℝ)

theorem heightChart_zero : heightChart l c 0 = c := by
  norm_num [heightChart, factor_zero]

theorem partialCoord_heightChart (i : Fin 3) (y : Coord3) : partialCoord i (heightChart l c) y =
    -(factor y ^ 2 / 2) * (l y + 2 * c) * y i + factor y * l (e i) := by
  have h := ((hasFDerivAt_factor y).mul l.hasFDerivAt).add
    ((((hasFDerivAt_factor y).const_mul 2).sub_const 1).mul_const c)
  refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
  simp [inner_e]
  ring

theorem hasFDerivAt_partial_height (i : Fin 3) : HasFDerivAt (partialCoord i (heightChart l c))
    (-c • (EuclideanSpace.proj i : Coord3 →L[ℝ] ℝ)) 0 := by
  have hf := (contDiff_factor.differentiable (by simp)) 0
  have h1 : DifferentiableAt ℝ (fun y ↦ -(factor y ^ 2 / 2) * (l y + 2 * c)) 0 := by
    have := l.differentiableAt (x := 0)
    fun_prop
  have h2 : HasFDerivAt factor (0 : Coord3 →L[ℝ] ℝ) 0 := by
    refine HasFDerivAt.congr_fderiv (hasFDerivAt_factor 0) ?_
    ext v; simp
  have h := (hasFDerivAt_mul_coord h1 i).add (h2.mul_const (l (e i)))
  rw [show partialCoord i (heightChart l c) = _ from funext (partialCoord_heightChart l c i)]
  refine HasFDerivAt.congr_fderiv h ?_
  ext v
  simp [factor_zero]

variable {u F : ℝ → ℝ}

/-- The Hessian of `F(t)`, `F' = u²`, for the metric `u(t)² g₀` at the centre of a chart is a multiple of the
metric. -/
theorem hessian_warped (hu : ContDiff ℝ ∞ u) (hF : ∀ t, HasDerivAt F (u t ^ 2) t) (hc : u c ≠ 0) :
    ∃ b : ℝ, ∀ i j, partialCoord i (partialCoord j (fun y ↦ F (heightChart l c y))) 0 -
      ∑ k, christoffel (fun y ↦ ((u (heightChart l c y) * factor y) ^ 2) • 1) k i j 0 *
        partialCoord k (fun y ↦ F (heightChart l c y)) 0 = b * (1 : Mat3) i j := by
  have ht := (contDiff_heightChart l c).differentiable (by simp)
  have ht0 := heightChart_zero l c
  have hp (j : Fin 3) : partialCoord j (heightChart l c) 0 = l (e j) := by
    rw [partialCoord_heightChart]; simp [factor_zero]
  have hud (t : ℝ) : HasDerivAt u (deriv u t) t := (hu.differentiable (by simp) t).hasDerivAt
  have hφ (j : Fin 3) : partialCoord j (fun y ↦ F (heightChart l c y)) =
      fun y ↦ u (heightChart l c y) ^ 2 * partialCoord j (heightChart l c) y := by
    funext y
    refine (DFunLike.congr_fun ((hF _).comp_hasFDerivAt y (ht y).hasFDerivAt).fderiv (e j)).trans ?_
    simp [partialCoord]
  have hu0 : HasFDerivAt (fun y ↦ u (heightChart l c y)) (deriv u c • fderiv ℝ (heightChart l c) 0) 0 := by
    have h := hud (heightChart l c 0)
    have h' := h.comp_hasFDerivAt (0 : Coord3) (ht 0).hasFDerivAt
    rw [ht0] at h'
    exact h'
  have hφ2 (i j : Fin 3) : partialCoord i (partialCoord j (fun y ↦ F (heightChart l c y))) 0 =
      2 * u c * deriv u c * l (e i) * l (e j) - c * u c ^ 2 * (1 : Mat3) i j := by
    rw [hφ]
    have h := (hu0.pow 2).mul (hasFDerivAt_partial_height l c j)
    refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
    have hpi := hp i
    rw [partialCoord] at hpi
    simp [ht0, hp, hpi, e_apply]
    ring
  have hW (i : Fin 3) : partialCoord i (fun y ↦ (u (heightChart l c y) * factor y) ^ 2) 0 =
      2 * u c * deriv u c * l (e i) := by
    have h := (hu0.mul (hasFDerivAt_factor 0)).pow 2
    refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
    have hpi := hp i
    rw [partialCoord] at hpi
    simp [ht0, hpi, factor_zero]
    ring
  have hW0 : (u (heightChart l c 0) * factor 0) ^ 2 = u c ^ 2 := by rw [ht0, factor_zero, mul_one]
  refine ⟨-c * u c ^ 2 + ∑ k, u c * deriv u c * l (e k) ^ 2, fun i j ↦ ?_⟩
  have hΓ (k : Fin 3) := christoffel_conformal (W := fun y ↦ (u (heightChart l c y) * factor y) ^ 2)
    (y := 0) (by rw [hW0]; exact pow_ne_zero 2 hc) k i j
  simp only [hΓ, hW, hφ2, hW0]
  simp only [hφ, hp, ht0, Matrix.one_apply]
  clear hΓ hφ2 hW hW0 hu0 hφ hud hp
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> field_simp <;> ring

end Hessian

end Sphere

/-- For `γ = u(t)² g₀` and `φ = F(t)` with `F' = u²` the tensor `S` vanishes. -/
theorem shear_warped {u F : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < u t)
    (hF : ∀ t, HasDerivAt F (u t ^ 2) t) (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      u (height p) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (p : Sphere3) :
    g.shearPotential (fun q ↦ F (height q)) p (here p) = 0 := by
  obtain ⟨l, hl⟩ := Sphere.exists_height_formula p
  have hc : u (height p) ≠ 0 := (hpos _ (Sphere.height_mem p)).ne'
  obtain ⟨b, hb⟩ := Sphere.hessian_warped l (height p) hu hF hc
  have hg' := Sphere.coeff_warped g hg p
  simp only [hl] at hg'
  have hφ : inChart (fun q ↦ F (height q)) p = fun y ↦ F (Sphere.heightChart l (height p) y) :=
    funext fun y ↦ congrArg F (hl y)
  have hH : g.hessian (fun q ↦ F (height q)) p 0 = b • (1 : Mat3) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, ← hb i j, Metric3.hessian, hφ, hg']
    rfl
  have h0 : g.coeff p 0 = (u (height p) ^ 2) • (1 : Mat3) := by
    simp only [hg', Sphere.heightChart_zero, Sphere.factor_zero, mul_one]
  rw [Sphere.here_eq, Metric3.shearPotential, Metric3.trace, hH, h0]
  exact Sphere.trace_free_smul_one (pow_ne_zero 2 hc)

/-- The Ricci tensor of the round sphere of radius `r` is `2/r²` times the metric. -/
theorem ricci_round {r : ℝ} (hr : 0 < r) (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      r ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (p : Sphere3) (i j : Fin 3) :
    ricci (g.coeff p) i j (here p) = 2 / r ^ 2 * g.coeff p (here p) i j := by
  have hg' : g.coeff p = fun y ↦ ((r * Sphere.factor y) ^ 2) • (1 : Mat3) :=
    Sphere.coeff_warped (u := fun _ ↦ r) g hg p
  have hq (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun s ↦ (r * (4 / (s + 4))) ^ 2) (-(32 * r ^ 2) / (s + 4) ^ 3) s := by
    have h4 : s + 4 ≠ 0 := by positivity
    have h := ((((hasDerivAt_id s).add_const 4).inv h4).const_mul (r * 4)).pow 2
    refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv, mul_assoc]
    · simp; field_simp; ring
  rw [Sphere.here_eq, hg']
  refine (Sphere.ricci_radial (W := fun y ↦ (r * Sphere.factor y) ^ 2) (q := fun s ↦ (r * (4 / (s + 4))) ^ 2)
    (fun y ↦ rfl) (fun z ↦ pow_ne_zero 2 (mul_pos hr (Sphere.factor_pos z)).ne') hq
    (by fun_prop (disch := norm_num)) i j).trans ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Sphere.factor_zero]
  field_simp
  ring

section Existence

open OAI OAI.Yamabe OAI.Yamabe.Manifolds
open scoped OAI.Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Sphere

/-! ## Fields of bilinear forms in a trivialization

The next two lemmas and `gram_unitBall_bounded` follow `OAI/Yamabe/Conformal/MetricTransfer.lean` of the library
openai/math, where they are private. -/

section Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The bilinear forms on the tangent space at `x`. -/
abbrev TangentBilinear (x : X) :=
  TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] Bundle.Trivial X ℝ x

/-- A field of bilinear forms in the trivialization at `x`. -/
def chartBilinear (q : ∀ x : X, TangentBilinear (E := E) x) (x z : X) : Gram E :=
  (trivializationAt (Gram E) (TangentBilinear (E := E)) x ⟨z, q z⟩).2

theorem symm_trivialization_eq_mfderiv {x : X} {y : E} (hy : y ∈ (chartAt E x).target) (u : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm ((chartAt E x).symm y) u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm y u := by
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) ((chartAt E x).map_target hy)]
  rw [TangentBundle.symmL_trivializationAt ((chartAt E x).map_target hy)]
  simp
  congr 2
  exact (chartAt E x).right_inv hy

theorem chartBilinear_apply (q : ∀ x : X, TangentBilinear (E := E) x) {x : X} {y : E}
    (hy : y ∈ (chartAt E x).target) (u v : E) :
    chartBilinear q x ((chartAt E x).symm y) u v =
      q _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm y u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm y v) := by
  have ht : _ ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := (chartAt E x).map_target hy
  have hr : (chartAt E x).symm y ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) x).baseSet := mem_univ _
  refine (inCoordinates_apply_eq₂ (ϕ := q _) (v := u) (w := v) ht ht hr).trans ?_
  rw [symm_trivialization_eq_mfderiv hy, symm_trivialization_eq_mfderiv hy]
  simp

/-- A field of bilinear forms is smooth if it is smooth in the trivialization at each point. -/
theorem contMDiff_section (q : ∀ x : X, TangentBilinear (E := E) x)
    (h : ∀ x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Gram E) ∞ (chartBilinear q x) x) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, Gram E)) ∞
      (fun z ↦ (⟨z, q z⟩ : Bundle.TotalSpace (Gram E) (TangentBilinear (E := E)))) := fun x ↦
  ((trivializationAt (Gram E) (TangentBilinear (E := E)) x).contMDiffAt_section_iff
    ⟨mem_chart_source E x, mem_chart_source E x, mem_univ _⟩).mpr (h x)

theorem gram_unitBall_bounded [FiniteDimensional ℝ E] {b : Gram E} (hb : IsGram b) :
    Bornology.IsVonNBounded ℝ {u | b u u < 1} := by
  rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
  exact ⟨√‖b.inverse‖, fun u hu ↦
    Real.le_sqrt_of_sq_le ((hb.norm_sq_le u).trans (mul_le_of_le_one_right
      (norm_nonneg b.inverse) (le_of_lt hu)))⟩

end Trivialization

theorem sphereInclusion_injective (p : Sphere3) : Function.Injective (sphereInclusion p) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact injective_mvfderiv_subtypeVal_sphere p

/-- The bilinear form `u(t)² g₀` on the tangent space at `p`. -/
def warpedForm (u : ℝ → ℝ) (p : Sphere3) : Gram Coord3 :=
  (u (height p) ^ 2) • Gram.pull (sphereInclusion p : Coord3 →L[ℝ] E4) (Gram.std E4)

theorem warpedForm_apply (u : ℝ → ℝ) (p : Sphere3) (v w : Coord3) : warpedForm u p v w =
    u (height p) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w) := rfl

theorem isGram_warpedForm {u : ℝ → ℝ} (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < u t) (p : Sphere3) :
    IsGram (warpedForm u p) where
  symm v w := by rw [warpedForm_apply, warpedForm_apply, real_inner_comm]
  pos {v} hv := by
    rw [warpedForm_apply]
    refine mul_pos (pow_pos (hpos _ (height_mem p)) 2) (real_inner_self_pos.mpr fun h ↦ hv ?_)
    exact sphereInclusion_injective p (h.trans (map_zero (sphereInclusion p)).symm)

theorem smooth_warpedForm {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (p : Sphere3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Gram Coord3) ∞ (chartBilinear (E := Coord3) (X := Sphere3) (warpedForm u) p) p := by
  obtain ⟨l, hl⟩ := exists_height_formula p
  have ht := (exists_chart_formula p).1
  let W : Coord3 → ℝ := fun y ↦ (u (heightChart l (height p) y) * factor y) ^ 2
  have hW : ContDiff ℝ ∞ fun y ↦ W y • Gram.std Coord3 :=
    (((hu.comp (contDiff_heightChart l _)).mul contDiff_factor).pow 2).smul contDiff_const
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt Coord3 p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt Coord3 p).open_source.mem_nhds (mem_chart_source _ p))
  have key (y v w : Coord3) : chartBilinear (E := Coord3) (X := Sphere3) (warpedForm u) p
      ((chartAt Coord3 p).symm y) v w = W y * inner ℝ v w := by
    refine (chartBilinear_apply (E := Coord3) (X := Sphere3) (warpedForm u) (by rw [ht]; trivial) v w).trans
      ((warpedForm_apply u _ _ _).trans ?_)
    rw [inner_chart, hl, ← mul_assoc, ← mul_pow]
  refine (hW.contMDiff.contMDiffAt.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt Coord3 p).open_source.mem_nhds (mem_chart_source _ p)] with z hz
  ext v w
  have h := key (chartAt Coord3 p z) v w
  rw [(chartAt Coord3 p).left_inv hz] at h
  exact h

end Sphere

/-- For `u > 0` smooth the metric `u(t)² g₀` exists. -/
theorem exists_warped {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < u t) :
    ∃ g : Metric3 Sphere3, ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      u (height p) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w) :=
  ⟨{  inner := Sphere.warpedForm u
      symm := fun p ↦ (Sphere.isGram_warpedForm hpos p).symm
      pos := fun p _ ↦ (Sphere.isGram_warpedForm hpos p).pos
      isVonNBounded := fun p ↦ Sphere.gram_unitBall_bounded (E := Coord3) (Sphere.isGram_warpedForm hpos p)
      contMDiff := Sphere.contMDiff_section (E := Coord3) (X := Sphere3) (Sphere.warpedForm u)
        (Sphere.smooth_warpedForm hu) }, Sphere.warpedForm_apply u⟩

end Existence

section Isometry

open OAI OAI.Yamabe OAI.Yamabe.Manifolds
open scoped OAI.Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Sphere

variable {Y : Type} [TopologicalSpace Y] [Space Y] [Model Y Coord3] [RegularModel Y ⊤]
  [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y] [CompatibleCharts (𝓡 3) Y]

/-- If a metric and an intrinsic metric agree in charts, they agree on the derivative of every smooth map
from `ℝ³`. -/
theorem inner_mfderiv {h : Metric3 Y} {H : Riemannian Y} (hH : Conformal.ChartAgreement h H)
    {F : Coord3 → Y} {y : Coord3} (hF : SmoothAt ⊤ F y) (a b : Coord3) :
    h.inner (F y) (mfderiv (𝓡 3) (𝓡 3) F y a) (mfderiv (𝓡 3) (𝓡 3) F y b) =
      H (F y) (diff F y a) (diff F y b) := by
  let c := chartAt Coord3 (F y)
  have hs : F y ∈ c.source := mem_chart_source _ _
  have ht : c (F y) ∈ c.target := c.map_source hs
  have hc := Conformal.localInverse_chart (E := Coord3) hs
  have hc' := Conformal.localInverse_chart_symm (E := Coord3) ht
  let T : Coord3 → Coord3 := c ∘ F
  have hT : SmoothAt ⊤ T y := hc.smoothAt.comp hF
  have he : F =ᶠ[𝓝 y] c.symm ∘ T := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs)] with z hz
    exact (c.left_inv hz).symm
  have hm : mfderiv (𝓡 3) (𝓡 3) F y = (mfderiv (𝓡 3) (𝓡 3) c.symm (T y)).comp (mfderiv (𝓡 3) (𝓡 3) T y) := by
    rw [he.mfderiv_eq]
    exact mfderiv_comp y ((hc'.smoothAt.contMDiffAt (𝓡 3) (𝓡 3)).mdifferentiableAt (by simp))
      ((hT.contMDiffAt (𝓡 3) (𝓡 3)).mdifferentiableAt (by simp))
  have hd : diff F y = (diff c.symm (T y)).comp (diff T y) := by
    rw [diff_congr he]
    exact diff_comp (hc'.smoothAt.of_le le_top) (hT.of_le le_top)
  have hq : mfderiv (𝓡 3) (𝓡 3) T y = diff T y := by
    rw [diff_selfModel, mfderiv_eq_fderiv]
    rfl
  have hl : c.symm (c (F y)) = F y := c.left_inv hs
  have hr {z z' : Y} (hz : z = z') (v w : Coord3) :
      (h.inner z : Gram Coord3) v w = (h.inner z' : Gram Coord3) v w := by rw [hz]
  have hr' {z z' : Y} (hz : z = z') (v w : Coord3) : H z v w = H z' v w := by rw [hz]
  rw [hm, hd, hq]
  exact (hr hl _ _).symm.trans ((hH ht (diff T y a) (diff T y b)).trans (hr' hl _ _))

/-- The invariance of the scalar curvature, with the structures of the library as arguments. -/
theorem isometry_aux {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤]
    [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
    (g : Metric3 X) (h : Metric3 Y) (Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
    (hΦ : ∀ (x : X) (v w : TangentSpace (𝓡 3) x), g.inner x v w =
      h.inner (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v) (mfderiv (𝓡 3) (𝓡 3) Φ x w)) (x : X) :
    g.scalarCurvature x = h.scalarCurvature (Φ x) := by
  obtain ⟨H, hs, hH⟩ := Conformal.exists_riemannian h
  have hA : Agreement3 h H := ⟨hs, fun hy ↦ by ext i j; exact hH hy _ _⟩
  have hΦs : Smooth ⊤ Φ := Smooth.of_contMDiff Φ.contMDiff
  have hΨs : Smooth ⊤ Φ.symm := Smooth.of_contMDiff Φ.symm.contMDiff
  have hloc (x : X) : LocalInverseAt ⊤ Φ Φ.symm x :=
    ⟨hΦs x, hΨs _, .of_forall Φ.symm_apply_apply, .of_forall Φ.apply_symm_apply⟩
  have hinv (x : X) : (diff Φ x).IsInvertible := ⟨((hloc x).of_le (m := 1) le_top).diffEquiv, rfl⟩
  -- The pull-back of the metric of `Y` agrees with the metric of `X`.
  have hB : Agreement3 g (H.pull Φ) := by
    refine ⟨fun x ↦ (hs _).pullRiem (hΦs x) (hinv x).injective, fun {x y} hy ↦ ?_⟩
    ext i j
    have hc := (Conformal.localInverse_chart_symm hy).smoothAt
    have hf : SmoothAt ⊤ (Φ ∘ (chartAt Coord3 x).symm) y := (hΦs _).comp hc
    have hm : mfderiv (𝓡 3) (𝓡 3) (Φ ∘ (chartAt Coord3 x).symm) y =
        (mfderiv (𝓡 3) (𝓡 3) Φ ((chartAt Coord3 x).symm y)).comp
          (mfderiv (𝓡 3) (𝓡 3) (chartAt Coord3 x).symm y) :=
      mfderiv_comp y (Φ.contMDiff.mdifferentiableAt (by simp))
        ((hc.contMDiffAt (𝓡 3) (𝓡 3)).mdifferentiableAt (by simp))
    have hd : diff (Φ ∘ (chartAt Coord3 x).symm) y =
        (diff Φ ((chartAt Coord3 x).symm y)).comp (diff (chartAt Coord3 x).symm y) :=
      diff_comp ((hΦs _).of_le le_top) (hc.of_le le_top)
    have key := inner_mfderiv hH hf (e i) (e j)
    rw [hm, hd] at key
    exact (hΦ _ _ _).trans key
  rw [hB.scalar, hA.scalar]
  exact Riemannian.scalar_pull ((hΦs x).of_le le_top) (hinv x) ((hs _).of_le le_top)

end Sphere

/-- The scalar curvature is the same at corresponding points of isometric manifolds. -/
theorem scalarCurvature_isometry {X Y : Type} [TopologicalSpace X] [ChartedSpace Coord3 X]
    [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y]
    (g : Metric3 X) (h : Metric3 Y) (Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
    (hΦ : ∀ (x : X) (v w : TangentSpace (𝓡 3) x), g.inner x v w =
      h.inner (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v) (mfderiv (𝓡 3) (𝓡 3) Φ x w)) (x : X) :
    g.scalarCurvature x = h.scalarCurvature (Φ x) := by
  let := spaceMathlib (𝓡 3) X
  let := modelMathlib (𝓡 3) X
  have := regMathlib (𝓡 3) X
  have := matchMathlib (𝓡 3) X
  let := spaceMathlib (𝓡 3) Y
  let := modelMathlib (𝓡 3) Y
  have := regMathlib (𝓡 3) Y
  have := matchMathlib (𝓡 3) Y
  exact Sphere.isometry_aux g h Φ hΦ x

end Isometry

namespace Sphere

/-- The scalar curvature at the centre of a rotationally symmetric chart. -/
theorem scalar_of_ricci {g : Metric3 Sphere3} {p : Sphere3} {a m : ℝ} (ha : a ≠ 0)
    (hg : g.coeff p (here p) = a • (1 : Mat3))
    (hR : ∀ i j, ricci (g.coeff p) i j (here p) = m * (1 : Mat3) i j) : g.scalarCurvature p = 3 * m / a := by
  simp only [Metric3.scalarCurvature, Metric3.inv, hg, hR, inv_smul_one ha]
  simp [Matrix.one_apply]
  field_simp

/-- The point `c e₄` for `c = ±1`. -/
def pole (c : ℝ) (hc : c ^ 2 = 1) : Sphere3 := ⟨EuclideanSpace.single 3 c, by
  rw [mem_sphere_zero_iff_norm]
  refine (PiLp.norm_single _ _ _ _).trans ?_
  rw [Real.norm_eq_abs]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).mp (by rw [sq_abs, hc])⟩

theorem height_pole (c : ℝ) (hc : c ^ 2 = 1) : height (pole c hc) = c := by
  simp [height, pole]

theorem height_chart_pole (c : ℝ) (hc : c ^ 2 = 1) (y : Coord3) :
    height ((chartAt Coord3 (pole c hc)).symm y) = (2 * factor y - 1) * c := by
  obtain ⟨-, L, hL, hp⟩ := exists_chart_formula (pole c hc)
  have h0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have h : (L y) 3 = 0 := by
    have h := hL y
    simp only [pole, EuclideanSpace.inner_single_right] at h
    simpa [h0] using h
  have hc' := height_pole c hc
  rw [height] at hc'
  rw [height, hp, param]
  simp [h, hc']

/-- The derivative of the conformal factor at a pole, for `f = 4 / (s + 4)`. -/
theorem hasDerivAt_pole {f : ℝ → ℝ} {s : ℝ} (hf : HasDerivAt f (-(f s ^ 2 / 4)) s) (c : ℝ) :
    HasDerivAt (fun s ↦ ((2 + (2 * f s - 1) * c) * f s) ^ 2)
      (-((2 + (2 * f s - 1) * c) * (2 - c + 4 * c * f s) * f s ^ 3 / 2)) s := by
  refine (((((hf.const_mul 2).sub_const 1).mul_const c).const_add 2).mul hf).pow 2 |>.congr_deriv ?_
  simp
  ring

/-- The scalar curvature of `(2 + t)² g₀` at the poles `t = c`, `c = ±1`: it is `10/9` for `c = 1` and `-6` for
`c = -1`. -/
theorem scalar_pole (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      (2 + height p) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (c : ℝ) (hc : c ^ 2 = 1) :
    g.scalarCurvature (pole c hc) = 6 * (2 + 3 * c) / (2 + c) ^ 3 := by
  have h2 : 2 + c ≠ 0 := by intro h; nlinarith
  have hg' := coeff_warped (u := fun t ↦ 2 + t) g hg (pole c hc)
  simp only [height_chart_pole] at hg'
  have hW (y : Coord3) : ((2 + (2 * factor y - 1) * c) * factor y) ^ 2 ≠ 0 := by
    have h := (height_mem ((chartAt Coord3 (pole c hc)).symm y)).1
    rw [height_chart_pole] at h
    exact pow_ne_zero 2 (mul_pos (by linarith) (factor_pos y)).ne'
  have hq (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun s ↦ ((2 + (2 * (4 / (s + 4)) - 1) * c) * (4 / (s + 4))) ^ 2)
        (-((2 + (2 * (4 / (s + 4)) - 1) * c) * (2 - c + 4 * c * (4 / (s + 4))) * (4 / (s + 4)) ^ 3 / 2)) s := by
    have h4 : s + 4 ≠ 0 := by positivity
    have hf : HasDerivAt (fun s : ℝ ↦ 4 / (s + 4)) (-((4 / (s + 4)) ^ 2 / 4)) s := by
      have h := (((hasDerivAt_id s).add_const 4).inv h4).const_mul 4
      refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [div_eq_mul_inv]
      · simp; field_simp
    exact hasDerivAt_pole hf c
  have hR (i j : Fin 3) := ricci_radial
    (W := fun y ↦ ((2 + (2 * factor y - 1) * c) * factor y) ^ 2) (fun y ↦ rfl) hW hq
    (by fun_prop (disch := norm_num)) i j
  have h := scalar_of_ricci (g := g) (p := pole c hc) (pow_ne_zero 2 h2)
    (by rw [here_eq, hg']; simp only [factor_zero]; ring_nf) (by rw [here_eq, hg']; exact hR)
  rw [h]
  simp only [factor_zero]
  norm_num
  field_simp
  ring

end Sphere

/-- The metric `(2 + t)² g₀` has scalar curvature `10/9` at `t = 1` and `-6` at `t = -1`, so it is not round. -/
theorem not_round (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      (2 + height p) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (r : ℝ) :
    ¬ g.IsRoundSphere r := by
  rintro ⟨hr, Φ, hΦ⟩
  obtain ⟨h, hh⟩ := exists_warped (u := fun _ ↦ r) contDiff_const fun _ _ ↦ hr
  have h1 := scalarCurvature_isometry g h Φ (fun x v w ↦ (hΦ x v w).trans (hh _ _ _).symm)
    (Sphere.pole (-1) (by norm_num))
  have h2 (p : Sphere3) : h.scalarCurvature p = 6 / r ^ 2 := by
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have hc : h.coeff p (here p) = (r ^ 2) • (1 : Mat3) := by
      rw [Sphere.here_eq, Sphere.coeff_warped (u := fun _ ↦ r) h hh p]
      simp only [Sphere.factor_zero, mul_one]
    rw [Sphere.scalar_of_ricci (m := 2) hr2 hc fun i j ↦ ?_]
    · norm_num
    · rw [ricci_round hr h hh, hc, Matrix.smul_apply, smul_eq_mul]
      field_simp
  rw [h2, Sphere.scalar_pole g hg] at h1
  have h3 : 0 < 6 / r ^ 2 := by positivity
  rw [← h1] at h3
  norm_num at h3

end CosmicBackreaction

end
