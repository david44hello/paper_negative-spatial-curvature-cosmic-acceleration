-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Defs

@[expose] public section

/-!
# Theorem 4: the mean scalar curvature of a conformally flat 3-torus

The proof has four steps.

* The scalar curvature of `ψ⁴ δ` is `-8 ψ⁻⁵ Δψ`, and the volume density is `ψ⁶`.
* The integral of a derivative of a periodic function over a period cell is zero, because a translate of a period
  cell is again a fundamental domain of the lattice. With `F = ψ ∂ᵢψ` this gives `∫ R √γ = 8 ∫ |∇ψ|²`.
* If the integral of `|∇ψ|²` is zero, then `∇ψ` vanishes almost everywhere, hence everywhere, and `ψ` is constant.
* The volume of the cell is positive, so the average has the sign of the integral.
-/

open scoped Manifold ContDiff Pointwise
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Torus4b

/-! ### The period cell -/

/-- The basis of `ℝ³` that generates the lattice. -/
def cellBasis {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) : Module.Basis (Fin 3) ℝ Coord3 :=
  basisOfLinearIndependentOfCardEqFinrank hL (by simp)

lemma cellBasis_apply {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) (i : Fin 3) : cellBasis hL i = L i := by
  simp [cellBasis]

/-- The period cell is the fundamental domain of the lattice. -/
lemma cell_eq {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) :
    cell L = ZSpan.fundamentalDomain (cellBasis hL) := by
  ext y
  rw [ZSpan.mem_fundamentalDomain]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    have hrepr : (cellBasis hL).repr (∑ j, t j • L j) i = t i := by
      simp_rw [← cellBasis_apply hL]
      rw [Module.Basis.repr_sum_self]
    rw [hrepr]
    exact ht i
  · intro hy
    refine ⟨fun i ↦ (cellBasis hL).repr y i, hy, ?_⟩
    simp_rw [← cellBasis_apply hL]
    exact ((cellBasis hL).sum_repr y).symm

/-- A periodic function is invariant under all vectors of the lattice. -/
lemma periodic_span {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) {α : Type} {f : Coord3 → α}
    (hper : Periodic3 L f) {v : Coord3} (hv : v ∈ Submodule.span ℤ (range (cellBasis hL))) (z : Coord3) :
    f (z + v) = f z := by
  induction hv using Submodule.span_induction generalizing z with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [cellBasis_apply]; exact hper z i
  | zero => simp
  | add a b _ _ iha ihb => rw [← add_assoc, ihb, iha]
  | smul c a _ iha =>
    have hper' : Function.Periodic f a := iha
    exact hper'.zsmul c z

section Cell

variable {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L)

include hL in
/-- The period cell is measurable. -/
lemma cell_measurable : MeasurableSet (cell L) := by
  rw [cell_eq hL]; exact ZSpan.fundamentalDomain_measurableSet _

include hL in
/-- The period cell is bounded. -/
lemma cell_bounded : Bornology.IsBounded (cell L) := by
  rw [cell_eq hL]; exact ZSpan.fundamentalDomain_isBounded _

include hL in
/-- The period cell has positive volume. -/
lemma volume_cell_pos : 0 < volume (cell L) := by
  rw [cell_eq hL]; exact pos_iff_ne_zero.2 (ZSpan.measure_fundamentalDomain_ne_zero _)

include hL in
/-- A continuous function is integrable on the period cell. -/
lemma integrableOn_cell {f : Coord3 → ℝ} (hf : Continuous f) : IntegrableOn f (cell L) :=
  (hf.continuousOn.integrableOn_compact (cell_bounded hL).isCompact_closure).mono_set subset_closure

include hL in
/-- A continuous positive function has a positive integral over the period cell. -/
lemma integral_cell_pos {f : Coord3 → ℝ} (hf : Continuous f) (hpos : ∀ y, 0 < f y) :
    0 < ∫ y in cell L, f y := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le) (integrableOn_cell hL hf)]
  have hsupp : Function.support f = univ := by
    ext y; simp [(hpos y).ne']
  rw [hsupp, Measure.restrict_apply_univ]
  exact volume_cell_pos hL

include hL in
/-- A periodic function takes each of its values on the period cell. -/
lemma exists_mem_cell {α : Type} {f : Coord3 → α} (hper : Periodic3 L f) (y : Coord3) :
    ∃ z ∈ cell L, f z = f y := by
  refine ⟨ZSpan.fract (cellBasis hL) y, ?_, ?_⟩
  · rw [cell_eq hL]; exact ZSpan.fract_mem_fundamentalDomain _ _
  · rw [ZSpan.fract_apply, sub_eq_add_neg]
    exact periodic_span hL hper (neg_mem (Subtype.property _)) y

include hL in
/-- A continuous periodic function is bounded. -/
lemma periodic_bounded {f : Coord3 → ℝ} (hf : Continuous f) (hper : Periodic3 L f) : ∃ C, ∀ y, |f y| ≤ C := by
  obtain ⟨C, hC⟩ := (cell_bounded hL).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := exists_mem_cell hL hper y
  rw [← hzy]
  exact hC z (subset_closure hz)

/-! ### Integration by parts on the torus -/

/-- The derivative of a periodic function is periodic. -/
lemma fderiv_periodic {F : Coord3 → ℝ} (hper : Periodic3 L F) (v : Coord3) :
    Periodic3 L fun y ↦ fderiv ℝ F y v := by
  intro y i
  have hfun : (fun z ↦ F (z + L i)) = F := funext fun z ↦ hper z i
  change fderiv ℝ F (y + L i) v = fderiv ℝ F y v
  rw [← fderiv_comp_add_right (L i), hfun]

include hL in
/-- The integral of a periodic function over the period cell is invariant under translations. -/
lemma integral_cell_translate {F : Coord3 → ℝ} (hper : Periodic3 L F) (v : Coord3) :
    ∫ y in cell L, F (y + v) = ∫ y in cell L, F y := by
  have hdom : IsAddFundamentalDomain (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup (cell L) volume := by
    rw [cell_eq hL]; exact ZSpan.isAddFundamentalDomain' _ _
  have hdom' : IsAddFundamentalDomain (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup
      (v +ᵥ cell L) volume := hdom.vadd_of_comm v
  have hinv (g : (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup) (x : Coord3) : F (g +ᵥ x) = F x := by
    change F ((g : Coord3) + x) = F x
    rw [add_comm]
    exact periodic_span hL hper g.2 x
  have : Countable (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (cellBasis hL))))
  rw [hdom.setIntegral_eq hdom' hinv]
  have himage : v +ᵥ cell L = (fun y ↦ y + v) '' cell L := by
    ext y
    simp only [mem_vadd_set, vadd_eq_add, mem_image, add_comm v]
  rw [himage, (measurePreserving_add_right volume v).setIntegral_image_emb (measurableEmbedding_addRight v)]

include hL in
/-- The integral of a derivative of a periodic function over the period cell is zero. -/
lemma integral_cell_fderiv {F : Coord3 → ℝ} (hF : ContDiff ℝ 1 F) (hper : Periodic3 L F) (v : Coord3) :
    ∫ y in cell L, fderiv ℝ F y v = 0 := by
  have hcont : Continuous fun y ↦ fderiv ℝ F y v := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := periodic_bounded hL hcont (fderiv_periodic hper v)
  have hline (y : Coord3) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ F (y + s • v)) (fderiv ℝ F (y + t • v) v) t := by
    have hinner : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact ((hF.differentiable one_ne_zero) (y + t • v)).hasFDerivAt.comp_hasDerivAt t hinner
  have hshift (t : ℝ) : Continuous fun y : Coord3 ↦ y + t • v := by fun_prop
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (cell L))
    (F := fun (t : ℝ) y ↦ F (y + t • v)) (F' := fun (t : ℝ) y ↦ fderiv ℝ F (y + t • v) v) (x₀ := 0)
    (bound := fun _ ↦ C) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ (hF.continuous.comp (hshift t)).aestronglyMeasurable)
    (integrableOn_cell hL (hF.continuous.comp (hshift 0)))
    (hcont.comp (hshift 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t _ ↦ hC _)
    (integrableOn_cell hL continuous_const)
    (Filter.Eventually.of_forall fun y t _ ↦ hline y t)).2
  simp only [integral_cell_translate hL hper, zero_smul, add_zero] at hderiv
  exact hderiv.unique (hasDerivAt_const _ _)

/-! ### Vanishing of a periodic function -/

include hL in
/-- A continuous nonnegative periodic function with integral zero over the period cell is zero. -/
lemma eq_zero_of_integral_cell {f : Coord3 → ℝ} (hf : Continuous f) (hper : Periodic3 L f) (hnn : ∀ y, 0 ≤ f y)
    (hzero : ∫ y in cell L, f y = 0) : ∀ y, f y = 0 := by
  have hdom : IsAddFundamentalDomain (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup (cell L) volume := by
    rw [cell_eq hL]; exact ZSpan.isAddFundamentalDomain' _ _
  have : Countable (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (cellBasis hL))))
  have hcell : volume (Function.support f ∩ cell L) = 0 := by
    by_contra hne
    have hpos := (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      (integrableOn_cell hL hf)).2 (pos_iff_ne_zero.2 hne)
    exact hpos.ne' hzero
  have hall : volume (Function.support f) = 0 := by
    refine hdom.measure_zero_of_invariant _ (fun g ↦ ?_) hcell
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem, Function.mem_support, Function.mem_support]
    have hy : f (-g +ᵥ y) = f y := by
      change f (((-g : (Submodule.span ℤ (range (cellBasis hL))).toAddSubgroup) : Coord3) + y) = f y
      rw [add_comm]
      exact periodic_span hL hper (-g).2 y
    rw [hy]
  have hae : f =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hall
  exact congrFun ((hf.ae_eq_iff_eq volume continuous_const).1 hae)

end Cell

/-! ### The scalar curvature of a conformally flat metric -/

lemma partial_smooth (i : Fin 3) {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialCoord i f) := by
  unfold partialCoord
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma inv_conf {a : ℝ} (ha : a ≠ 0) : (a • (1 : Mat3))⁻¹ = a⁻¹ • (1 : Mat3) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ ha]; simp

lemma sqrt_det_conf {a : ℝ} (ha : 0 < a) : Real.sqrt (a ^ 4 • (1 : Mat3)).det = a ^ 6 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    show (a ^ 4) ^ 3 = (a ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The derivative of a product. -/
lemma partial_mul {f g : Coord3 → ℝ} {y : Coord3} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (i : Fin 3) : partialCoord i (fun z ↦ f z * g z) y = f y * partialCoord i g y + g y * partialCoord i f y := by
  unfold partialCoord
  rw [fderiv_fun_mul hf hg]
  simp

section Conformal

variable {ψ : Coord3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)

/-- The logarithmic derivative `∂ᵢψ/ψ`. -/
def logPartial (ψ : Coord3 → ℝ) (i : Fin 3) (y : Coord3) : ℝ := partialCoord i ψ y / ψ y

include hψ in
lemma smooth_differentiable : Differentiable ℝ ψ := hψ.differentiable (by simp)

include hψ hpos in
lemma logPartial_differentiable (i : Fin 3) : Differentiable ℝ (logPartial ψ i) := by
  unfold logPartial
  exact smooth_differentiable ((partial_smooth i hψ).div hψ fun y ↦ (hpos y).ne')

include hψ hpos in
/-- `∂ₘ(∂ᵢψ/ψ) = ∂ₘ∂ᵢψ/ψ - (∂ₘψ/ψ)(∂ᵢψ/ψ)`. -/
lemma partial_logPartial (m i : Fin 3) (y : Coord3) : partialCoord m (logPartial ψ i) y =
    partialCoord m (partialCoord i ψ) y / ψ y - logPartial ψ m y * logPartial ψ i y := by
  have hne := (hpos y).ne'
  have hprod : (fun z ↦ ψ z * logPartial ψ i z) = partialCoord i ψ := by
    funext z
    unfold logPartial
    rw [mul_div_cancel₀ _ (hpos z).ne']
  have hder := partial_mul (smooth_differentiable hψ y) (logPartial_differentiable hψ hpos i y) m
  rw [hprod] at hder
  rw [hder]
  simp only [logPartial]
  field_simp
  ring

include hψ in
/-- The derivatives of the components of the metric. -/
lemma partial_metric (l a b : Fin 3) (y : Coord3) :
    partialCoord l (fun z ↦ (ψ z ^ 4 • (1 : Mat3)) a b) y =
      4 * ψ y ^ 3 * partialCoord l ψ y * (1 : Mat3) a b := by
  have hder := (((smooth_differentiable hψ y).hasFDerivAt.pow 4).mul_const ((1 : Mat3) a b)).fderiv
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold partialCoord
  rw [hder]
  simp
  ring

include hψ hpos in
/-- The Christoffel symbols of `ψ⁴ δ`. -/
lemma christoffel_conf (k i j : Fin 3) : christoffel (fun z ↦ ψ z ^ 4 • (1 : Mat3)) k i j =
    fun y ↦ 2 * ((1 : Mat3) k j * logPartial ψ i y + (1 : Mat3) k i * logPartial ψ j y -
      (1 : Mat3) i j * logPartial ψ k y) := by
  funext y
  have hne := (hpos y).ne'
  simp only [christoffel, partial_metric hψ]
  simp only [inv_conf (pow_ne_zero 4 hne), Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, logPartial]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> field_simp <;> ring

include hψ hpos in
/-- The derivatives of the Christoffel symbols of `ψ⁴ δ`. -/
lemma partial_christoffel_conf (m k i j : Fin 3) (y : Coord3) :
    partialCoord m (christoffel (fun z ↦ ψ z ^ 4 • (1 : Mat3)) k i j) y =
      2 * ((1 : Mat3) k j * partialCoord m (logPartial ψ i) y + (1 : Mat3) k i * partialCoord m (logPartial ψ j) y -
        (1 : Mat3) i j * partialCoord m (logPartial ψ k) y) := by
  have hd (a : Fin 3) := (logPartial_differentiable hψ hpos a y).hasFDerivAt
  have hder := ((((hd i).const_mul ((1 : Mat3) k j)).fun_add ((hd j).const_mul ((1 : Mat3) k i))).fun_sub
    ((hd k).const_mul ((1 : Mat3) i j))).const_mul 2
  rw [christoffel_conf hψ hpos]
  unfold partialCoord
  rw [hder.fderiv]
  simp

include hψ hpos in
/-- The scalar curvature of `ψ⁴ δ` is `-8 ψ⁻⁵ Δψ`. -/
lemma scalar_conf (y : Coord3) : scalarCoord (fun z ↦ ψ z ^ 4 • (1 : Mat3)) y =
    -8 * (∑ i, partialCoord i (partialCoord i ψ) y) / ψ y ^ 5 := by
  have hne := (hpos y).ne'
  have hlap (i : Fin 3) : partialCoord i (partialCoord i ψ) y =
      ψ y * (partialCoord i (logPartial ψ i) y + logPartial ψ i y ^ 2) := by
    rw [partial_logPartial hψ hpos]
    field_simp
    ring
  simp only [hlap]
  simp only [scalarCoord, ricci, partial_christoffel_conf hψ hpos]
  simp only [christoffel_conf hψ hpos, inv_conf (pow_ne_zero 4 hne), Matrix.smul_apply, smul_eq_mul]
  generalize partialCoord = D
  generalize logPartial ψ = u
  simp [Fin.sum_univ_three, Matrix.one_apply]
  field_simp
  ring

include hψ hpos in
/-- `R √γ = -8 ψ Δψ`. -/
lemma scalar_density_conf (y : Coord3) :
    scalarCoord (fun z ↦ ψ z ^ 4 • (1 : Mat3)) y * Real.sqrt (ψ y ^ 4 • (1 : Mat3)).det =
      -8 * ∑ i, ψ y * partialCoord i (partialCoord i ψ) y := by
  have hne := (hpos y).ne'
  rw [scalar_conf hψ hpos, sqrt_det_conf (hpos y), ← Finset.mul_sum]
  field_simp

include hψ in
lemma gradSq_continuous : Continuous fun y ↦ ∑ i, partialCoord i ψ y ^ 2 :=
  continuous_finsetSum _ fun i _ ↦ (partial_smooth i hψ).continuous.pow 2

variable {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) (hper : Periodic3 L ψ)

include hψ hL hper in
/-- `∫ ψ ∂ᵢ∂ᵢψ = -∫ (∂ᵢψ)²`. -/
lemma integral_parts (i : Fin 3) : ∫ y in cell L, ψ y * partialCoord i (partialCoord i ψ) y =
    -∫ y in cell L, partialCoord i ψ y ^ 2 := by
  have hψ' := partial_smooth i hψ
  have hFper : Periodic3 L fun y ↦ ψ y * partialCoord i ψ y := fun y a ↦ by
    have hder : partialCoord i ψ (y + L a) = partialCoord i ψ y := fderiv_periodic hper (e i) y a
    simp only [hper y a, hder]
  have hzero := integral_cell_fderiv hL ((hψ.mul hψ').of_le (by simp)) hFper (e i)
  have hsplit (y : Coord3) : fderiv ℝ (fun y ↦ ψ y * partialCoord i ψ y) y (e i) =
      ψ y * partialCoord i (partialCoord i ψ) y + partialCoord i ψ y ^ 2 := by
    rw [sq]
    exact partial_mul (smooth_differentiable hψ y) (smooth_differentiable hψ' y) i
  have hint : IntegrableOn (fun y ↦ ψ y * partialCoord i (partialCoord i ψ) y) (cell L) :=
    integrableOn_cell hL (hψ.continuous.mul (partial_smooth i hψ').continuous)
  have hint' : IntegrableOn (fun y ↦ partialCoord i ψ y ^ 2) (cell L) :=
    integrableOn_cell hL (hψ'.continuous.pow 2)
  simp only [hsplit] at hzero
  rw [integral_add hint hint'] at hzero
  linarith

include hψ hpos hL hper in
/-- `∫ R √γ = 8 ∫ |∇ψ|²`. -/
lemma integral_scalar_density : ∫ y in cell L, scalarCoord (fun z ↦ ψ z ^ 4 • (1 : Mat3)) y *
    Real.sqrt (ψ y ^ 4 • (1 : Mat3)).det = 8 * ∫ y in cell L, ∑ i, partialCoord i ψ y ^ 2 := by
  have hint (i : Fin 3) : IntegrableOn (fun y ↦ ψ y * partialCoord i (partialCoord i ψ) y) (cell L) :=
    integrableOn_cell hL (hψ.continuous.mul (partial_smooth i (partial_smooth i hψ)).continuous)
  have hint' (i : Fin 3) : IntegrableOn (fun y ↦ partialCoord i ψ y ^ 2) (cell L) :=
    integrableOn_cell hL ((partial_smooth i hψ).continuous.pow 2)
  simp only [scalar_density_conf hψ hpos]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i,
    integral_finsetSum _ fun i _ ↦ hint' i]
  simp only [integral_parts hψ hL hper, Finset.sum_neg_distrib]
  ring

include hψ hL hper in
/-- `∫ |∇ψ|² = 0` holds if and only if `ψ` is constant. -/
lemma integral_gradSq_eq_zero_iff :
    ∫ y in cell L, ∑ i, partialCoord i ψ y ^ 2 = 0 ↔ ∀ y z, ψ y = ψ z := by
  constructor
  · intro hzero
    have hgradper : Periodic3 L fun y ↦ ∑ i, partialCoord i ψ y ^ 2 := fun y a ↦ by
      have hder (i : Fin 3) : partialCoord i ψ (y + L a) = partialCoord i ψ y := fderiv_periodic hper (e i) y a
      simp only [hder]
    have hgrad := eq_zero_of_integral_cell hL (gradSq_continuous hψ) hgradper
      (fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hzero
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (smooth_differentiable hψ) fun y ↦ ?_
    have hcomp (i : Fin 3) : fderiv ℝ ψ y (e i) = 0 := by
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (partialCoord i ψ y)).1 (hgrad y) i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 hsum
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i ↦ ?_)
    simpa [e] using hcomp i
  · intro hconst
    have hfun : ψ = fun _ ↦ ψ 0 := funext fun y ↦ hconst y 0
    have hder (i : Fin 3) (y : Coord3) : partialCoord i ψ y = 0 := by
      rw [hfun]; simp [partialCoord]
    simp [hder]

end Conformal

end Torus4b

/-- **Theorem 4.** For `γ = ψ⁴ δ` on a torus `ℝ³ / Λ` with any lattice `Λ`, `ψ > 0` smooth:
`∫ R √γ = 8 ∫ |∇ψ|² ≥ 0`, with equality if and only if `ψ` is constant. Hence `⟨R⟩ ≥ 0`, and `⟨R⟩ > 0` if `ψ` is
not constant. -/
theorem theorem_4 {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) {ψ : Coord3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hper : Periodic3 L ψ) (hpos : ∀ y, 0 < ψ y) :
    let h : Coord3 → Mat3 := fun y ↦ ψ y ^ 4 • (1 : Mat3)
    let R := ∫ y in cell L, scalarCoord h y * Real.sqrt (h y).det
    R = 8 * ∫ y in cell L, ∑ i, partialCoord i ψ y ^ 2 ∧ 0 ≤ R ∧ (R = 0 ↔ ∀ y z, ψ y = ψ z) ∧
      0 ≤ meanCell L h (scalarCoord h) ∧ ((∃ y z, ψ y ≠ ψ z) → 0 < meanCell L h (scalarCoord h)) := by
  intro h R
  have hR : R = 8 * ∫ y in cell L, ∑ i, partialCoord i ψ y ^ 2 :=
    Torus4b.integral_scalar_density hψ hpos hL hper
  have hnn : 0 ≤ R := by
    rw [hR]
    exact mul_nonneg (by norm_num) (integral_nonneg fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hzero : R = 0 ↔ ∀ y z, ψ y = ψ z := by
    rw [hR, mul_eq_zero, or_iff_right (by norm_num)]
    exact Torus4b.integral_gradSq_eq_zero_iff hψ hL hper
  have hden : 0 < ∫ y in cell L, Real.sqrt (h y).det := by
    simp only [h, Torus4b.sqrt_det_conf (hpos _)]
    exact Torus4b.integral_cell_pos hL (hψ.continuous.pow 6) fun y ↦ pow_pos (hpos y) 6
  refine ⟨hR, hnn, hzero, div_nonneg hnn hden.le, ?_⟩
  rintro ⟨y, z, hyz⟩
  exact div_pos (lt_of_le_of_ne hnn fun hR0 ↦ hyz (hzero.1 hR0.symm y z)) hden

end CosmicBackreaction

end
