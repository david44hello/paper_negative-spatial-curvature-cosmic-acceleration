-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Theorem4

@[expose] public section

/-!
# Corollary 1: the acceleration supremum on conformally flat 3-tori
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Cor1

/-! ### Calculus for conformally flat metrics -/

lemma partial_smooth (i : Fin 3) {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialCoord i f) := by
  unfold partialCoord
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma inv_conf {a : ℝ} (ha : a ≠ 0) : (a • (1 : Mat3))⁻¹ = a⁻¹ • (1 : Mat3) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ ha]; simp

lemma sqrt_det_conf {a : ℝ} (ha : 0 < a) : Real.sqrt (a ^ 4 • (1 : Mat3)).det = a ^ 6 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    show (a ^ 4) ^ 3 = (a ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]

section Smooth

variable {U : Coord3 → ℝ} (hU : ContDiff ℝ ∞ U) (hpos : ∀ y, 0 < U y)

include hU in
lemma conf_smooth (a b : Fin 3) : ContDiff ℝ ∞ fun z ↦ (U z • (1 : Mat3)) a b := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hU.mul contDiff_const

include hU hpos in
lemma conf_inv_smooth (a b : Fin 3) : ContDiff ℝ ∞ fun z ↦ (U z • (1 : Mat3))⁻¹ a b := by
  have hinv : (fun z ↦ (U z • (1 : Mat3))⁻¹ a b) = fun z ↦ (U z)⁻¹ * (1 : Mat3) a b := by
    funext z
    rw [inv_conf (hpos z).ne', Matrix.smul_apply, smul_eq_mul]
  rw [hinv]
  exact (hU.inv fun z ↦ (hpos z).ne').mul contDiff_const

include hU hpos in
lemma christoffel_smooth (k i j : Fin 3) :
    ContDiff ℝ ∞ (christoffel (fun y ↦ U y • (1 : Mat3)) k i j) := by
  unfold christoffel
  exact ContDiff.sum fun l _ ↦ ((conf_inv_smooth hU hpos k l).mul
    (((partial_smooth _ (conf_smooth hU _ _)).add (partial_smooth _ (conf_smooth hU _ _))).sub
      (partial_smooth _ (conf_smooth hU _ _)))).div_const 2

include hU hpos in
lemma ricci_smooth (i j : Fin 3) : ContDiff ℝ ∞ (ricci (fun y ↦ U y • (1 : Mat3)) i j) := by
  have hΓ := christoffel_smooth hU hpos
  unfold ricci
  exact ContDiff.sum fun k _ ↦ ((partial_smooth _ (hΓ _ _ _)).sub (partial_smooth _ (hΓ _ _ _))).add
    (ContDiff.sum fun l _ ↦ ((hΓ _ _ _).mul (hΓ _ _ _)).sub ((hΓ _ _ _).mul (hΓ _ _ _)))

include hU hpos in
lemma scalar_smooth : ContDiff ℝ ∞ (scalarCoord (fun y ↦ U y • (1 : Mat3))) := by
  unfold scalarCoord
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (conf_inv_smooth hU hpos i j).mul (ricci_smooth hU hpos i j)

include hU hpos in
lemma normSq_smooth {S : Coord3 → Mat3} (hS : ∀ i j, ContDiff ℝ ∞ fun y ↦ S y i j) :
    ContDiff ℝ ∞ (normSqCoord (fun y ↦ U y • (1 : Mat3)) S) := by
  unfold normSqCoord
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    (((conf_inv_smooth hU hpos i k).mul (conf_inv_smooth hU hpos j l)).mul (hS i j)).mul (hS k l)

end Smooth

/-! ### Translation invariance -/

lemma partial_translate {f : Coord3 → ℝ} {v : Coord3} (hf : ∀ z, f (z + v) = f z) (i : Fin 3) (y : Coord3) :
    partialCoord i f (y + v) = partialCoord i f y := by
  unfold partialCoord
  rw [← fderiv_comp_add_right v]
  simp only [hf]

lemma christoffel_translate {h : Coord3 → Mat3} {v : Coord3} (hh : ∀ z, h (z + v) = h z) (k i j : Fin 3)
    (y : Coord3) : christoffel h k i j (y + v) = christoffel h k i j y := by
  have hp (l a b : Fin 3) := partial_translate (f := fun z ↦ h z a b) (v := v) (fun z ↦ by simp only [hh]) l y
  simp only [christoffel, hp, hh]

lemma ricci_translate {h : Coord3 → Mat3} {v : Coord3} (hh : ∀ z, h (z + v) = h z) (i j : Fin 3)
    (y : Coord3) : ricci h i j (y + v) = ricci h i j y := by
  have hp (l a b c : Fin 3) := partial_translate (f := christoffel h a b c) (v := v)
    (christoffel_translate hh a b c) l y
  simp only [ricci, hp, christoffel_translate hh]

lemma scalar_translate {h : Coord3 → Mat3} {v : Coord3} (hh : ∀ z, h (z + v) = h z)
    (y : Coord3) : scalarCoord h (y + v) = scalarCoord h y := by
  simp only [scalarCoord, ricci_translate hh, hh]

/-! ### Functions of the first coordinate -/

lemma partial_first {g : ℝ → ℝ} {g' : ℝ} {y : Coord3} (hg : HasDerivAt g g' (y 0)) (i : Fin 3) :
    partialCoord i (fun z ↦ g (z 0)) y = if i = 0 then g' else 0 := by
  have hproj : HasFDerivAt (fun z : Coord3 ↦ z 0) (EuclideanSpace.proj (0 : Fin 3) : Coord3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin 3) : Coord3 →L[ℝ] ℝ).hasFDerivAt
  have hcomp := (hg.comp_hasFDerivAt y hproj).fderiv
  unfold partialCoord
  have hfun : (fun z : Coord3 ↦ g (z 0)) = g ∘ fun z : Coord3 ↦ z 0 := rfl
  rw [hfun, hcomp]
  fin_cases i <;> simp [e]

lemma first_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun z : Coord3 ↦ g (z 0) :=
  hg.comp (EuclideanSpace.proj (0 : Fin 3) : Coord3 →L[ℝ] ℝ).contDiff

/-- The Christoffel symbols of `u(x) δ`. -/
lemma christoffel_first {u : ℝ → ℝ} {u' : ℝ} {y : Coord3} (hu : HasDerivAt u u' (y 0)) (hpos : ∀ x, 0 < u x)
    (k i j : Fin 3) :
    christoffel (fun z ↦ u (z 0) • (1 : Mat3)) k i j y = u' / (2 * u (y 0)) *
      ((if i = 0 ∧ k = j then 1 else 0) + (if j = 0 ∧ i = k then 1 else 0) - (if k = 0 ∧ i = j then 1 else 0)) := by
  have hp (l a b : Fin 3) : partialCoord l (fun z ↦ (u (z 0) • (1 : Mat3)) a b) y =
      if l = 0 then u' * (1 : Mat3) a b else 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact partial_first (g := fun x ↦ u x * (1 : Mat3) a b) (hu.mul_const _) l
  have hne := (hpos (y 0)).ne'
  simp only [christoffel, hp]
  simp only [inv_conf hne, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> field_simp

/-- The coefficients of the shear. -/
def shearDiag (i : Fin 3) : ℝ := if i = 0 then 1 else -1 / 2

/-- The divergence of a trace-free diagonal tensor that depends on the first coordinate. -/
lemma divergence_first {u g : ℝ → ℝ} {u' g' : ℝ} {y : Coord3} (hu : HasDerivAt u u' (y 0))
    (hg : HasDerivAt g g' (y 0)) (hpos : ∀ x, 0 < u x) (i : Fin 3) :
    ∑ j, ∑ k, (u (y 0) • (1 : Mat3))⁻¹ j k * covTensor (fun z ↦ u (z 0) • (1 : Mat3))
      (fun z ↦ Matrix.diagonal fun a ↦ g (z 0) * shearDiag a) k i j y =
      if i = 0 then (g' + g (y 0) * u' / (2 * u (y 0))) / u (y 0) else 0 := by
  have hp (l a b : Fin 3) : partialCoord l (fun z ↦ Matrix.diagonal (fun c ↦ g (z 0) * shearDiag c) a b) y =
      if l = 0 then g' * (if a = b then shearDiag a else 0) else 0 := by
    have hfun : (fun z : Coord3 ↦ Matrix.diagonal (fun c ↦ g (z 0) * shearDiag c) a b) =
        fun z ↦ g (z 0) * (if a = b then shearDiag a else 0) := by
      funext z
      by_cases hab : a = b <;> simp [Matrix.diagonal_apply, hab]
    rw [hfun]
    exact partial_first (g := fun x ↦ g x * (if a = b then shearDiag a else 0)) (hg.mul_const _) l
  have hne := (hpos (y 0)).ne'
  simp only [covTensor, hp, christoffel_first hu hpos]
  simp only [inv_conf hne, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> simp [Matrix.one_apply, shearDiag, Matrix.diagonal_apply] <;> field_simp <;> ring

lemma trace_first {u g : ℝ → ℝ} (hpos : ∀ x, 0 < u x) (y : Coord3) :
    traceCoord (fun z ↦ u (z 0) • (1 : Mat3)) (fun z ↦ Matrix.diagonal fun a ↦ g (z 0) * shearDiag a) y = 0 := by
  simp only [traceCoord, inv_conf (hpos (y 0)).ne', Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  simp [Matrix.one_apply, shearDiag, Matrix.diagonal_apply]
  ring

lemma normSq_first {u g : ℝ → ℝ} (hpos : ∀ x, 0 < u x) (y : Coord3) :
    normSqCoord (fun z ↦ u (z 0) • (1 : Mat3)) (fun z ↦ Matrix.diagonal fun a ↦ g (z 0) * shearDiag a) y =
      3 / 2 * g (y 0) ^ 2 / u (y 0) ^ 2 := by
  have hne := (hpos (y 0)).ne'
  simp only [normSqCoord, inv_conf hne, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  simp [Matrix.one_apply, shearDiag, Matrix.diagonal_apply]
  field_simp
  ring


/-! ### Integrals over the period cell -/

/-- The basis of `ℝ³` that generates the lattice. -/
def cellBasis {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) : Module.Basis (Fin 3) ℝ Coord3 :=
  basisOfLinearIndependentOfCardEqFinrank hL (by simp)

lemma cellBasis_apply {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) (i : Fin 3) : cellBasis hL i = L i := by
  simp [cellBasis]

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

section Cell

variable {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L)

include hL in
lemma cell_measurable : MeasurableSet (cell L) := by
  rw [cell_eq hL]; exact ZSpan.fundamentalDomain_measurableSet _

include hL in
lemma cell_bounded : Bornology.IsBounded (cell L) := by
  rw [cell_eq hL]; exact ZSpan.fundamentalDomain_isBounded _

include hL in
lemma cell_volume_ne_zero : volume (cell L) ≠ 0 := by
  rw [cell_eq hL]; exact ZSpan.measure_fundamentalDomain_ne_zero _

include hL in
lemma cell_integrable {f : Coord3 → ℝ} (hf : Continuous f) : IntegrableOn f (cell L) :=
  (hf.continuousOn.integrableOn_compact (cell_bounded hL).isCompact_closure).mono_set subset_closure

include hL in
lemma cell_integral_pos {f : Coord3 → ℝ} (hf : Continuous f) (hpos : ∀ y, 0 < f y) : 0 < ∫ y in cell L, f y := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le) (cell_integrable hL hf)]
  have hsupp : Function.support f = univ := by
    ext y; simp [(hpos y).ne']
  rw [hsupp, Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.2 (cell_volume_ne_zero hL)

include hL in
lemma exists_mem_cell {f : Coord3 → ℝ} (hper : Periodic3 L f) (y : Coord3) : ∃ z ∈ cell L, f z = f y := by
  have hspan : ∀ v ∈ Submodule.span ℤ (range (cellBasis hL)), ∀ z, f (z + v) = f z := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro z
      rw [cellBasis_apply]; exact hper z i
    | zero => simp
    | add a b _ _ iha ihb => intro z; rw [← add_assoc, ihb, iha]
    | smul c a _ iha =>
      intro z
      have hper' : Function.Periodic f a := iha
      exact hper'.zsmul c z
  refine ⟨ZSpan.fract (cellBasis hL) y, ?_, ?_⟩
  · rw [cell_eq hL]; exact ZSpan.fract_mem_fundamentalDomain _ _
  · rw [ZSpan.fract_apply, sub_eq_add_neg]
    exact hspan _ (neg_mem (Subtype.property _)) y

include hL in
lemma periodic_bounded {f : Coord3 → ℝ} (hf : Continuous f) (hper : Periodic3 L f) : ∃ C, ∀ y, |f y| ≤ C := by
  obtain ⟨C, hC⟩ := (cell_bounded hL).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := exists_mem_cell hL hper y
  rw [← hzy]
  exact hC z (subset_closure hz)

end Cell

/-! ### The cube -/

lemma cube_independent : LinearIndependent ℝ cube := by
  have hbase : LinearIndependent ℝ e := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    convert this using 1
    funext i
    simp [e]
  have hunit : (2 * Real.pi) ≠ 0 := by positivity
  exact hbase.units_smul fun _ ↦ Units.mk0 _ hunit

lemma periodic_first {α : Type} {g : ℝ → α} (hg : ∀ x, g (x + 2 * Real.pi) = g x) :
    Periodic3 cube fun y ↦ g (y 0) := by
  intro y i
  fin_cases i <;> simp [cube, e, hg]

lemma mem_cube {y : Coord3} (hy : ∀ i, y i ∈ Ico 0 (2 * Real.pi)) : y ∈ cell cube := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨fun i ↦ y i / (2 * Real.pi), fun i ↦ ⟨div_nonneg (hy i).1 hpi.le, (div_lt_one hpi).2 (hy i).2⟩, ?_⟩
  ext i
  fin_cases i <;> simp [cube, e, Fin.sum_univ_three]

/-- A non-negative continuous function of the first coordinate that is positive somewhere in `(0, 2π)` has a
positive integral over the cube. -/
lemma cube_integral_pos {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x) {p : ℝ} (hp : p ∈ Ioo 0 (2 * Real.pi))
    (hgp : 0 < g p) : 0 < ∫ y in cell cube, g (y 0) := by
  have hcont : Continuous fun y : Coord3 ↦ g (y 0) := by fun_prop
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ hnn _) (cell_integrable cube_independent hcont)]
  have hcoord (i : Fin 3) : Continuous fun y : Coord3 ↦ y i := by fun_prop
  let box : Set Coord3 := {y | 0 < g (y 0)} ∩ ⋂ i, (fun y : Coord3 ↦ y i) ⁻¹' Ioo 0 (2 * Real.pi)
  have hopen : IsOpen box :=
    (isOpen_lt continuous_const hcont).inter (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (hcoord i))
  have hne : box.Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ ↦ p, hgp, ?_⟩
    simp only [mem_iInter, mem_preimage]
    exact fun _ ↦ hp
  have hsub : box ⊆ cell cube := by
    intro y hy
    have hy' := mem_iInter.1 hy.2
    exact mem_cube fun i ↦ ⟨(hy' i).1.le, (hy' i).2⟩
  calc 0 < volume box := hopen.measure_pos volume hne
    _ = volume.restrict (cell cube) box := (Measure.restrict_eq_self _ hsub).symm
    _ ≤ _ := measure_mono fun y hy ↦ (hy.1 : 0 < g (y 0)).ne'


/-! ### Linearity of the average -/

section Mean

variable {L : Fin 3 → Coord3} (T : TorusData L)

lemma density_weight_continuous : Continuous fun y ↦ Real.sqrt (T.h y).det := by
  have hcont : Continuous T.h := continuous_pi fun i ↦ continuous_pi fun j ↦ (T.smooth_metric i j).continuous
  exact Real.continuous_sqrt.comp hcont.matrix_det

lemma density_weight_pos (y : Coord3) : 0 < Real.sqrt (T.h y).det := Real.sqrt_pos.2 (T.posDef y).det_pos

lemma weight_integral_pos : 0 < ∫ y in cell L, Real.sqrt (T.h y).det :=
  cell_integral_pos T.independent (density_weight_continuous T) (density_weight_pos T)

lemma weighted_integrable {f : Coord3 → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y ↦ f y * Real.sqrt (T.h y).det) (cell L) :=
  cell_integrable T.independent (hf.mul (density_weight_continuous T))

lemma mean_add {f g : Coord3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    T.mean (fun y ↦ f y + g y) = T.mean f + T.mean g := by
  simp only [TorusData.mean, meanCell, add_mul]
  rw [integral_add (weighted_integrable T hf) (weighted_integrable T hg), add_div]

lemma mean_mul (c : ℝ) (f : Coord3 → ℝ) : T.mean (fun y ↦ c * f y) = c * T.mean f := by
  simp only [TorusData.mean, meanCell, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

lemma mean_const (c : ℝ) : T.mean (fun _ ↦ c) = c := by
  simp only [TorusData.mean, meanCell]
  rw [integral_const_mul, mul_div_assoc, div_self (weight_integral_pos T).ne', mul_one]

lemma mean_mono {f g : Coord3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ y, f y ≤ g y) :
    T.mean f ≤ T.mean g := by
  simp only [TorusData.mean, meanCell]
  refine div_le_div_of_nonneg_right ?_ (weight_integral_pos T).le
  exact integral_mono (weighted_integrable T hf) (weighted_integrable T hg) fun y ↦
    mul_le_mul_of_nonneg_right (hfg y) (density_weight_pos T y).le

lemma mean_pos {f : Coord3 → ℝ} (hf : Continuous f) (hpos : ∀ y, 0 < f y) : 0 < T.mean f :=
  div_pos (cell_integral_pos T.independent (hf.mul (density_weight_continuous T))
    fun y ↦ mul_pos (hpos y) (density_weight_pos T y)) (weight_integral_pos T)

lemma variance_eq : T.variance = T.mean (fun y ↦ T.θ y ^ 2) - T.mean T.θ ^ 2 := by
  have hθ : Continuous T.θ := T.smooth_expansion.continuous
  have hfun : (fun y ↦ (T.θ y - T.mean T.θ) ^ 2) =
      fun y ↦ T.θ y ^ 2 + ((-2 * T.mean T.θ) * T.θ y + T.mean T.θ ^ 2) := by
    funext y; ring
  rw [TorusData.variance, hfun, mean_add T (by fun_prop) (by fun_prop), mean_add T (by fun_prop) (by fun_prop),
    mean_mul, mean_const]
  ring

variable {T}

lemma scalar_continuous (hT : T.IsConformallyFlat) : Continuous (scalarCoord T.h) := by
  obtain ⟨ψ, hψ, -, hpos, hh⟩ := hT
  rw [show T.h = fun y ↦ ψ y ^ 4 • (1 : Mat3) from funext hh]
  exact (scalar_smooth (hψ.pow 4) fun y ↦ pow_pos (hpos y) 4).continuous

lemma normSq_continuous (hT : T.IsConformallyFlat) : Continuous (normSqCoord T.h T.s) := by
  obtain ⟨ψ, hψ, -, hpos, hh⟩ := hT
  rw [show T.h = fun y ↦ ψ y ^ 4 • (1 : Mat3) from funext hh]
  exact (normSq_smooth (hψ.pow 4) (fun y ↦ pow_pos (hpos y) 4) T.smooth_shear).continuous

lemma density_continuous (hT : T.IsConformallyFlat) : Continuous T.density := by
  have hθ : Continuous T.θ := T.smooth_expansion.continuous
  exact ((scalar_continuous hT).add (by fun_prop)).sub (normSq_continuous hT)

/-- The averaged Hamiltonian constraint `16πG⟨ρ⟩ = ⟨R⟩ + ⅔⟨θ⟩² + Q`. -/
lemma mean_density (hT : T.IsConformallyFlat) :
    T.mean T.density = T.mean (scalarCoord T.h) + 2 / 3 * T.mean T.θ ^ 2 + T.backreaction := by
  have hθ : Continuous T.θ := T.smooth_expansion.continuous
  have hR := scalar_continuous hT
  have hN := normSq_continuous hT
  have hfun : T.density = fun y ↦ scalarCoord T.h y + (2 / 3 * T.θ y ^ 2 + (-1) * normSqCoord T.h T.s y) := by
    funext y; rw [TorusData.density]; ring
  rw [hfun, mean_add T hR (by fun_prop), mean_add T (by fun_prop) (by fun_prop), mean_mul, mean_mul,
    TorusData.backreaction, variance_eq]
  ring

lemma mean_scalar_nonneg (hT : T.IsConformallyFlat) : 0 ≤ T.mean (scalarCoord T.h) := by
  obtain ⟨ψ, hψ, hper, hpos, hh⟩ := hT
  rw [TorusData.mean, show T.h = fun y ↦ ψ y ^ 4 • (1 : Mat3) from funext hh]
  exact (theorem_4 T.independent hψ hper hpos).2.2.2.1

/-- The upper bound of Corollary 1. -/
lemma ratio_le (hT : T.IsConformallyFlat) (hρ : ∀ y, 0 < T.density y) :
    T.backreaction / (T.mean T.density / 4) ≤ 4 := by
  have hpos := mean_pos T (density_continuous hT) hρ
  rw [div_le_iff₀ (by positivity)]
  have hmean := mean_density hT
  have hR := mean_scalar_nonneg hT
  nlinarith [sq_nonneg (T.mean T.θ)]

end Mean

/-! ### The profile functions -/

/-- For each `n ≥ 0` there are a conformal factor `ψ ≥ 1` and a profile `0 ≤ f ≤ 1` of one variable with
`ψ⁶ = 1` wherever `f' ≠ 0`, and with the averages of `w = 1 + n² b₀ + n b₁`, `ψ = w^{1/6}`. -/
lemma exists_profile {n : ℝ} (hn : 0 ≤ n) : ∃ ψ f : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ f ∧
    (∀ x, ψ (x + 2 * Real.pi) = ψ x) ∧ (∀ x, f (x + 2 * Real.pi) = f x) ∧ (∀ x, 1 ≤ ψ x) ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x, ψ x ^ 6 * deriv f x = deriv f x) ∧
    (∫ y in cell cube, ψ (y 0) ^ 6) = (1 + n + n ^ 2) * ∫ _ in cell cube, (1 : ℝ) ∧
    ∀ k : ℕ, k ≠ 0 → (∫ y in cell cube, f (y 0) ^ k * ψ (y 0) ^ 6) =
      (∫ y in cell cube, f (y 0) ^ k) + n * ∫ _ in cell cube, (1 : ℝ) := by
  let B := Real.smoothTransition
  have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff
  let p₀ : ℝ → ℝ := fun x ↦ B (2 * Real.cos x - 1)
  let p₁ : ℝ → ℝ := fun x ↦ B (-2 * Real.cos x - 1)
  let f : ℝ → ℝ := fun x ↦ B ((1 - 2 * Real.cos x) / 2)
  have hcos : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have hs₀ : ContDiff ℝ ∞ p₀ := hB.comp ((contDiff_const.mul hcos).sub contDiff_const)
  have hs₁ : ContDiff ℝ ∞ p₁ := hB.comp ((contDiff_const.mul hcos).sub contDiff_const)
  have hsf : ContDiff ℝ ∞ f := hB.comp ((contDiff_const.sub (contDiff_const.mul hcos)).div_const 2)
  have hnn₀ (x : ℝ) : 0 ≤ p₀ x := Real.smoothTransition.nonneg _
  have hnn₁ (x : ℝ) : 0 ≤ p₁ x := Real.smoothTransition.nonneg _
  have hz₀ {x : ℝ} (hx : Real.cos x ≤ 1 / 2) : p₀ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hz₁ {x : ℝ} (hx : -1 / 2 ≤ Real.cos x) : p₁ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hf₀ {x : ℝ} (hx : 1 / 2 < Real.cos x) : f x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hf₁ {x : ℝ} (hx : Real.cos x < -1 / 2) : f x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hpi := Real.pi_pos
  have hI₀ : 0 < ∫ y in cell cube, p₀ (y 0) := by
    refine cube_integral_pos hs₀.continuous hnn₀ (p := Real.pi / 4) ⟨by linarith, by linarith⟩ ?_
    refine Real.smoothTransition.pos_of_pos ?_
    have hanti := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := Real.pi / 4) (y := Real.pi / 3)
      (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_three] at hanti
    linarith
  have hI₁ : 0 < ∫ y in cell cube, p₁ (y 0) := by
    refine cube_integral_pos hs₁.continuous hnn₁ (p := Real.pi) ⟨by linarith, by linarith⟩ ?_
    refine Real.smoothTransition.pos_of_pos ?_
    rw [Real.cos_pi]; norm_num
  have hint {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : IntegrableOn (fun y : Coord3 ↦ g (y 0)) (cell cube) :=
    cell_integrable cube_independent (first_smooth hg).continuous
  let V : ℝ := ∫ _ in cell cube, (1 : ℝ)
  have hV : 0 < V := cell_integral_pos cube_independent continuous_const fun _ ↦ one_pos
  let β₀ : ℝ := V / ∫ y in cell cube, p₀ (y 0)
  let β₁ : ℝ := V / ∫ y in cell cube, p₁ (y 0)
  have hβ₀ : 0 < β₀ := div_pos hV hI₀
  have hβ₁ : 0 < β₁ := div_pos hV hI₁
  have hβI₀ : β₀ * ∫ y in cell cube, p₀ (y 0) = V := div_mul_cancel₀ _ hI₀.ne'
  have hβI₁ : β₁ * ∫ y in cell cube, p₁ (y 0) = V := div_mul_cancel₀ _ hI₁.ne'
  let w : ℝ → ℝ := fun x ↦ 1 + (n ^ 2 * β₀ * p₀ x + n * β₁ * p₁ x)
  have hsw : ContDiff ℝ ∞ w :=
    contDiff_const.add ((contDiff_const.mul hs₀).add (contDiff_const.mul hs₁))
  have hw (x : ℝ) : 1 ≤ w x := by
    have h₀ := mul_nonneg (mul_nonneg (sq_nonneg n) hβ₀.le) (hnn₀ x)
    have h₁ := mul_nonneg (mul_nonneg hn hβ₁.le) (hnn₁ x)
    simp only [w]; linarith
  have hroot (x : ℝ) : (w x ^ (1 / 6 : ℝ)) ^ 6 = w x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hw x])]
    norm_num
  have hcosper (x : ℝ) : Real.cos (x + 2 * Real.pi) = Real.cos x := Real.cos_add_two_pi x
  refine ⟨fun x ↦ w x ^ (1 / 6 : ℝ), f, hsw.rpow_const_of_ne fun x ↦ by linarith [hw x], hsf, ?_, ?_, ?_,
    fun x ↦ Real.smoothTransition.nonneg _, fun x ↦ Real.smoothTransition.le_one _, ?_, ?_, ?_⟩
  · intro x; simp only [w, p₀, p₁, hcosper]
  · intro x; simp only [f, hcosper]
  · intro x; exact Real.one_le_rpow (hw x) (by norm_num)
  · intro x
    simp only [hroot]
    rcases lt_or_ge (1 / 2) (Real.cos x) with hx | hx
    · have hev : f =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Real.continuous_cos).mem_nhds hx) fun z hz ↦ hf₀ hz
      rw [hev.deriv_eq]; simp
    rcases lt_or_ge (Real.cos x) (-1 / 2) with hx' | hx'
    · have hev : f =ᶠ[nhds x] fun _ ↦ 1 :=
        Filter.eventuallyEq_of_mem ((isOpen_lt Real.continuous_cos continuous_const).mem_nhds hx') fun z hz ↦ hf₁ hz
      rw [hev.deriv_eq]; simp
    · simp only [w, hz₀ hx, hz₁ hx']; ring
  · simp only [hroot, w]
    rw [integral_add (hint contDiff_const) (hint (g := fun x ↦ n ^ 2 * β₀ * p₀ x + n * β₁ * p₁ x)
        ((contDiff_const.mul hs₀).add (contDiff_const.mul hs₁))),
      integral_add (hint (contDiff_const.mul hs₀)) (hint (contDiff_const.mul hs₁)), integral_const_mul,
      integral_const_mul, mul_assoc, mul_assoc, hβI₀, hβI₁]
    simp only [V]; ring
  · intro k hk
    have hfun (y : Coord3) : f (y 0) ^ k * (w (y 0) ^ (1 / 6 : ℝ)) ^ 6 = f (y 0) ^ k + n * β₁ * p₁ (y 0) := by
      rw [hroot]
      simp only [w]
      rcases lt_or_ge (1 / 2) (Real.cos (y 0)) with hx | hx
      · rw [hf₀ hx, hz₁ (by linarith), zero_pow hk]; ring
      rcases lt_or_ge (Real.cos (y 0)) (-1 / 2) with hx' | hx'
      · rw [hf₁ hx', hz₀ hx, one_pow]; ring
      · rw [hz₀ hx, hz₁ hx']; ring
    simp only [hfun]
    rw [integral_add (hint (hsf.pow k)) (hint (contDiff_const.mul hs₁)), integral_const_mul, mul_assoc, hβI₁]

/-! ### The data of the sharp family -/

/-- The data `h = ψ⁴ δ`, `θ = τ (1 + n f)`, `s = ψ⁴ (2τnf/(3ψ⁶)) diag(1, -½, -½)`. -/
lemma exists_data {ψ f : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hψper : ∀ x, ψ (x + 2 * Real.pi) = ψ x) (hfper : ∀ x, f (x + 2 * Real.pi) = f x) (hψ1 : ∀ x, 1 ≤ ψ x)
    (hflat : ∀ x, ψ x ^ 6 * deriv f x = deriv f x) (n τ : ℝ) :
    ∃ T : TorusData cube, T.IsConformallyFlat ∧ T.h = (fun y ↦ ψ (y 0) ^ 4 • (1 : Mat3)) ∧
      T.θ = (fun y ↦ τ * (1 + n * f (y 0))) ∧
      ∀ y, normSqCoord T.h T.s y = 2 / 3 * τ ^ 2 * n ^ 2 * f (y 0) ^ 2 / ψ (y 0) ^ 12 := by
  have hpos (x : ℝ) : 0 < ψ x := by linarith [hψ1 x]
  have hpos4 (x : ℝ) : 0 < ψ x ^ 4 := pow_pos (hpos x) 4
  let g : ℝ → ℝ := fun x ↦ 2 * τ * n / 3 * (f x / ψ x ^ 2)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hf.div (hψ.pow 2) fun x ↦ (pow_pos (hpos x) 2).ne')
  refine ⟨{
    h := fun y ↦ ψ (y 0) ^ 4 • (1 : Mat3)
    θ := fun y ↦ τ * (1 + n * f (y 0))
    s := fun y ↦ Matrix.diagonal fun a ↦ g (y 0) * shearDiag a
    independent := cube_independent
    periodic := ⟨periodic_first (g := fun x ↦ ψ x ^ 4 • (1 : Mat3)) fun x ↦ by simp only [hψper],
      periodic_first (g := fun x ↦ τ * (1 + n * f x)) fun x ↦ by simp only [hfper],
      periodic_first (g := fun x ↦ (Matrix.diagonal fun a ↦ g x * shearDiag a : Mat3)) fun x ↦ by
        simp only [g, hfper, hψper]⟩
    smooth_metric := conf_smooth ((first_smooth hψ).pow 4)
    smooth_expansion := contDiff_const.mul (contDiff_const.add (contDiff_const.mul (first_smooth hf)))
    smooth_shear := fun i j ↦ by
      by_cases hij : i = j
      · simp only [Matrix.diagonal_apply, hij, if_true]
        exact (first_smooth hg).mul contDiff_const
      · simp only [Matrix.diagonal_apply, hij, if_false]
        exact contDiff_const
    posDef := fun y ↦ Matrix.PosDef.one.smul (hpos4 _)
    symm := fun y ↦ Matrix.isSymm_diagonal _
    traceFree := trace_first (u := fun x ↦ ψ x ^ 4) hpos4
    momentum := fun y i ↦ ?_ }, ⟨fun y ↦ ψ (y 0), first_smooth hψ, periodic_first hψper, fun y ↦ hpos _, fun y ↦ rfl⟩,
    rfl, rfl, fun y ↦ ?_⟩
  · have hdψ : HasDerivAt ψ (deriv ψ (y 0)) (y 0) := (hψ.differentiable (by simp) _).hasDerivAt
    have hdf : HasDerivAt f (deriv f (y 0)) (y 0) := (hf.differentiable (by simp) _).hasDerivAt
    have hdg : HasDerivAt g _ (y 0) :=
      (hdf.div (hdψ.pow 2) (pow_pos (hpos _) 2).ne').const_mul (2 * τ * n / 3)
    have hdu : HasDerivAt (fun x ↦ ψ x ^ 4) _ (y 0) := hdψ.pow 4
    have hdθ : HasDerivAt (fun x ↦ τ * (1 + n * f x)) _ (y 0) := ((hdf.const_mul n).const_add 1).const_mul τ
    rw [partial_first hdθ i]
    refine (divergence_first hdu hdg hpos4 i).trans ?_
    split_ifs
    · have hne := (hpos (y 0)).ne'
      have hfl : deriv f (y 0) / ψ (y 0) ^ 6 = deriv f (y 0) := by
        rw [div_eq_iff (pow_ne_zero 6 hne), mul_comm, hflat]
      refine Eq.trans ?_ (congrArg (fun d ↦ 2 / 3 * (τ * (n * d))) hfl)
      simp only [g, Pi.pow_apply]
      field_simp
      ring
    · simp
  · refine (normSq_first (u := fun x ↦ ψ x ^ 4) (g := g) hpos4 y).trans ?_
    have hne := (hpos (y 0)).ne'
    simp only [g]
    field_simp

/-- The quotient of the sharp family is at least `4 - 24/n`. -/
lemma exists_ratio {n : ℝ} (hn : 6 ≤ n) : ∃ T : TorusData cube, T.IsConformallyFlat ∧ (∀ y, 0 < T.density y) ∧
    4 - 24 / n ≤ T.backreaction / (T.mean T.density / 4) := by
  obtain ⟨ψ, f, hψ, hf, hψper, hfper, hψ1, hf0, hf1, hflat, hw, hfw⟩ := exists_profile (n := n) (by linarith)
  have hpos (x : ℝ) : 0 < ψ x := by linarith [hψ1 x]
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, |scalarCoord (fun y ↦ ψ (y 0) ^ 4 • (1 : Mat3)) y| ≤ C := by
    refine periodic_bounded cube_independent
      (scalar_smooth ((first_smooth hψ).pow 4) fun y ↦ pow_pos (hpos _) 4).continuous fun y i ↦ ?_
    exact scalar_translate (fun z ↦ periodic_first (g := fun x ↦ ψ x ^ 4 • (1 : Mat3))
      (fun x ↦ by simp only [hψper]) z i) y
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let τ : ℝ := C + 1
  have hτC : 2 * C + 1 ≤ τ ^ 2 := by simp only [τ]; nlinarith
  obtain ⟨T, hT, hh, hθ, hN⟩ := exists_data hψ hf hψper hfper hψ1 hflat n τ
  have hfc : Continuous fun y : Coord3 ↦ f (y 0) := (first_smooth hf).continuous
  have hR (y : Coord3) : |scalarCoord T.h y| ≤ C := by rw [hh]; exact hC y
  -- the shear is bounded by the expansion
  have hNle (y : Coord3) : normSqCoord T.h T.s y ≤ 2 / 3 * τ ^ 2 * n ^ 2 * f (y 0) ^ 2 := by
    rw [hN]
    exact div_le_self (by positivity) (one_le_pow₀ (hψ1 _))
  have hρ (y : Coord3) : 0 < T.density y := by
    have hRy := (abs_le.1 (hR y)).1
    have hNy := hNle y
    have hnf : 0 ≤ τ ^ 2 * (n * f (y 0)) := mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (hf0 _))
    rw [TorusData.density, hθ]
    nlinarith
  refine ⟨T, hT, hρ, ?_⟩
  -- the averages
  let V : ℝ := ∫ _ in cell cube, (1 : ℝ)
  have hV : 0 < V := cell_integral_pos cube_independent continuous_const fun _ ↦ one_pos
  let P : ℝ := 1 + n + n ^ 2
  have hP : 0 < P := by simp only [P]; positivity
  have hmean (F : Coord3 → ℝ) : T.mean F = (∫ y in cell cube, F y * ψ (y 0) ^ 6) / (P * V) := by
    simp only [TorusData.mean, meanCell, hh, sqrt_det_conf (hpos _)]
    rw [hw]
  have hfk {k : ℕ} (hk : k ≠ 0) : T.mean (fun y ↦ f (y 0) ^ k) = ((∫ y in cell cube, f (y 0) ^ k) / V + n) / P := by
    rw [hmean, hfw k hk]
    simp only [V] at hV ⊢
    field_simp
  have hA0 (k : ℕ) : 0 ≤ (∫ y in cell cube, f (y 0) ^ k) / V :=
    div_nonneg (integral_nonneg fun y ↦ pow_nonneg (hf0 _) k) hV.le
  have hA1 (k : ℕ) : (∫ y in cell cube, f (y 0) ^ k) / V ≤ 1 := by
    rw [div_le_one hV]
    exact integral_mono (cell_integrable cube_independent (hfc.pow k))
      (cell_integrable cube_independent continuous_const) fun y ↦ pow_le_one₀ (hf0 _) (hf1 _)
  let x₁ : ℝ := T.mean fun y ↦ f (y 0) ^ 1
  let x₂ : ℝ := T.mean fun y ↦ f (y 0) ^ 2
  have hx₁0 : 0 ≤ n * x₁ := by
    simp only [x₁]; rw [hfk one_ne_zero]
    have := hA0 1
    positivity
  have hx₁1 : n * x₁ ≤ 1 := by
    simp only [x₁]; rw [hfk one_ne_zero, ← mul_div_assoc, div_le_one hP]
    have := hA1 1
    simp only [P]; nlinarith
  have hx₂ : n - 1 ≤ n ^ 2 * x₂ := by
    simp only [x₂]; rw [hfk two_ne_zero, ← mul_div_assoc, le_div_iff₀ hP]
    have := mul_nonneg (sq_nonneg n) (hA0 2)
    simp only [P]; nlinarith
  have hθ1 : T.mean T.θ = τ * (1 + n * x₁) := by
    have hfun : T.θ = fun y ↦ τ * (1 + n * f (y 0) ^ 1) := by rw [hθ]; simp only [pow_one]
    rw [hfun, mean_mul, mean_add T (by fun_prop) (by fun_prop), mean_const, mean_mul]
  have hθ2 : T.mean (fun y ↦ T.θ y ^ 2) = τ ^ 2 * (1 + (2 * n * x₁ + n ^ 2 * x₂)) := by
    have hfun : (fun y ↦ T.θ y ^ 2) =
        fun y ↦ τ ^ 2 * (1 + (2 * n * f (y 0) ^ 1 + n ^ 2 * f (y 0) ^ 2)) := by
      funext y; rw [hθ]; ring
    rw [hfun, mean_mul, mean_add T (by fun_prop) (by fun_prop), mean_const, mean_add T (by fun_prop) (by fun_prop),
      mean_mul, mean_mul]
  have hNmean : T.mean (normSqCoord T.h T.s) ≤ 2 / 3 * τ ^ 2 := by
    rw [hmean, div_le_iff₀ (mul_pos hP hV)]
    calc (∫ y in cell cube, normSqCoord T.h T.s y * ψ (y 0) ^ 6)
        ≤ ∫ _ in cell cube, 2 / 3 * τ ^ 2 * n ^ 2 * (1 : ℝ) := by
          refine integral_mono (cell_integrable cube_independent
            ((normSq_continuous hT).mul ((first_smooth hψ).continuous.pow 6)))
            (cell_integrable cube_independent continuous_const) fun y ↦ ?_
          have hψy := hpos (y 0)
          have hsq : f (y 0) ^ 2 ≤ 1 := pow_le_one₀ (hf0 _) (hf1 _)
          have h6 : 1 ≤ ψ (y 0) ^ 6 := one_le_pow₀ (hψ1 _)
          have heq : normSqCoord T.h T.s y * ψ (y 0) ^ 6 = 2 / 3 * τ ^ 2 * n ^ 2 * (f (y 0) ^ 2 / ψ (y 0) ^ 6) := by
            rw [hN]; field_simp
          show normSqCoord T.h T.s y * ψ (y 0) ^ 6 ≤ _
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_self (sq_nonneg _) h6).trans hsq
      _ = 2 / 3 * τ ^ 2 * n ^ 2 * V := integral_const_mul _ _
      _ ≤ 2 / 3 * τ ^ 2 * (P * V) := by
          have hP' : n ^ 2 ≤ P := by simp only [P]; linarith
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP' hV.le) (by positivity)
  have hRmean : T.mean (scalarCoord T.h) ≤ C := by
    refine (mean_mono T (scalar_continuous hT) continuous_const fun y ↦ (abs_le.1 (hR y)).2).trans ?_
    rw [mean_const]
  -- conclusion
  have hτ2 : 0 < τ ^ 2 := by linarith
  have hQ : 2 / 3 * (n - 3) * τ ^ 2 ≤ T.backreaction := by
    rw [TorusData.backreaction, variance_eq, hθ1, hθ2]
    have hx₁2 : (n * x₁) ^ 2 ≤ 1 := pow_le_one₀ hx₁0 hx₁1
    have hkey : 0 ≤ τ ^ 2 * (n ^ 2 * x₂ - (n * x₁) ^ 2 - (n - 2)) := mul_nonneg hτ2.le (by linarith)
    nlinarith
  have hD : T.mean T.density ≤ 4 * τ ^ 2 + T.backreaction := by
    rw [mean_density hT, hθ1]
    have hx₁4 : (1 + n * x₁) ^ 2 ≤ 4 := by nlinarith
    have hkey : 0 ≤ τ ^ 2 * (4 - (1 + n * x₁) ^ 2) := mul_nonneg hτ2.le (by linarith)
    nlinarith
  have hDpos := mean_pos T (density_continuous hT) hρ
  have hn0 : 0 < n := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hcoef : 0 ≤ 4 - 24 / n := by
    rw [sub_nonneg, div_le_iff₀ hn0]; linarith
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD (by norm_num)) hcoef).trans ?_
  rw [← sub_nonneg]
  have hident : T.backreaction - (4 - 24 / n) * ((4 * τ ^ 2 + T.backreaction) / 4) =
      (6 * T.backreaction - 4 * (n - 6) * τ ^ 2) / n := by
    field_simp; ring
  rw [hident]
  refine div_nonneg ?_ hn0.le
  nlinarith

/-- Each number below `4` is exceeded by a member of the sharp family. -/
lemma le_of_ratio_le {u : ℝ} (hu : ∀ T : TorusData cube, T.IsConformallyFlat → (∀ y, 0 < T.density y) →
    T.backreaction / (T.mean T.density / 4) ≤ u) : 4 ≤ u := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨T, hT, hρ, hr⟩ := exists_ratio (n := max 6 (24 / ε)) (le_max_left _ _)
  have hn : 24 / max 6 (24 / ε) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    calc 24 = ε * (24 / ε) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
  linarith [hu T hT hρ]

end Cor1

/-- **Theorem 4, the curvature parameter.** For conformally flat data on a torus with `H ≠ 0` one has
`Ω_R = -⟨R⟩/(6H²) ≤ 0`. -/
theorem theorem_4_omega {L : Fin 3 → Coord3} (T : TorusData L) (h : T.IsConformallyFlat) (hH : T.hubble ≠ 0) :
    T.omegaCurvature ≤ 0 := by
  have _ := hH
  obtain ⟨ψ, hψ, hper, hpos, hh⟩ := h
  have h1 := (theorem_4 T.independent hψ hper hpos).2.2.2.1
  rw [show (fun y ↦ ψ y ^ 4 • (1 : Mat3)) = T.h from (funext hh).symm] at h1
  rw [TorusData.omegaCurvature, neg_div, neg_nonpos]
  exact div_nonneg h1 (by positivity)

/-- **Corollary 1.** Over all smooth irrotational-dust data on conformally flat 3-tori with `ρ > 0`, the supremum of
`Q / (4πG⟨ρ⟩)` is exactly `4`: over all lattices together, and also on the torus `[0, 2π)³` alone. -/
theorem corollary_1 :
    IsLUB {r | ∃ (L : Fin 3 → Coord3) (T : TorusData L), T.IsConformallyFlat ∧ (∀ y, 0 < T.density y) ∧
      r = T.backreaction / (T.mean T.density / 4)} 4 ∧
    IsLUB {r | ∃ T : TorusData cube, T.IsConformallyFlat ∧ (∀ y, 0 < T.density y) ∧
      r = T.backreaction / (T.mean T.density / 4)} 4 := by
  refine ⟨⟨?_, fun u hu ↦ ?_⟩, ⟨?_, fun u hu ↦ ?_⟩⟩
  · rintro r ⟨L, T, hT, hρ, rfl⟩
    exact Cor1.ratio_le hT hρ
  · exact Cor1.le_of_ratio_le fun T hT hρ ↦ hu ⟨cube, T, hT, hρ, rfl⟩
  · rintro r ⟨T, hT, hρ, rfl⟩
    exact Cor1.ratio_le hT hρ
  · exact Cor1.le_of_ratio_le fun T hT hρ ↦ hu ⟨T, hT, hρ, rfl⟩

end CosmicBackreaction

end
