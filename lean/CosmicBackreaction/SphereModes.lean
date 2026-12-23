-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Defs
public import CosmicBackreaction.Geometry.Setup
public import CosmicBackreaction.Geometry.TheoremTwo
public import CosmicBackreaction.Geometry.Sphere
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

/-!
# The eigenvalues of `-Δ` on the unit sphere `S³` are `ℓ(ℓ+2)`

For a function `F` on `ℝ⁴` the Laplacian of its restriction to `S³` at `p` is `tr D²F - D²F(p, p) - 3 DF(p)`. For a
homogeneous polynomial `P` of degree `k` this is `ΔP - k(k+2) P`. The harmonic polynomial `Re (x₀ + i x₁)ⁿ` gives the
eigenvalue `n(n+2)`. An eigenfunction with another eigenvalue is orthogonal to all polynomials, by induction on the
degree, so it vanishes by the theorem of Stone and Weierstrass.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Spectrum

open Sphere

/-! ### The Laplacian of a restricted function -/

section Restriction

/-- The standard basis vector `εₐ` of `ℝ⁴`. -/
def basis4 (a : Fin 4) : E4 := EuclideanSpace.single a 1

theorem sum_basis4 (y : E4) : ∑ a, y a • basis4 a = y := by
  ext b
  simp [basis4, Finset.sum_apply, Pi.single_apply]

/-- The trace of a bilinear form over an orthonormal basis of `p^⊥`. -/
theorem sum_tangent (L : Coord3 →ₗᵢ[ℝ] E4) {p : E4} (hL : ∀ y, inner ℝ (L y) p = 0)
    (hp : inner ℝ p p = (1 : ℝ)) (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    ∑ i, B (L (e i)) (L (e i)) = ∑ a, B (basis4 a) (basis4 a) - B p p := by
  let T : E4 →ₗ[ℝ] E4 := (∑ a, (B.flip (basis4 a)).smulRight (basis4 a) : E4 →L[ℝ] E4).toLinearMap
  have hT (x y : E4) : inner ℝ y (T x) = B x y := by
    have h1 : T x = ∑ a, B x (basis4 a) • basis4 a := by simp [T, ContinuousLinearMap.sum_apply]
    have h2 : B x y = ∑ a, y a * B x (basis4 a) := by
      conv_lhs => rw [← sum_basis4 y]
      simp [map_sum]
    rw [h1, h2, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [real_inner_smul_right, basis4, EuclideanSpace.inner_single_right, mul_comm]
  let v : Fin 4 → E4 := Fin.cons p fun i ↦ L (e i)
  have hL' (y) : inner ℝ p (L y) = 0 := by rw [real_inner_comm, hL]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa [v] using hp
    · simp [v, hL', (Fin.succ_ne_zero j).symm]
    · simp [v, hL, Fin.succ_ne_zero i]
    · simp [v, inner_e_e, Matrix.one_apply]
  let b := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have h1 := T.trace_eq_sum_inner b
  have h2 := T.trace_eq_sum_inner (EuclideanSpace.basisFun (Fin 4) ℝ)
  simp only [hT] at h1 h2
  have hb (i : Fin 4) : b i = v i := by simp [b]
  have hb' (a : Fin 4) : EuclideanSpace.basisFun (Fin 4) ℝ a = basis4 a := by simp [basis4]
  simp only [hb, hb'] at h1 h2
  rw [h1, Fin.sum_univ_succ] at h2
  simp only [v, Fin.cons_zero, Fin.cons_succ] at h2
  linarith

/-- The derivative of the parametrization in the direction `eᵢ`. -/
def velocity (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) (i : Fin 3) (y : Coord3) : E4 :=
  factor y • L (e i) + (-(factor y ^ 2 / 2) * y i) • L y + (2 * (-(factor y ^ 2 / 2) * y i)) • p

theorem fderiv_param (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) (i : Fin 3) (y : Coord3) :
    fderiv ℝ (param L p) y (e i) = velocity L p i y := by
  rw [(hasFDerivAt_param L p y).fderiv]
  simp [velocity, inner_e]

theorem param_zero (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) : param L p 0 = p := by
  norm_num [param, factor_zero]

theorem hasFDerivAt_factor_zero : HasFDerivAt factor (0 : Coord3 →L[ℝ] ℝ) 0 := by
  refine HasFDerivAt.congr_fderiv (hasFDerivAt_factor 0) ?_
  ext v; simp

theorem velocity_zero (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) (i : Fin 3) : velocity L p i 0 = L (e i) := by
  simp [velocity, factor_zero]

/-- The second derivatives of the parametrization at the centre: `∂ⱼ∂ᵢψ(0) = -δᵢⱼ p`. -/
theorem hasFDerivAt_velocity (L : Coord3 →ₗᵢ[ℝ] E4) (p : E4) (i : Fin 3) :
    HasFDerivAt (velocity L p i) ((-(EuclideanSpace.proj i : Coord3 →L[ℝ] ℝ)).smulRight p) 0 := by
  have hf := (contDiff_factor.differentiable (by simp)) 0
  have hc : HasFDerivAt (fun y ↦ -(factor y ^ 2 / 2) * y i)
      ((-(factor 0 ^ 2 / 2)) • (EuclideanSpace.proj i : Coord3 →L[ℝ] ℝ)) 0 :=
    hasFDerivAt_mul_coord (f := fun y ↦ -(factor y ^ 2 / 2)) (by fun_prop) i
  have h := ((hasFDerivAt_factor_zero.smul_const (L (e i))).add
    (hc.smul L.toContinuousLinearMap.hasFDerivAt)).add ((hc.const_mul 2).smul_const p)
  refine HasFDerivAt.congr_fderiv h ?_
  ext v
  simp [factor_zero]

/-- The Laplacian of the restriction of `F` to the unit sphere is `tr D²F - D²F(p, p) - 3 DF(p)`. -/
theorem laplacian_restrict (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w))
    {F : E4 → ℝ} {F' : E4 → E4 →L[ℝ] ℝ} {F'' : E4 →L[ℝ] E4 →L[ℝ] ℝ} (p : Sphere3)
    (h1 : ∀ x, HasFDerivAt F (F' x) x) (h2 : HasFDerivAt F' F'' (p : E4)) :
    g.laplacian (fun q : Sphere3 ↦ F q) p =
      ∑ a, F'' (basis4 a) (basis4 a) - F'' p p - 3 * F' p p := by
  obtain ⟨-, L, hL, hc⟩ := exists_chart_formula p
  have hg' : g.coeff p = fun y ↦ (factor y ^ 2) • (1 : Mat3) := by
    have h := coeff_warped (u := fun _ ↦ 1) g (fun p v w ↦ by rw [hg, one_pow, one_mul]) p
    simpa only [one_mul] using h
  have hin : inChart (fun q : Sphere3 ↦ F q) p = fun y ↦ F (param L p y) :=
    funext fun y ↦ congrArg F (hc y)
  have hd (i : Fin 3) : partialCoord i (fun y ↦ F (param L p y)) =
      fun y ↦ F' (param L p y) (velocity L p i y) := by
    funext y
    have h := (h1 (param L p y)).comp y (hasFDerivAt_param L p y).differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
    rw [ContinuousLinearMap.comp_apply, fderiv_param]
  have hdd (i : Fin 3) : partialCoord i (fun y ↦ F' (param L p y) (velocity L p i y)) 0 =
      F'' (L (e i)) (L (e i)) - F' p p := by
    have h0 : HasFDerivAt F' F'' (param L p 0) := by rw [param_zero]; exact h2
    have h := (h0.comp 0 (hasFDerivAt_param L p 0).differentiableAt.hasFDerivAt).clm_apply
      (hasFDerivAt_velocity L p i)
    refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
    simp [fderiv_param, velocity_zero, param_zero, e_apply]
    ring
  have hW (k : Fin 3) : partialCoord k (fun y ↦ factor y ^ 2) 0 = 0 := by
    refine (DFunLike.congr_fun (hasFDerivAt_factor_zero.pow 2).fderiv (e k)).trans ?_
    simp
  have hΓ (k i j : Fin 3) : christoffel (fun y ↦ (factor y ^ 2) • (1 : Mat3)) k i j 0 = 0 := by
    rw [christoffel_conformal (W := fun y ↦ factor y ^ 2) (by simp [factor_zero])]
    simp [hW]
  have hH (i : Fin 3) : g.hessian (fun q : Sphere3 ↦ F q) p 0 i i = F'' (L (e i)) (L (e i)) - F' p p := by
    rw [Metric3.hessian, Matrix.of_apply, hin, hg', hd, hdd]
    simp [hΓ]
  have hT := sum_tangent L hL (inner_self_sphere p) F''
  rw [Metric3.laplacian, here_eq, Metric3.trace, hg']
  simp only [factor_zero, one_pow, one_smul, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hH]
  rw [Finset.sum_sub_distrib, hT]
  simp

end Restriction

/-! ### Homogeneous polynomials -/

section Polynomials

open MvPolynomial

/-- The value of a polynomial at a point of `ℝ⁴`. -/
def value (P : MvPolynomial (Fin 4) ℝ) (x : E4) : ℝ := eval (fun i ↦ x i) P

/-- The differential of a polynomial. -/
def valueD (P : MvPolynomial (Fin 4) ℝ) (x : E4) : E4 →L[ℝ] ℝ :=
  ∑ i, value (pderiv i P) x • (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)

theorem valueD_apply (P : MvPolynomial (Fin 4) ℝ) (x v : E4) :
    valueD P x v = ∑ i, value (pderiv i P) x * v i := by
  simp [valueD, ContinuousLinearMap.sum_apply]

theorem hasFDerivAt_value (P : MvPolynomial (Fin 4) ℝ) (x : E4) : HasFDerivAt (value P) (valueD P x) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : value (C c) = fun _ ↦ c := funext fun x ↦ by simp [value]
    rw [h]
    refine (hasFDerivAt_const c x).congr_fderiv ?_
    ext v; simp [valueD_apply, value]
  | add P Q hP hQ =>
    have h : value (P + Q) = fun x ↦ value P x + value Q x := funext fun x ↦ by simp [value]
    rw [h]
    refine (hP.add hQ).congr_fderiv ?_
    ext v; simp [valueD_apply, value, add_mul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have h : value (P * X j) = fun x ↦ value P x * x j := funext fun x ↦ by simp [value]
    rw [h]
    refine (hP.mul (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, valueD_apply, value, pderiv_mul, map_add, map_mul, eval_X, pderiv_X,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem hasFDerivAt_valueD (P : MvPolynomial (Fin 4) ℝ) (x : E4) : HasFDerivAt (valueD P)
    (∑ i, (valueD (pderiv i P) x).smulRight (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    (hasFDerivAt_value (pderiv i P) x).smul_const (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)
  exact h

/-- Euler's identity. -/
theorem valueD_self {P : MvPolynomial (Fin 4) ℝ} {k : ℕ} (hP : P.IsHomogeneous k) (x : E4) :
    valueD P x x = k * value P x := by
  have h := congrArg (fun Q ↦ value Q x) hP.sum_X_mul_pderiv
  simp only [value, map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  rw [valueD_apply, show value P x = eval (fun i ↦ x i) P from rfl, ← h]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The Laplacian of a polynomial on `ℝ⁴`. -/
def lap (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ := ∑ i, pderiv i (pderiv i P)

theorem lap_homogeneous {P : MvPolynomial (Fin 4) ℝ} {k : ℕ} (hP : P.IsHomogeneous k) :
    (lap P).IsHomogeneous (k - 2) :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ hP.pderiv.pderiv

theorem pderiv_eq_zero {P : MvPolynomial (Fin 4) ℝ} (hP : P.IsHomogeneous 0) (i : Fin 4) : pderiv i P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
  rw [hP, pderiv_C]

theorem lap_eq_zero {P : MvPolynomial (Fin 4) ℝ} {k : ℕ} (hk : k < 2) (hP : P.IsHomogeneous k) : lap P = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ pderiv_eq_zero ?_ i
  have h := hP.pderiv (i := i)
  rwa [show k - 1 = 0 by omega] at h

/-- On `S³` a homogeneous polynomial of degree `k` satisfies `Δ_g P = ΔP - k(k+2) P`. -/
theorem laplacian_value (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w))
    {P : MvPolynomial (Fin 4) ℝ} {k : ℕ} (hP : P.IsHomogeneous k) (p : Sphere3) :
    g.laplacian (fun q : Sphere3 ↦ value P q) p = value (lap P) p - k * (k + 2) * value P p := by
  rw [laplacian_restrict g hg p (hasFDerivAt_value P) (hasFDerivAt_valueD P p)]
  have h1 : ∑ a, (∑ i, (valueD (pderiv i P) p).smulRight (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)) (basis4 a)
      (basis4 a) = value (lap P) p := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, valueD_apply]
    simp [basis4, Pi.single_apply, lap, value]
  have h2 : (∑ i, (valueD (pderiv i P) p).smulRight (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)) (p : E4) (p : E4) =
      ((k - 1 : ℕ) : ℝ) * (k * value P p) := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      valueD_self hP.pderiv]
    rw [← valueD_self hP, valueD_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  rw [h1, h2, valueD_self hP]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

end Polynomials

/-! ### The modes `Re (x₀ + i x₁)ⁿ` -/

section Modes

/-- The linear map `x ↦ x₀ + i x₁`. -/
def complexCoord : E4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).smulRight (1 : ℂ) + (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).smulRight Complex.I

theorem complexCoord_apply (x : E4) : complexCoord x = x 0 + x 1 * Complex.I := by
  simp [complexCoord]

/-- The function `Re (x₀ + i x₁)ⁿ`. -/
def mode (n : ℕ) (x : E4) : ℝ := (complexCoord x ^ n).re

/-- The differential of `mode`. -/
def modeD (n : ℕ) (x : E4) : E4 →L[ℝ] ℝ :=
  Complex.reCLM ∘L ((n * complexCoord x ^ (n - 1)) • complexCoord)

theorem hasFDerivAt_mode (n : ℕ) (x : E4) : HasFDerivAt (mode n) (modeD n x) x := by
  have h := (Complex.reCLM.hasFDerivAt (x := complexCoord x ^ n)).comp x
    ((complexCoord.hasFDerivAt (x := x)).pow n)
  refine HasFDerivAt.congr_fderiv h ?_
  ext v; simp [modeD]

theorem hasFDerivAt_modeD (n : ℕ) (x : E4) : ∃ F'' : E4 →L[ℝ] E4 →L[ℝ] ℝ, HasFDerivAt (modeD n) F'' x ∧
    ∀ v w, F'' v w = (n * ((n - 1 : ℕ) * complexCoord x ^ (n - 1 - 1)) * complexCoord v * complexCoord w).re := by
  have h := (((complexCoord.hasFDerivAt (x := x)).pow (n - 1)).const_mul (n : ℂ)).smul_const complexCoord
  have h' := ((ContinuousLinearMap.compL ℝ E4 ℂ ℝ Complex.reCLM).hasFDerivAt
    (x := (n * complexCoord x ^ (n - 1)) • complexCoord)).comp x h
  refine ⟨_, h', fun v w ↦ ?_⟩
  simp [mul_assoc]

theorem laplacian_mode (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (n : ℕ) (p : Sphere3) :
    g.laplacian (fun q : Sphere3 ↦ mode n q) p = -(n * (n + 2) * mode n p) := by
  obtain ⟨F'', hF, hv⟩ := hasFDerivAt_modeD n p
  rw [laplacian_restrict g hg p (hasFDerivAt_mode n) hF]
  have h1 : ∑ a, F'' (basis4 a) (basis4 a) = 0 := by
    simp only [hv, Fin.sum_univ_four, complexCoord_apply, basis4]
    simp [mul_assoc]
  have h2 : F'' p p = n * (n - 1 : ℕ) * mode n p := by
    rw [hv, mode]
    rcases n with _ | _ | n
    · simp
    · simp
    · have : ((n + 1 + 1 : ℕ) : ℂ) * ((n + 1 + 1 - 1 : ℕ) * complexCoord p ^ (n + 1 + 1 - 1 - 1)) * complexCoord p *
          complexCoord p = (((n + 1 + 1 : ℕ) * (n + 1 + 1 - 1 : ℕ) : ℝ) : ℂ) * complexCoord p ^ (n + 1 + 1) := by
        simp only [Nat.add_sub_cancel]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
  have h3 : modeD n p p = n * mode n p := by
    rcases n with _ | n
    · simp [modeD]
    · have : ((n + 1 : ℕ) : ℂ) * complexCoord p ^ (n + 1 - 1) * complexCoord p =
          (((n + 1 : ℕ) : ℝ) : ℂ) * complexCoord p ^ (n + 1) := by
        simp only [Nat.add_sub_cancel]; push_cast; ring
      rw [mode, ← Complex.re_ofReal_mul, ← this]
      rfl
  rw [h1, h2, h3]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- The mode `n ≥ 1` is not constant on `S³`: it takes the values `1` and `-1`. -/
theorem mode_ne {n : ℕ} (hn : 1 ≤ n) : ∃ p q : Sphere3, mode n p ≠ mode n q := by
  have hmem (t : ℝ) : (!₂[Real.cos t, Real.sin t, 0, 0] : E4) ∈ Metric.sphere (0 : E4) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four]
  have hval (t : ℝ) : mode n (!₂[Real.cos t, Real.sin t, 0, 0] : E4) = Real.cos (n * t) := by
    have : complexCoord (!₂[Real.cos t, Real.sin t, 0, 0] : E4) = Complex.exp (t * Complex.I) := by
      rw [complexCoord_apply, Complex.exp_mul_I]; simp
    rw [mode, this, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  refine ⟨⟨_, hmem 0⟩, ⟨_, hmem (Real.pi / n)⟩, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change mode n _ ≠ mode n _
  rw [hval, hval, mul_div_cancel₀ _ hn', mul_zero, Real.cos_zero, Real.cos_pi]
  norm_num

end Modes

/-! ### Smoothness and approximation -/

section Smoothness

theorem contMDiff_restrict {F : E4 → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q : Sphere3 ↦ F q := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (fun q : Sphere3 ↦ (q : E4)) := contMDiff_coe_sphere
  exact hF.contMDiff.comp h1

theorem contDiff_value (P : MvPolynomial (Fin 4) ℝ) : ContDiff ℝ ∞ (value P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show value (MvPolynomial.C c) = fun _ ↦ c from funext fun x ↦ by simp [value]]
    exact contDiff_const
  | add P Q hP hQ =>
    rw [show value (P + Q) = fun x ↦ value P x + value Q x from funext fun x ↦ by simp [value]]
    exact hP.add hQ
  | mul_X P j hP =>
    rw [show value (P * MvPolynomial.X j) = fun x ↦ value P x * x j from funext fun x ↦ by simp [value]]
    exact hP.mul (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).contDiff

theorem contDiff_mode (n : ℕ) : ContDiff ℝ ∞ (mode n) :=
  Complex.reCLM.contDiff.comp (complexCoord.contDiff.pow n)

/-- Polynomials are dense in the continuous functions on `S³`. -/
theorem exists_value_near {f : Sphere3 → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ x : Sphere3, |value P x - f x| < ε := by
  let coordinate (i : Fin 4) : C(Sphere3, ℝ) := ⟨fun x ↦ (x : E4) i, by fun_prop⟩
  let Φ : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] C(Sphere3, ℝ) := MvPolynomial.aeval coordinate
  have hΦ (P : MvPolynomial (Fin 4) ℝ) (x : Sphere3) : Φ P x = value P x := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [Φ, value]
    | add P Q hP hQ => rw [map_add, ContinuousMap.add_apply, hP, hQ]; simp [value]
    | mul_X P j hP => rw [map_mul, ContinuousMap.mul_apply, hP]; simp [value, Φ, coordinate]
  have hsep : Φ.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, (x : E4) i ≠ (y : E4) i := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (by ext i; exact h i))
    refine ⟨_, ⟨Φ (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    change Φ (MvPolynomial.X i) x ≠ Φ (MvPolynomial.X i) y
    rw [hΦ, hΦ]
    simpa [value] using hi
  obtain ⟨⟨_, P, rfl⟩, hP⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints Φ.range hsep f hf ε hε
  refine ⟨P, fun x ↦ ?_⟩
  rw [← hΦ]
  exact hP x

end Smoothness

/-! ### Averages -/

section Averages

open OAI OAI.Yamabe OAI.Yamabe.Manifolds
open scoped OAI.Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

section General

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [CompatibleCharts (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] [ConnectedSpace X] {g : Metric3 X} {G : Riemannian X}

/-- The Laplacian is symmetric: `⟨f Δh⟩ = ⟨h Δf⟩`. -/
theorem mean_mul_laplacian (hg : Agreement3 g G) {f h : X → ℝ} (hf : Smooth ⊤ f) (hh : Smooth ⊤ h) :
    g.mean (fun x ↦ f x * laplacian G h x) = g.mean fun x ↦ h x * laplacian G f x := by
  have h1 := mean_diff_gradient hg hf hh
  have h2 := mean_diff_gradient hg hh hf
  have h3 : (fun x ↦ diff f x (gradient G h x)) = fun x ↦ diff h x (gradient G f x) := by
    funext x
    have hG := hg.smooth.isGram x
    have e1 : diff f x = G x (gradient G f x) := (hG.apply_inverse (diff f x)).symm
    have e2 : diff h x = G x (gradient G h x) := (hG.apply_inverse (diff h x)).symm
    rw [e1, e2, hG.symm]
  rw [h3] at h1
  linarith

/-- A continuous function that is orthogonal to a dense set of continuous functions is zero. -/
theorem eq_zero_of_orthogonal (hg : Agreement3 g G) {v : X → ℝ} (hv : Continuous v)
    (h : ∀ ε > 0, ∃ f : X → ℝ, Continuous f ∧ (∀ x, |f x - v x| < ε) ∧ g.mean (fun x ↦ v x * f x) = 0) :
    ∀ x, v x = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_range hv.abs).bddAbove
  have hM' (x : X) : |v x| ≤ M := hM ⟨x, rfl⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact (abs_nonneg _).trans (hM' x)
  have hsq : g.mean (fun x ↦ v x ^ 2) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (mean_nonneg hg fun x ↦ sq_nonneg _)
    obtain ⟨f, hf, hfv, h0⟩ := h (ε / (M + 1)) (by positivity)
    have h1 : g.mean (fun x ↦ v x ^ 2) ≤ g.mean fun x ↦ v x * f x + ε := by
      refine mean_mono hg (hv.pow 2) ((hv.mul hf).add continuous_const) fun x ↦ ?_
      have h2 : |v x * (f x - v x)| ≤ M * (ε / (M + 1)) := by
        rw [abs_mul]
        exact mul_le_mul (hM' x) (hfv x).le (abs_nonneg _) hM0
      have h3 : M * (ε / (M + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have h4 := (abs_le.mp h2).1
      nlinarith
    rw [mean_add hg (f := fun x ↦ v x * f x) (hv.mul hf) continuous_const, h0, mean_const hg] at h1
    exact h1
  intro x
  exact pow_eq_zero_iff two_ne_zero |>.mp
    (eq_zero_of_mean_eq_zero hg (hv.pow 2) (fun x ↦ sq_nonneg _) hsq x)

end General

variable [Space Sphere3] [Model Sphere3 Coord3] [Unparameterized Sphere3] [RegularModel Sphere3 ⊤]
  [CompatibleCharts (𝓡 3) Sphere3] [SecondCountableTopology Sphere3]
  [Boundaryless Sphere3] [ConnectedSpace Sphere3] {g : Metric3 Sphere3} {G : Riemannian Sphere3}

theorem smooth_value (P : MvPolynomial (Fin 4) ℝ) : Smooth ⊤ fun q : Sphere3 ↦ value P q :=
  Smooth.of_contMDiff (contMDiff_restrict (contDiff_value P))

/-- An eigenfunction whose eigenvalue is none of the numbers `k(k+2)` is orthogonal to the homogeneous polynomials. -/
theorem mean_mul_homogeneous (hg : Agreement3 g G)
    (hr : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w))
    {v : Sphere3 → ℝ} (hv : Smooth ⊤ v) {l : ℝ} (hl : ∀ k : ℕ, l ≠ k * (k + 2))
    (heig : ∀ x, laplacian G v x = -(l * v x)) (k : ℕ) :
    ∀ P : MvPolynomial (Fin 4) ℝ, P.IsHomogeneous k → g.mean (fun x ↦ v x * value P x) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP
    have hlow : g.mean (fun x ↦ v x * value (lap P) x) = 0 := by
      by_cases hk : k < 2
      · rw [lap_eq_zero hk hP]
        simp only [value, map_zero, mul_zero, mean_const hg]
      · exact ih (k - 2) (by omega) (lap P) (lap_homogeneous hP)
    have hΔ (x : Sphere3) : laplacian G (fun q : Sphere3 ↦ value P q) x =
        value (lap P) x - k * (k + 2) * value P x := by
      rw [← laplacian_eq hg (smooth_value P)]
      exact laplacian_value g hr hP x
    have hs := mean_mul_laplacian hg hv (smooth_value P)
    have cv := hv.continuous
    have cP (Q : MvPolynomial (Fin 4) ℝ) : Continuous fun q : Sphere3 ↦ value Q q := (smooth_value Q).continuous
    have e1 : (fun x : Sphere3 ↦ v x * laplacian G (fun q : Sphere3 ↦ value P q) x) =
        fun x : Sphere3 ↦ v x * value (lap P) x - k * (k + 2) * (v x * value P x) :=
      funext fun x ↦ by rw [hΔ]; ring
    have e2 : (fun x : Sphere3 ↦ value P x * laplacian G v x) = fun x : Sphere3 ↦ -l * (v x * value P x) :=
      funext fun x ↦ by rw [heig]; ring
    rw [e1, e2, mean_sub hg (f := fun x : Sphere3 ↦ v x * value (lap P) x)
      (f' := fun x : Sphere3 ↦ k * (k + 2) * (v x * value P x)) (cv.mul (cP _))
      (continuous_const.mul (cv.mul (cP _))), mean_const_mul hg, mean_const_mul hg, hlow] at hs
    have h0 : (l - k * (k + 2)) * g.mean (fun x : Sphere3 ↦ v x * value P x) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hl k))

/-- An eigenfunction whose eigenvalue is none of the numbers `k(k+2)` is orthogonal to all polynomials. -/
theorem mean_mul_value (hg : Agreement3 g G)
    (hr : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w))
    {v : Sphere3 → ℝ} (hv : Smooth ⊤ v) {l : ℝ} (hl : ∀ k : ℕ, l ≠ k * (k + 2))
    (heig : ∀ x, laplacian G v x = -(l * v x)) (P : MvPolynomial (Fin 4) ℝ) :
    g.mean (fun x ↦ v x * value P x) = 0 := by
  have hsum (s : Finset ℕ) :
      g.mean (fun x ↦ v x * value (∑ k ∈ s, MvPolynomial.homogeneousComponent k P) x) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, value, map_zero, mul_zero, mean_const hg]
    | insert k s hk ih =>
      have e1 : (fun x : Sphere3 ↦ v x * value (∑ j ∈ insert k s, MvPolynomial.homogeneousComponent j P) x) =
          fun x : Sphere3 ↦ v x * value (MvPolynomial.homogeneousComponent k P) x +
            v x * value (∑ j ∈ s, MvPolynomial.homogeneousComponent j P) x := funext fun x ↦ by
        rw [Finset.sum_insert hk]
        simp only [value, map_add]
        ring
      rw [e1, mean_add hg (f := fun x : Sphere3 ↦ v x * value (MvPolynomial.homogeneousComponent k P) x)
        (f' := fun x : Sphere3 ↦ v x * value (∑ j ∈ s, MvPolynomial.homogeneousComponent j P) x)
        (hv.continuous.mul (smooth_value _).continuous) (hv.continuous.mul (smooth_value _).continuous), ih,
        mean_mul_homogeneous hg hr hv hl heig k _ (MvPolynomial.homogeneousComponent_isHomogeneous k P), add_zero]
  have h := hsum (Finset.range (P.totalDegree + 1))
  rwa [MvPolynomial.sum_homogeneousComponent] at h

/-- Every eigenvalue is one of the numbers `n(n+2)`. -/
theorem eigenvalue_of_mode (hg : Agreement3 g G)
    (hr : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w))
    {l : ℝ} (hl : 0 < l) {θ : Sphere3 → ℝ} (hθ : g.IsEigenmode θ l) : ∃ n : ℕ, 1 ≤ n ∧ l = n * (n + 2) := by
  by_contra hne
  push Not at hne
  have hl' (k : ℕ) : l ≠ k * (k + 2) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hl.ne'
    · exact hne k hk
  have hv : Smooth ⊤ fun x ↦ θ x - g.mean θ := (Smooth.of_contMDiff hθ.1).sub smooth_const
  have heig (x : Sphere3) : laplacian G (fun x ↦ θ x - g.mean θ) x = -(l * (θ x - g.mean θ)) := by
    have h := hθ.2.2 x
    rw [laplacian_eq hg hv] at h
    linarith
  have hz := eq_zero_of_orthogonal hg hv.continuous fun ε hε ↦ by
    obtain ⟨P, hP⟩ := exists_value_near hv.continuous hε
    exact ⟨fun x ↦ value P x, (smooth_value P).continuous, hP, mean_mul_value hg hr hv hl' heig P⟩
  have h0 := hθ.2.1
  simp only [Metric3.variance, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mean_const hg,
    lt_self_iff_false] at h0

/-- For `n ≥ 1` the function `Re (x₀ + i x₁)ⁿ` is an eigenmode with the eigenvalue `n(n+2)`. -/
theorem isEigenmode_mode (hg : Agreement3 g G)
    (hr : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w)) {n : ℕ} (hn : 1 ≤ n) :
    g.IsEigenmode (fun q : Sphere3 ↦ mode n q) (n * (n + 2)) := by
  have hm := contMDiff_restrict (contDiff_mode n)
  have hs : Smooth ⊤ fun q : Sphere3 ↦ mode n q := Smooth.of_contMDiff hm
  have hn' : (0 : ℝ) < n * (n + 2) := by positivity
  have hmean : g.mean (fun q : Sphere3 ↦ mode n q) = 0 := by
    have h := mean_laplacian hg hs
    rw [← laplacian_eq hg hs, show g.laplacian (fun q : Sphere3 ↦ mode n q) =
      fun p : Sphere3 ↦ -(n * (n + 2)) * mode n p from funext fun p ↦ by rw [laplacian_mode g hr]; ring,
      mean_const_mul hg] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hn'.ne')
  refine ⟨hm, (variance_pos_iff_aux hg hs).mpr (mode_ne hn), fun x ↦ ?_⟩
  simp only [hmean, sub_zero]
  rw [laplacian_mode g hr]
  ring

end Averages

end Spectrum

/-- The positive eigenvalues of `-Δ` on the unit sphere `S³` are the numbers `n(n+2)`, `n ≥ 1`. -/
theorem sphere_spectrum : SphereSpectrum := by
  intro g hr l hl
  have := secondCountable_of_compact Sphere3
  have : ConnectedSpace Sphere3 := by
    refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  apply transfer g
  intro _ _ _ _ _ _ G hG
  constructor
  · rintro ⟨θ, hθ⟩
    exact Spectrum.eigenvalue_of_mode hG hr hl hθ
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, Spectrum.isEigenmode_mode hG hr hn⟩

end CosmicBackreaction

end
