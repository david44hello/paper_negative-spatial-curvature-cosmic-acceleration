-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CosmicBackreaction.Defs

@[expose] public section

/-!
# Theorem 5 (2): explicit accelerating dust data on a Sol-type 3-torus

All fields depend on `z` only. The first part computes the Christoffel symbols, the Ricci tensor and the covariant
derivatives of the metric `diag(e^{4 sin z}, e^{-4 sin z}, 1)`. The second part computes averages over the torus from
periodic primitives and the divergence theorem. The third part shows that the gradient of an expansion potential is
unique. The last part contains the polynomial identities and inequalities in `x = cos z`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Torus5

/-! ### Functions of `z` only -/

/-- The chain rule for a function of the third coordinate. -/
theorem partialCoord_z {f : ℝ → ℝ} {f' : ℝ} {y : Coord3} (hf : HasDerivAt f f' (y 2)) (i : Fin 3) :
    partialCoord i (fun y ↦ f (y 2)) y = if i = 2 then f' else 0 := by
  have hp : HasFDerivAt (fun y : Coord3 ↦ y 2) (EuclideanSpace.proj 2 : Coord3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h : HasFDerivAt (fun y : Coord3 ↦ f (y 2)) (f' • (EuclideanSpace.proj 2 : Coord3 →L[ℝ] ℝ)) y :=
    hf.comp_hasFDerivAt y hp
  unfold partialCoord
  rw [h.fderiv]
  fin_cases i <;> simp [e]

theorem contDiff_z {n : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun y : Coord3 ↦ f (y 2) :=
  hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

theorem cube_apply (i j : Fin 3) : cube i j = if j = i then 2 * Real.pi else 0 := by
  simp [cube, e]

/-- A `2π`-periodic function of `z` is periodic with respect to the lattice `cube`. -/
theorem periodic_z {α : Type} {f : ℝ → α} (hf : ∀ z, f (z + 2 * Real.pi) = f z) :
    Periodic3 cube fun y ↦ f (y 2) := by
  intro y i
  simp only [PiLp.add_apply, cube_apply]
  split_ifs
  · exact hf _
  · rw [add_zero]

/-- The metric as a function of `z`. -/
def hz (z : ℝ) : Mat3 := Matrix.diagonal ![Real.exp (4 * Real.sin z), Real.exp (-4 * Real.sin z), 1]

/-- The `z`-derivative of the metric. -/
def dhz (z : ℝ) : Mat3 := Matrix.diagonal ![4 * Real.cos z * Real.exp (4 * Real.sin z),
  -4 * Real.cos z * Real.exp (-4 * Real.sin z), 0]

/-- The inverse metric. -/
def hzInv (z : ℝ) : Mat3 := Matrix.diagonal ![Real.exp (-4 * Real.sin z), Real.exp (4 * Real.sin z), 1]

/-- The metric `diag(e^{4 sin z}, e^{-4 sin z}, 1)`. -/
def metric (y : Coord3) : Mat3 := hz (y 2)

theorem exp_mul_exp (z : ℝ) : Real.exp (4 * Real.sin z) * Real.exp (-4 * Real.sin z) = 1 := by
  rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring

theorem metric_inv (y : Coord3) : (metric y)⁻¹ = hzInv (y 2) := by
  refine Matrix.inv_eq_right_inv ?_
  have h := exp_mul_exp (y 2)
  have h' := h
  rw [mul_comm] at h'
  rw [metric, hz, hzInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · exact h
  · exact h'
  · exact one_mul 1

theorem hasDerivAt_exp_pos (z : ℝ) : HasDerivAt (fun z ↦ Real.exp (4 * Real.sin z))
    (4 * Real.cos z * Real.exp (4 * Real.sin z)) z := by
  have h := ((Real.hasDerivAt_sin z).const_mul 4).exp
  convert h using 1; ring

theorem hasDerivAt_exp_neg (z : ℝ) : HasDerivAt (fun z ↦ Real.exp (-4 * Real.sin z))
    (-4 * Real.cos z * Real.exp (-4 * Real.sin z)) z := by
  have h := ((Real.hasDerivAt_sin z).const_mul (-4)).exp
  convert h using 1; ring

/-- A diagonal matrix of functions is differentiated entry by entry. -/
theorem hasDerivAt_diagonal {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ z : ℝ} (h₀ : HasDerivAt f₀ d₀ z)
    (h₁ : HasDerivAt f₁ d₁ z) (h₂ : HasDerivAt f₂ d₂ z) (i j : Fin 3) :
    HasDerivAt (fun z ↦ (Matrix.diagonal ![f₀ z, f₁ z, f₂ z] : Mat3) i j)
      ((Matrix.diagonal ![d₀, d₁, d₂] : Mat3) i j) z := by
  have h := hasDerivAt_const z (0 : ℝ)
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h

/-- A diagonal matrix of smooth functions of `z` has smooth entries. -/
theorem contDiff_diagonal {n : ℕ∞ω} {f₀ f₁ f₂ : ℝ → ℝ} (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁)
    (h₂ : ContDiff ℝ n f₂) (i j : Fin 3) :
    ContDiff ℝ n fun y : Coord3 ↦ (Matrix.diagonal ![f₀ (y 2), f₁ (y 2), f₂ (y 2)] : Mat3) i j := by
  have h : ContDiff ℝ n fun _ : Coord3 ↦ (0 : ℝ) := contDiff_const
  have h₀' := contDiff_z h₀
  have h₁' := contDiff_z h₁
  have h₂' := contDiff_z h₂
  fin_cases i <;> fin_cases j <;> first | exact h₀' | exact h₁' | exact h₂' | exact h

theorem hasDerivAt_hz (z : ℝ) (i j : Fin 3) : HasDerivAt (fun z ↦ hz z i j) (dhz z i j) z :=
  hasDerivAt_diagonal (hasDerivAt_exp_pos z) (hasDerivAt_exp_neg z) (hasDerivAt_const z 1) i j

/-! ### Christoffel symbols and curvature -/

/-- The Christoffel symbols `Γᵏᵢⱼ` as functions of `z`. -/
def Γz (z : ℝ) (k : Fin 3) : Mat3 :=
  ![!![0, 0, 2 * Real.cos z; 0, 0, 0; 2 * Real.cos z, 0, 0],
    !![0, 0, 0; 0, 0, -2 * Real.cos z; 0, -2 * Real.cos z, 0],
    !![-2 * Real.cos z * Real.exp (4 * Real.sin z), 0, 0; 0, 2 * Real.cos z * Real.exp (-4 * Real.sin z), 0;
      0, 0, 0]] k

/-- The `z`-derivatives of the Christoffel symbols. -/
def dΓz (z : ℝ) (k : Fin 3) : Mat3 :=
  ![!![0, 0, -2 * Real.sin z; 0, 0, 0; -2 * Real.sin z, 0, 0],
    !![0, 0, 0; 0, 0, 2 * Real.sin z; 0, 2 * Real.sin z, 0],
    !![(2 * Real.sin z - 8 * Real.cos z ^ 2) * Real.exp (4 * Real.sin z), 0, 0;
      0, (-2 * Real.sin z - 8 * Real.cos z ^ 2) * Real.exp (-4 * Real.sin z), 0; 0, 0, 0]] k

theorem hasDerivAt_Γz (z : ℝ) (k i j : Fin 3) : HasDerivAt (fun z ↦ Γz z k i j) (dΓz z k i j) z := by
  have h := hasDerivAt_const z (0 : ℝ)
  have h₁ : HasDerivAt (fun z ↦ 2 * Real.cos z) (-2 * Real.sin z) z := by
    convert (Real.hasDerivAt_cos z).const_mul 2 using 1; ring
  have h₂ : HasDerivAt (fun z ↦ -2 * Real.cos z) (2 * Real.sin z) z := by
    convert (Real.hasDerivAt_cos z).const_mul (-2) using 1; ring
  have h₃ : HasDerivAt (fun z ↦ -2 * Real.cos z * Real.exp (4 * Real.sin z))
      ((2 * Real.sin z - 8 * Real.cos z ^ 2) * Real.exp (4 * Real.sin z)) z := by
    convert h₂.mul (hasDerivAt_exp_pos z) using 1; ring
  have h₄ : HasDerivAt (fun z ↦ 2 * Real.cos z * Real.exp (-4 * Real.sin z))
      ((-2 * Real.sin z - 8 * Real.cos z ^ 2) * Real.exp (-4 * Real.sin z)) z := by
    convert h₁.mul (hasDerivAt_exp_neg z) using 1; ring
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first | exact h | exact h₁ | exact h₂ | exact h₃ | exact h₄

theorem christoffel_metric (k i j : Fin 3) : christoffel metric k i j = fun y ↦ Γz (y 2) k i j := by
  funext y
  have hd (i l j : Fin 3) : partialCoord i (fun z ↦ metric z l j) y = if i = 2 then dhz (y 2) l j else 0 :=
    partialCoord_z (hasDerivAt_hz (y 2) l j) i
  have h := exp_mul_exp (y 2)
  simp only [christoffel, hd, metric_inv, hzInv, dhz, Γz, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  generalize Real.cos (y 2) = x at *
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;>
    first | ring1 | linear_combination (2 * x) * h | linear_combination (-2 * x) * h

/-- The Ricci tensor as a function of `z`. -/
def ricz (z : ℝ) : Mat3 := Matrix.diagonal ![2 * Real.sin z * Real.exp (4 * Real.sin z),
  -2 * Real.sin z * Real.exp (-4 * Real.sin z), -8 * Real.cos z ^ 2]

theorem ricci_metric (i j : Fin 3) (y : Coord3) : ricci metric i j y = ricz (y 2) i j := by
  have hd (l k i j : Fin 3) : partialCoord l (fun y ↦ Γz (y 2) k i j) y = if l = 2 then dΓz (y 2) k i j else 0 :=
    partialCoord_z (hasDerivAt_Γz (y 2) k i j) l
  simp only [ricci, christoffel_metric, hd]
  simp only [dΓz, Γz, ricz, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  generalize Real.cos (y 2) = x at *
  generalize Real.sin (y 2) = s at *
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring1

theorem scalar_metric (y : Coord3) : scalarCoord metric y = -8 * Real.cos (y 2) ^ 2 := by
  have h := exp_mul_exp (y 2)
  simp only [scalarCoord, ricci_metric, metric_inv, ricz, hzInv, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  simp [Matrix.diagonal]
  ring1

theorem det_metric (y : Coord3) : (metric y).det = 1 := by
  rw [metric, hz, Matrix.det_diagonal, Fin.prod_univ_three]
  simpa using exp_mul_exp (y 2)

theorem posDef_metric (y : Coord3) : (metric y).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exact one_pos

/-! ### The expansion and the shear -/

/-- The expansion as a function of `z`. -/
def thz (z : ℝ) : ℝ :=
  20 + 10 * Real.cos z + 16 * Real.cos z ^ 2 + 40 * Real.cos z ^ 3 + 24 * Real.cos z ^ 4

/-- The mixed component `s₃` of the shear. -/
def s3z (z : ℝ) : ℝ := (20 * Real.cos z + 16 * (2 * Real.cos z ^ 2 - 1)) / 3

/-- The difference `u = (s₁ - s₂)/2` of the mixed components of the shear. -/
def uz (z : ℝ) : ℝ := Real.sin z * Real.cos z * (20 + 16 * Real.cos z)

/-- The shear with lower indices as a function of `z`. -/
def shz (z : ℝ) : Mat3 := Matrix.diagonal ![Real.exp (4 * Real.sin z) * (-s3z z / 2 + uz z),
  Real.exp (-4 * Real.sin z) * (-s3z z / 2 - uz z), s3z z]

/-- The derivative of `s₃`. -/
def ds3z (z : ℝ) : ℝ := (-20 * Real.sin z - 64 * Real.cos z * Real.sin z) / 3

/-- The derivative of `u`. -/
def duz (z : ℝ) : ℝ := Real.cos z ^ 2 * (20 + 16 * Real.cos z) - Real.sin z ^ 2 * (20 + 32 * Real.cos z)

/-- The `z`-derivative of the shear. -/
def dshz (z : ℝ) : Mat3 := Matrix.diagonal
  ![Real.exp (4 * Real.sin z) * (4 * Real.cos z * (-s3z z / 2 + uz z) + (-ds3z z / 2 + duz z)),
    Real.exp (-4 * Real.sin z) * (-4 * Real.cos z * (-s3z z / 2 - uz z) + (-ds3z z / 2 - duz z)), ds3z z]

theorem hasDerivAt_thz (z : ℝ) : HasDerivAt thz
    (-Real.sin z * (10 + 32 * Real.cos z + 120 * Real.cos z ^ 2 + 96 * Real.cos z ^ 3)) z := by
  have h := Real.hasDerivAt_cos z
  have h' := ((((hasDerivAt_const z (20 : ℝ)).add (h.const_mul 10)).add ((h.pow 2).const_mul 16)).add
    ((h.pow 3).const_mul 40)).add ((h.pow 4).const_mul 24)
  refine h'.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_s3z (z : ℝ) : HasDerivAt s3z (ds3z z) z := by
  have h := Real.hasDerivAt_cos z
  have h' := ((h.const_mul 20).add ((((h.pow 2).const_mul 2).sub_const 1).const_mul 16)).div_const 3
  refine h'.congr_deriv ?_
  unfold ds3z
  norm_num
  ring

theorem hasDerivAt_uz (z : ℝ) : HasDerivAt uz (duz z) z := by
  have h := Real.hasDerivAt_cos z
  have h' := ((Real.hasDerivAt_sin z).mul h).mul ((h.const_mul 16).const_add 20)
  refine h'.congr_deriv ?_
  unfold duz
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_shz (z : ℝ) (i j : Fin 3) : HasDerivAt (fun z ↦ shz z i j) (dshz z i j) z := by
  have h₁ := (hasDerivAt_exp_pos z).mul (((hasDerivAt_s3z z).neg.div_const 2).add (hasDerivAt_uz z))
  have h₂ := (hasDerivAt_exp_neg z).mul (((hasDerivAt_s3z z).neg.div_const 2).sub (hasDerivAt_uz z))
  refine hasDerivAt_diagonal (h₁.congr_deriv ?_) (h₂.congr_deriv ?_) (hasDerivAt_s3z z) i j
  · simp only [Pi.add_apply, Pi.neg_apply]; ring
  · simp only [Pi.sub_apply, Pi.neg_apply]; ring

/-- The expansion. -/
def expansion (y : Coord3) : ℝ := thz (y 2)

/-- The shear with lower indices. -/
def shear (y : Coord3) : Mat3 := shz (y 2)

theorem contDiff_thz : ContDiff ℝ ∞ thz := by
  unfold thz; fun_prop

theorem contDiff_s3z : ContDiff ℝ ∞ s3z := by
  unfold s3z; fun_prop

theorem contDiff_uz : ContDiff ℝ ∞ uz := by
  unfold uz; fun_prop

theorem contDiff_exp_pos : ContDiff ℝ ∞ fun z ↦ Real.exp (4 * Real.sin z) := by fun_prop

theorem contDiff_exp_neg : ContDiff ℝ ∞ fun z ↦ Real.exp (-4 * Real.sin z) := by fun_prop

theorem contDiff_metric (i j : Fin 3) : ContDiff ℝ ∞ fun y ↦ metric y i j :=
  contDiff_diagonal contDiff_exp_pos contDiff_exp_neg contDiff_const i j

theorem contDiff_shear (i j : Fin 3) : ContDiff ℝ ∞ fun y ↦ shear y i j :=
  contDiff_diagonal (contDiff_exp_pos.mul ((contDiff_s3z.neg.div_const 2).add contDiff_uz))
    (contDiff_exp_neg.mul ((contDiff_s3z.neg.div_const 2).sub contDiff_uz)) contDiff_s3z i j

theorem shear_traceFree (y : Coord3) : traceCoord metric shear y = 0 := by
  have h := exp_mul_exp (y 2)
  simp only [traceCoord, metric_inv, shear, shz, hzInv, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  simp [Matrix.diagonal]
  linear_combination (-s3z (y 2)) * h

/-- The momentum constraint: `s₃' - 4 x u = ⅔ θ'` for the component `z`, and `0 = 0` for the other components. -/
theorem shear_momentum (y : Coord3) (i : Fin 3) :
    ∑ j, ∑ k, (metric y)⁻¹ j k * covTensor metric shear k i j y = 2 / 3 * partialCoord i expansion y := by
  have hd (k i j : Fin 3) : partialCoord k (fun y ↦ shear y i j) y = if k = 2 then dshz (y 2) i j else 0 :=
    partialCoord_z (hasDerivAt_shz (y 2) i j) k
  have hθ : partialCoord i expansion y = _ := partialCoord_z (hasDerivAt_thz (y 2)) i
  have h := exp_mul_exp (y 2)
  rw [hθ]
  simp only [covTensor, metric_inv, christoffel_metric, hd]
  simp only [shear, shz, dshz, Γz, hzInv, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  fin_cases i <;> simp [Matrix.diagonal]
  simp only [s3z, uz, ds3z]
  generalize Real.cos (y 2) = x at *
  generalize Real.sin (y 2) = s at *
  linear_combination (-4 * x * (s * x * (20 + 16 * x))) * h

/-- The data of the theorem. -/
def data : TorusData cube where
  h := metric
  θ := expansion
  s := shear
  independent := by
    have h : LinearIndependent ℝ (e : Fin 3 → Coord3) := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
      convert h using 1
      funext i
      simp [e]
    exact h.units_smul fun _ ↦ Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne'
  periodic := by
    have hs := Real.sin_add_two_pi
    have hc := Real.cos_add_two_pi
    exact ⟨periodic_z fun z ↦ by simp only [hz, hs], periodic_z fun z ↦ by simp only [thz, hc],
      periodic_z fun z ↦ by simp only [shz, s3z, uz, hs, hc]⟩
  smooth_metric := contDiff_metric
  smooth_expansion := contDiff_z contDiff_thz
  smooth_shear := contDiff_shear
  posDef := posDef_metric
  symm _ := Matrix.isSymm_diagonal _
  traceFree := shear_traceFree
  momentum := shear_momentum

/-- The square of the shear is `s₁² + s₂² + s₃²`, a polynomial in `x = cos z`. -/
theorem normSq_shear (y : Coord3) : normSqCoord metric shear y =
    128 / 3 - 320 / 3 * Real.cos (y 2) + 696 * Real.cos (y 2) ^ 2 + 4480 / 3 * Real.cos (y 2) ^ 3 -
      352 / 3 * Real.cos (y 2) ^ 4 - 1280 * Real.cos (y 2) ^ 5 - 512 * Real.cos (y 2) ^ 6 := by
  have h := exp_mul_exp (y 2)
  have hs := Real.sin_sq_add_cos_sq (y 2)
  have h1 : normSqCoord metric shear y = (Real.exp (4 * Real.sin (y 2)) * Real.exp (-4 * Real.sin (y 2))) ^ 2 *
      ((-s3z (y 2) / 2 + uz (y 2)) ^ 2 + (-s3z (y 2) / 2 - uz (y 2)) ^ 2) + s3z (y 2) ^ 2 := by
    simp only [normSqCoord, metric_inv, shear, shz, hzInv, Fin.sum_univ_three]
    generalize Real.exp (4 * Real.sin (y 2)) = a at *
    generalize Real.exp (-4 * Real.sin (y 2)) = b at *
    simp [Matrix.diagonal]
    ring1
  rw [h1, h]
  simp only [s3z, uz]
  generalize Real.cos (y 2) = x at *
  generalize Real.sin (y 2) = s at *
  linear_combination (2 * x ^ 2 * (20 + 16 * x) ^ 2) * hs

/-- The shear is `LW` for the vector field `W = -(μ/4) ∂_z`. -/
theorem shear_eq_conformalKilling (y : Coord3) (i j : Fin 3) :
    let w : Fin 3 → Coord3 → ℝ := fun k z ↦
      if k = 2 then (20 * Real.sin (z 2) + 8 * Real.sin (2 * z 2)) / 4 else 0
    shear y i j = (∑ k, (metric y j k * covVector metric w i k y + metric y i k * covVector metric w j k y)) -
      2 / 3 * metric y i j * (∑ k, covVector metric w k k y) := by
  intro w
  have hw (k : Fin 3) : HasDerivAt
      (fun z ↦ if k = 2 then (20 * Real.sin z + 8 * Real.sin (2 * z)) / 4 else 0)
      (if k = 2 then 5 * Real.cos (y 2) + 4 * (2 * Real.cos (y 2) ^ 2 - 1) else 0) (y 2) := by
    split_ifs
    · have h2 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 (y 2) := by
        simpa using (hasDerivAt_id (y 2)).const_mul 2
      have h := (((Real.hasDerivAt_sin (y 2)).const_mul 20).add (h2.sin.const_mul 8)).div_const 4
      refine h.congr_deriv ?_
      rw [Real.cos_two_mul]
      ring
    · exact hasDerivAt_const _ _
  have hd (i k : Fin 3) : partialCoord i (w k) y =
      if i = 2 then (if k = 2 then 5 * Real.cos (y 2) + 4 * (2 * Real.cos (y 2) ^ 2 - 1) else 0) else 0 :=
    partialCoord_z (hw k) i
  have h := exp_mul_exp (y 2)
  simp only [covVector, christoffel_metric, hd]
  simp only [w, shear, shz, metric, hz, Γz, s3z, uz, Real.sin_two_mul, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  generalize Real.cos (y 2) = x at *
  generalize Real.sin (y 2) = s at *
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring1

/-! ### Integrals over the cell -/

theorem mem_cell_cube (y : Coord3) : y ∈ cell cube ↔ ∀ i, y i ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have hpi := Real.two_pi_pos
  have hsum (t : Fin 3 → ℝ) (j : Fin 3) : (∑ i, t i • cube i) j = t j * (2 * Real.pi) := by
    simp [cube_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    rw [hsum]
    exact ⟨mul_nonneg (ht i).1 hpi.le, by nlinarith [(ht i).2]⟩
  · intro h
    refine ⟨fun i ↦ y i / (2 * Real.pi), fun i ↦ ⟨div_nonneg (h i).1 hpi.le, (div_lt_one hpi).2 (h i).2⟩, ?_⟩
    ext j
    rw [hsum, div_mul_cancel₀ _ hpi.ne']

/-- An integral over the cell is an integral over a box in `Fin 3 → ℝ`. -/
theorem integral_cell (f : Coord3 → ℝ) :
    ∫ y in cell cube, f y =
      ∫ x in Icc (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 0 + 2 * Real.pi), f (WithLp.toLp 2 x) := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding f (cell cube)
  rw [← h]
  refine setIntegral_congr_set ?_
  have hset : (WithLp.toLp 2 : (Fin 3 → ℝ) → Coord3) ⁻¹' cell cube =
      Set.pi univ fun _ ↦ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    ext x
    simp [mem_cell_cube]
  rw [hset]
  exact Measure.univ_pi_Ico_ae_eq_Icc

/-- The integral of the divergence of a periodic field over a period box is zero. -/
theorem integral_div (a : Fin 3 → ℝ) (G : Fin 3 → Coord3 → ℝ) (hG : ∀ i, ContDiff ℝ 1 (G i))
    (hper : ∀ i, Periodic3 cube (G i)) :
    ∫ x in Icc a (fun i ↦ a i + 2 * Real.pi), ∑ i, partialCoord i (G i) (WithLp.toLp 2 x) = 0 := by
  have hpi := Real.two_pi_pos
  let L : (Fin 3 → ℝ) →L[ℝ] Coord3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hL (x : Fin 3 → ℝ) : L x = WithLp.toLp 2 x := rfl
  have hcont (i : Fin 3) : Continuous fun x : Fin 3 → ℝ ↦ fderiv ℝ (G i) (L x) (L (Pi.single i 1)) :=
    (((hG i).continuous_fderiv one_ne_zero).comp L.continuous).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable' a (fun i ↦ a i + 2 * Real.pi)
    (fun i ↦ by simp only [le_add_iff_nonneg_right]; exact hpi.le) (fun i x ↦ G i (L x))
    (fun i x ↦ (fderiv ℝ (G i) (L x)).comp L) ∅ countable_empty
    (fun i ↦ ((hG i).continuous.comp L.continuous).continuousOn)
    (fun x _ i ↦ (((hG i).differentiable one_ne_zero) (L x)).hasFDerivAt.comp x L.hasFDerivAt)
    ((continuous_finsetSum _ fun i _ ↦ hcont i).continuousOn.integrableOn_compact isCompact_Icc)
  refine h.trans (Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.2 ?_)
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hx : L (i.insertNth (a i + 2 * Real.pi) x) = L (i.insertNth (a i) x) + cube i := by
    ext j
    simp only [hL, PiLp.add_apply, cube_apply]
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j <;> simp
  change G i (L (i.insertNth (a i + 2 * Real.pi) x)) = G i (L (i.insertNth (a i) x))
  rw [hx, hper]

/-- A continuous nonnegative function whose integral over every period box is zero vanishes. -/
theorem eq_zero_of_integral {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (h : ∀ a : Fin 3 → ℝ, ∫ x in Icc a (fun i ↦ a i + 2 * Real.pi), g x = 0) (p : Fin 3 → ℝ) : g p = 0 := by
  have hpi := Real.pi_pos
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h0)
    (hg.continuousOn.integrableOn_compact isCompact_Icc)).1 (h fun i ↦ p i - Real.pi)
  have hsub : (Set.pi univ fun i ↦ Ioo (p i - Real.pi) (p i - Real.pi + 2 * Real.pi)) ⊆
      Icc (fun i ↦ p i - Real.pi) (fun i ↦ p i - Real.pi + 2 * Real.pi) := fun x hx ↦
    ⟨fun i ↦ (hx i (mem_univ i)).1.le, fun i ↦ (hx i (mem_univ i)).2.le⟩
  have h2 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub h1)
    (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo) hg.continuousOn continuousOn_const
  exact h2 fun i _ ↦ ⟨by linarith, by linarith⟩

/-- The mean of `m + g'(z)` for a periodic function `g` is `m`. -/
theorem mean_of_primitive {h : Coord3 → Mat3} (hdet : ∀ y, (h y).det = 1) {f g g' : ℝ → ℝ} {m : ℝ}
    (hg : ContDiff ℝ 1 g) (hper : ∀ z, g (z + 2 * Real.pi) = g z) (hd : ∀ z, HasDerivAt g (g' z) z)
    (hf : ∀ z, f z = m + g' z) (F : Coord3 → ℝ) (hF : ∀ y, F y = f (y 2)) : meanCell cube h F = m := by
  have hpi := Real.two_pi_pos
  have hG : ∀ i : Fin 3, ContDiff ℝ 1 fun y : Coord3 ↦ if i = 2 then g (y 2) else 0 := by
    intro i
    split_ifs
    · exact contDiff_z hg
    · exact contDiff_const
  have hP : ∀ i : Fin 3, Periodic3 cube fun y : Coord3 ↦ if i = 2 then g (y 2) else 0 := by
    intro i
    split_ifs
    · exact periodic_z hper
    · exact fun _ _ ↦ rfl
  have hdiv (y : Coord3) :
      ∑ i : Fin 3, partialCoord i (fun y : Coord3 ↦ if i = 2 then g (y 2) else 0) y = g' (y 2) := by
    have h2 := partialCoord_z (hd (y 2)) 2
    rw [ite_eq_left rfl] at h2
    simp [Fin.sum_univ_three, h2]
    simp [partialCoord]
  have h0 := integral_div (fun _ ↦ 0) _ hG hP
  simp only [hdiv] at h0
  have hc : Continuous fun x : Fin 3 → ℝ ↦ g' (x 2) := by
    have h1 : g' = deriv g := funext fun z ↦ (hd z).deriv.symm
    rw [h1]
    exact (hg.continuous_deriv le_rfl).comp (continuous_apply 2)
  have hi : IntegrableOn (fun x : Fin 3 → ℝ ↦ g' (x 2))
      (Icc (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 0 + 2 * Real.pi)) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hi' : IntegrableOn (fun _ : Fin 3 → ℝ ↦ m) (Icc (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 0 + 2 * Real.pi)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hv : volume.real (Icc (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 0 + 2 * Real.pi)) = (2 * Real.pi) ^ 3 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal]
    · simp
    · exact fun _ ↦ by simpa using hpi.le
  unfold meanCell
  simp only [hdet, Real.sqrt_one, mul_one, integral_cell, hF, hf]
  rw [integral_add hi' hi, h0, setIntegral_const, setIntegral_const, hv]
  simp only [smul_eq_mul, mul_one, add_zero]
  field_simp

/-- The mean of a polynomial in `x = cos z`: the means of `x²`, `x⁴`, `x⁶`, `x⁸`, `x¹⁰` are `1/2`, `3/8`, `5/16`,
`35/128`, `63/256`, and the means of the odd powers are zero. -/
theorem mean_poly {h : Coord3 → Mat3} (hdet : ∀ y, (h y).det = 1) (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ)
    (F : Coord3 → ℝ) (hF : ∀ y, F y = c₀ + c₁ * Real.cos (y 2) + c₂ * Real.cos (y 2) ^ 2 +
      c₃ * Real.cos (y 2) ^ 3 + c₄ * Real.cos (y 2) ^ 4 + c₅ * Real.cos (y 2) ^ 5 + c₆ * Real.cos (y 2) ^ 6 +
      c₇ * Real.cos (y 2) ^ 7 + c₈ * Real.cos (y 2) ^ 8 + c₉ * Real.cos (y 2) ^ 9 + c₁₀ * Real.cos (y 2) ^ 10) :
    meanCell cube h F = c₀ + c₂ / 2 + 3 / 8 * c₄ + 5 / 16 * c₆ + 35 / 128 * c₈ + 63 / 256 * c₁₀ := by
  obtain ⟨d₉, h₉⟩ : ∃ d, d = c₁₀ / 10 := ⟨_, rfl⟩
  obtain ⟨d₈, h₈⟩ : ∃ d, d = c₉ / 9 := ⟨_, rfl⟩
  obtain ⟨d₇, h₇⟩ : ∃ d, d = (c₈ + 9 * d₉) / 8 := ⟨_, rfl⟩
  obtain ⟨d₆, h₆⟩ : ∃ d, d = (c₇ + 8 * d₈) / 7 := ⟨_, rfl⟩
  obtain ⟨d₅, h₅⟩ : ∃ d, d = (c₆ + 7 * d₇) / 6 := ⟨_, rfl⟩
  obtain ⟨d₄, h₄⟩ : ∃ d, d = (c₅ + 6 * d₆) / 5 := ⟨_, rfl⟩
  obtain ⟨d₃, h₃⟩ : ∃ d, d = (c₄ + 5 * d₅) / 4 := ⟨_, rfl⟩
  obtain ⟨d₂, h₂⟩ : ∃ d, d = (c₃ + 4 * d₄) / 3 := ⟨_, rfl⟩
  obtain ⟨d₁, h₁⟩ : ∃ d, d = (c₂ + 3 * d₃) / 2 := ⟨_, rfl⟩
  obtain ⟨d₀, h₀⟩ : ∃ d, d = c₁ + 2 * d₂ := ⟨_, rfl⟩
  have hm : c₀ + c₂ / 2 + 3 / 8 * c₄ + 5 / 16 * c₆ + 35 / 128 * c₈ + 63 / 256 * c₁₀ = c₀ + d₁ := by
    rw [h₁, h₃, h₅, h₇, h₉]; ring
  rw [hm]
  have hd (z : ℝ) : HasDerivAt (fun z ↦ Real.sin z * (d₀ + d₁ * Real.cos z + d₂ * Real.cos z ^ 2 +
      d₃ * Real.cos z ^ 3 + d₄ * Real.cos z ^ 4 + d₅ * Real.cos z ^ 5 + d₆ * Real.cos z ^ 6 +
      d₇ * Real.cos z ^ 7 + d₈ * Real.cos z ^ 8 + d₉ * Real.cos z ^ 9))
      (Real.cos z * (d₀ + d₁ * Real.cos z + d₂ * Real.cos z ^ 2 +
        d₃ * Real.cos z ^ 3 + d₄ * Real.cos z ^ 4 + d₅ * Real.cos z ^ 5 + d₆ * Real.cos z ^ 6 +
        d₇ * Real.cos z ^ 7 + d₈ * Real.cos z ^ 8 + d₉ * Real.cos z ^ 9) -
        Real.sin z ^ 2 * (d₁ + 2 * d₂ * Real.cos z + 3 * d₃ * Real.cos z ^ 2 + 4 * d₄ * Real.cos z ^ 3 +
          5 * d₅ * Real.cos z ^ 4 + 6 * d₆ * Real.cos z ^ 5 + 7 * d₇ * Real.cos z ^ 6 +
          8 * d₈ * Real.cos z ^ 7 + 9 * d₉ * Real.cos z ^ 8)) z := by
    have h := Real.hasDerivAt_cos z
    have h' := (Real.hasDerivAt_sin z).mul (((((((((((hasDerivAt_const z d₀).add (h.const_mul d₁)).add
      ((h.pow 2).const_mul d₂)).add ((h.pow 3).const_mul d₃)).add ((h.pow 4).const_mul d₄)).add
      ((h.pow 5).const_mul d₅)).add ((h.pow 6).const_mul d₆)).add ((h.pow 7).const_mul d₇)).add
      ((h.pow 8).const_mul d₈)).add ((h.pow 9).const_mul d₉)))
    refine h'.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    norm_num
    ring
  refine mean_of_primitive hdet (by fun_prop)
    (fun z ↦ by simp only [Real.sin_add_two_pi, Real.cos_add_two_pi]) hd (fun z ↦ rfl) F fun y ↦ ?_
  rw [hF]
  have hs := Real.sin_sq_add_cos_sq (y 2)
  have e₁₀ : c₁₀ = 10 * d₉ := by rw [h₉]; ring
  have e₉ : c₉ = 9 * d₈ := by rw [h₈]; ring
  have e₈ : c₈ = 8 * d₇ - 9 * d₉ := by rw [h₇]; ring
  have e₇ : c₇ = 7 * d₆ - 8 * d₈ := by rw [h₆]; ring
  have e₆ : c₆ = 6 * d₅ - 7 * d₇ := by rw [h₅]; ring
  have e₅ : c₅ = 5 * d₄ - 6 * d₆ := by rw [h₄]; ring
  have e₄ : c₄ = 4 * d₃ - 5 * d₅ := by rw [h₃]; ring
  have e₃ : c₃ = 3 * d₂ - 4 * d₄ := by rw [h₂]; ring
  have e₂ : c₂ = 2 * d₁ - 3 * d₃ := by rw [h₁]; ring
  have e₁ : c₁ = d₀ - 2 * d₂ := by rw [h₀]; ring
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, eq_sub_of_add_eq hs]
  ring

/-! ### Uniqueness of the gradient of a potential -/

theorem partialCoord_mul (i : Fin 3) {f g : Coord3 → ℝ} {y : Coord3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    partialCoord i (fun y ↦ f y * g y) y = f y * partialCoord i g y + g y * partialCoord i f y := by
  simp only [partialCoord, fderiv_fun_mul hf hg]
  simp

theorem contDiff_partialCoord (i : Fin 3) {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialCoord i f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem periodic_partialCoord (i : Fin 3) {f : Coord3 → ℝ} (hf : Periodic3 cube f) :
    Periodic3 cube (partialCoord i f) := by
  intro y j
  have h : (fun x ↦ f (x + cube j)) = f := funext fun x ↦ hf x j
  unfold partialCoord
  rw [← fderiv_comp_add_right, h]

/-- The weights `hⁱⁱ` as functions of `z`. -/
def weight (i : Fin 3) (z : ℝ) : ℝ := ![Real.exp (-4 * Real.sin z), Real.exp (4 * Real.sin z), 1] i

theorem weight_pos (i : Fin 3) (z : ℝ) : 0 < weight i z := by
  fin_cases i
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exact one_pos

theorem contDiff_weight (i : Fin 3) : ContDiff ℝ ∞ (weight i) := by
  fin_cases i
  · exact contDiff_exp_neg
  · exact contDiff_exp_pos
  · exact contDiff_const

/-- The weight `hⁱⁱ` does not depend on the coordinate `i`. -/
theorem partialCoord_weight (i : Fin 3) (y : Coord3) : partialCoord i (fun y ↦ weight i (y 2)) y = 0 := by
  have h : HasDerivAt (weight i) (deriv (weight i) (y 2)) (y 2) :=
    (((contDiff_weight i).differentiable (by simp)) _).hasDerivAt
  rw [partialCoord_z h]
  split_ifs with hi
  · subst hi
    exact deriv_const _ _
  · rfl

/-- A smooth periodic solution of `hⁱⁱ ∂ᵢ∂ᵢ D = 0` has zero gradient: `∑ ∂ᵢ(hⁱⁱ D ∂ᵢD) = ∑ hⁱⁱ (∂ᵢD)²`, and the
integral of the left side over every period box is zero. -/
theorem gradient_eq_zero {D : Coord3 → ℝ} (hD : ContDiff ℝ ∞ D) (hper : Periodic3 cube D)
    (h : ∀ y, ∑ i, weight i (y 2) * partialCoord i (partialCoord i D) y = 0) (i : Fin 3) (y : Coord3) :
    partialCoord i D y = 0 := by
  have hle : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let G : Fin 3 → Coord3 → ℝ := fun i y ↦ weight i (y 2) * (D y * partialCoord i D y)
  have hG (i : Fin 3) : ContDiff ℝ ∞ (G i) :=
    (contDiff_z (contDiff_weight i)).mul (hD.mul (contDiff_partialCoord i hD))
  have hGper (i : Fin 3) : Periodic3 cube (G i) := by
    intro y j
    have hw : weight i ((y + cube j) 2) = weight i (y 2) := by
      refine periodic_z (f := weight i) (fun z ↦ ?_) y j
      simp only [weight, Real.sin_add_two_pi]
    simp only [G]
    rw [hw, hper, periodic_partialCoord i hper]
  have hdiv (y : Coord3) : ∑ i, partialCoord i (G i) y = ∑ i, weight i (y 2) * partialCoord i D y ^ 2 := by
    have h1 (i : Fin 3) : partialCoord i (G i) y = weight i (y 2) * partialCoord i D y ^ 2 +
        D y * (weight i (y 2) * partialCoord i (partialCoord i D) y) := by
      have hD' := (contDiff_partialCoord i hD).differentiable hne y
      have h2 := partialCoord_mul i (f := fun y ↦ weight i (y 2)) (g := fun y ↦ D y * partialCoord i D y)
        ((contDiff_z (contDiff_weight i)).differentiable hne y)
        ((hD.mul (contDiff_partialCoord i hD)).differentiable hne y)
      have h3 := partialCoord_mul i (hD.differentiable hne y) hD'
      rw [partialCoord_weight, h3] at h2
      refine h2.trans ?_
      ring
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]
  have hnn (y : Coord3) (i : Fin 3) : 0 ≤ weight i (y 2) * partialCoord i D y ^ 2 :=
    mul_nonneg (weight_pos _ _).le (sq_nonneg _)
  have hcont : Continuous fun x : Fin 3 → ℝ ↦
      ∑ i, weight i ((WithLp.toLp 2 x : Coord3) 2) * partialCoord i D (WithLp.toLp 2 x) ^ 2 := by
    have h1 : Continuous fun y : Coord3 ↦ ∑ i, weight i (y 2) * partialCoord i D y ^ 2 :=
      continuous_finsetSum _ fun i _ ↦ (contDiff_z (contDiff_weight i)).continuous.mul
        ((contDiff_partialCoord i hD).continuous.pow 2)
    exact h1.comp (PiLp.continuous_toLp 2 _)
  have h0 := eq_zero_of_integral hcont (fun x ↦ Finset.sum_nonneg fun i _ ↦ hnn _ i) (fun a ↦ by
    have h1 := integral_div a G (fun i ↦ (hG i).of_le hle) hGper
    simpa only [hdiv] using h1) (WithLp.ofLp y)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn y i).1 h0 i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left (weight_pos _ _).ne')

/-- The Laplacian of the metric: the terms with Christoffel symbols cancel. -/
theorem laplacian_metric (φ : Coord3 → ℝ) (y : Coord3) :
    ∑ i, ∑ j, (metric y)⁻¹ i j * (partialCoord i (partialCoord j φ) y -
      ∑ k, christoffel metric k i j y * partialCoord k φ y) =
      ∑ i, weight i (y 2) * partialCoord i (partialCoord i φ) y := by
  have h := exp_mul_exp (y 2)
  simp only [metric_inv, christoffel_metric]
  simp only [hzInv, Γz, weight, Fin.sum_univ_three]
  generalize Real.exp (4 * Real.sin (y 2)) = a at *
  generalize Real.exp (-4 * Real.sin (y 2)) = b at *
  simp [Matrix.diagonal]
  ring1

/-! ### The potential -/

/-- The potential as a function of `z`. -/
def pz (z : ℝ) : ℝ :=
  -(110 / 3) * Real.cos z - 17 / 2 * Real.cos z ^ 2 - 40 / 9 * Real.cos z ^ 3 - 3 / 2 * Real.cos z ^ 4

/-- The derivative of the potential. -/
def dpz (z : ℝ) : ℝ :=
  Real.sin z * (110 / 3 + 17 * Real.cos z + 40 / 3 * Real.cos z ^ 2 + 6 * Real.cos z ^ 3)

theorem hasDerivAt_pz (z : ℝ) : HasDerivAt pz (dpz z) z := by
  have h := Real.hasDerivAt_cos z
  have h' := (((h.const_mul (-(110 / 3))).sub ((h.pow 2).const_mul (17 / 2))).sub
    ((h.pow 3).const_mul (40 / 9))).sub ((h.pow 4).const_mul (3 / 2))
  refine h'.congr_deriv ?_
  unfold dpz
  norm_num
  ring

theorem hasDerivAt_dpz (z : ℝ) : HasDerivAt dpz (thz z - 37) z := by
  have h := Real.hasDerivAt_cos z
  have hs := Real.sin_sq_add_cos_sq z
  have h' := (Real.hasDerivAt_sin z).mul ((((hasDerivAt_const z (110 / 3 : ℝ)).add (h.const_mul 17)).add
    ((h.pow 2).const_mul (40 / 3))).add ((h.pow 3).const_mul 6))
  refine h'.congr_deriv ?_
  unfold thz
  simp only [Pi.add_apply, Pi.pow_apply]
  norm_num
  linear_combination (-(17 + 80 / 3 * Real.cos z + 18 * Real.cos z ^ 2)) * hs

/-- The explicit potential. -/
def potential (y : Coord3) : ℝ := pz (y 2)

theorem partialCoord_potential (i : Fin 3) :
    partialCoord i potential = fun y ↦ if i = 2 then dpz (y 2) else 0 :=
  funext fun y ↦ partialCoord_z (hasDerivAt_pz (y 2)) i

theorem partialCoord_partialCoord_potential (i : Fin 3) (y : Coord3) :
    partialCoord i (partialCoord i potential) y = if i = 2 then expansion y - 37 else 0 := by
  rw [partialCoord_potential]
  split_ifs with hi
  · exact (partialCoord_z (hasDerivAt_dpz (y 2)) i).trans (ite_eq_left hi)
  · simp [partialCoord]

theorem contDiff_potential : ContDiff ℝ ∞ potential := contDiff_z (by unfold pz; fun_prop)

theorem periodic_potential : Periodic3 cube potential :=
  periodic_z fun z ↦ by simp only [pz, Real.cos_add_two_pi]

theorem laplacian_potential (y : Coord3) :
    ∑ i, weight i (y 2) * partialCoord i (partialCoord i potential) y = expansion y - 37 := by
  simp only [partialCoord_partialCoord_potential, Fin.sum_univ_three]
  simp [weight]

/-- The gradient of a potential is unique. -/
theorem gradient_unique {φ : Coord3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hper : Periodic3 cube φ)
    (h : ∀ y, ∑ i, weight i (y 2) * partialCoord i (partialCoord i φ) y = expansion y - 37) (i : Fin 3)
    (y : Coord3) : partialCoord i φ y = if i = 2 then dpz (y 2) else 0 := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hsub {f g : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
      partialCoord i (fun y ↦ f y - g y) = fun y ↦ partialCoord i f y - partialCoord i g y := by
    funext y
    simp only [partialCoord, fderiv_fun_sub (hf.differentiable hne y) (hg.differentiable hne y)]
    simp
  have h0 := gradient_eq_zero (D := fun y ↦ φ y - potential y) (hφ.sub contDiff_potential)
    (fun y j ↦ congrArg₂ (· - ·) (hper y j) (periodic_potential y j)) (fun y ↦ by
      have h1 (i : Fin 3) : partialCoord i (partialCoord i fun y ↦ φ y - potential y) y =
          partialCoord i (partialCoord i φ) y - partialCoord i (partialCoord i potential) y := by
        rw [hsub hφ contDiff_potential,
          hsub (contDiff_partialCoord i hφ) (contDiff_partialCoord i contDiff_potential)]
      simp only [h1, mul_sub]
      rw [Finset.sum_sub_distrib, h, laplacian_potential, sub_self]) i y
  rw [hsub hφ contDiff_potential, partialCoord_potential] at h0
  exact sub_eq_zero.1 h0

/-! ### Polynomial inequalities -/

/-- A lower bound on `[-1, 1]` for the quotient that appears in `density_bound`. For `x ≥ 0` and for `x ≤ 0` the
polynomial with rounded coefficients, made homogeneous with `1 = |x| + (1 - |x|)`, has positive coefficients. -/
theorem quotient_bound {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    1 ≤ 608157481136367 / 250000000000 - 1455629905339 / 625000000 * x - 1347672151 / 1250000 * x ^ 2 +
      84116646 / 15625 * x ^ 3 + 3291052 / 625 * x ^ 4 + 113088 / 25 * x ^ 5 + 2304 * x ^ 6 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨w, hw⟩ : ∃ w, w = 1 - x := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by linarith
    have h3 : 0 ≤ 2431 * w ^ 6 + 12256 * w ^ 5 * x + 23736 * w ^ 4 * x ^ 2 + 26387 * w ^ 3 * x ^ 3 +
        28105 * w ^ 2 * x ^ 4 + 29822 * w * x ^ 5 + 16497 * x ^ 6 := by positivity
    have h4 : 2431 * w ^ 6 + 12256 * w ^ 5 * x + 23736 * w ^ 4 * x ^ 2 + 26387 * w ^ 3 * x ^ 3 +
        28105 * w ^ 2 * x ^ 4 + 29822 * w * x ^ 5 + 16497 * x ^ 6 =
        2432 - 2330 * x - 1079 * x ^ 2 + 5383 * x ^ 3 + 5265 * x ^ 4 + 4523 * x ^ 5 + 2304 * x ^ 6 - 1 := by
      rw [hw]; ring
    have p2 := pow_nonneg hx 2
    have p3 := pow_nonneg hx 3
    have p4 := pow_nonneg hx 4
    have p5 := pow_nonneg hx 5
    linarith
  · obtain ⟨v, hv⟩ : ∃ v, v = -x := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - v := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by linarith
    have hw0 : 0 ≤ w := by linarith
    have h3 : 0 ≤ 2431 * w ^ 6 + 16915 * w ^ 5 * v + 47031 * w ^ 4 * v ^ 2 + 62210 * w ^ 3 * v ^ 3 +
        42394 * w ^ 2 * v ^ 4 + 11769 * w * v ^ 5 + 1342 * v ^ 6 := by positivity
    have h4 : 2431 * w ^ 6 + 16915 * w ^ 5 * v + 47031 * w ^ 4 * v ^ 2 + 62210 * w ^ 3 * v ^ 3 +
        42394 * w ^ 2 * v ^ 4 + 11769 * w * v ^ 5 + 1342 * v ^ 6 =
        2432 + 2329 * v - 1079 * v ^ 2 - 5384 * v ^ 3 + 5265 * v ^ 4 - 4524 * v ^ 5 + 2304 * v ^ 6 - 1 := by
      rw [hw]; ring
    have p2 := pow_nonneg hv0 2
    have p3 := pow_nonneg hv0 3
    have p4 := pow_nonneg hv0 4
    have p5 := pow_nonneg hv0 5
    have hxv : x = -v := by linarith
    rw [hxv]
    ring_nf at h3 h4 p2 p3 p4 p5 ⊢
    linarith

/-- The polynomial `P(x) = 6 · 16πGρ` of the density is larger than `6 · 33.735` on `[-1, 1]`. -/
theorem density_bound {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    6 * 33.735 < 1344 + 2240 * x - 1264 * x ^ 2 - 1280 * x ^ 3 + 8768 * x ^ 4 + 14720 * x ^ 5 +
      12544 * x ^ 6 + 7680 * x ^ 7 + 2304 * x ^ 8 := by
  have h3 := mul_nonneg (sq_nonneg (x + 685 / 1000)) (sub_nonneg.2 (quotient_bound h1 h2))
  have h4 := sq_nonneg (x + 685 / 1000 + 785694406353 / 12500000000000)
  have h5 : 1344 + 2240 * x - 1264 * x ^ 2 - 1280 * x ^ 3 + 8768 * x ^ 4 + 14720 * x ^ 5 +
      12544 * x ^ 6 + 7680 * x ^ 7 + 2304 * x ^ 8 - 6 * 33.735 = (x + 685 / 1000) ^ 2 *
      (608157481136367 / 250000000000 - 1455629905339 / 625000000 * x - 1347672151 / 1250000 * x ^ 2 +
        84116646 / 15625 * x ^ 3 + 3291052 / 625 * x ^ 4 + 113088 / 25 * x ^ 5 + 2304 * x ^ 6) +
      785694406353 / 6250000000000 * (x + 685 / 1000) + 531115482164889 / 10000000000000000 := by
    norm_num
    ring
  nlinarith

theorem expansion_bound {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    0 < 20 + 10 * x + 16 * x ^ 2 + 40 * x ^ 3 + 24 * x ^ 4 := by
  nlinarith [sq_nonneg (x * (x + 5 / 6)), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-! ### The averages -/

theorem density_data (y : Coord3) : data.density y =
    (1344 + 2240 * Real.cos (y 2) - 1264 * Real.cos (y 2) ^ 2 - 1280 * Real.cos (y 2) ^ 3 +
      8768 * Real.cos (y 2) ^ 4 + 14720 * Real.cos (y 2) ^ 5 + 12544 * Real.cos (y 2) ^ 6 +
      7680 * Real.cos (y 2) ^ 7 + 2304 * Real.cos (y 2) ^ 8) / 6 := by
  change scalarCoord metric y + 2 / 3 * thz (y 2) ^ 2 - normSqCoord metric shear y = _
  rw [scalar_metric, normSq_shear, thz]
  ring

theorem mean_expansion : data.mean data.θ = 37 :=
  (mean_poly det_metric 20 10 16 40 24 0 0 0 0 0 0 _ fun y ↦ by
    change thz (y 2) = _
    rw [thz]; ring).trans (by norm_num)

theorem mean_scalar : data.mean (scalarCoord data.h) = -4 :=
  (mean_poly det_metric 0 0 (-8) 0 0 0 0 0 0 0 0 _ fun y ↦ by
    rw [show scalarCoord data.h y = _ from scalar_metric y]; ring).trans (by norm_num)

theorem mean_density : data.mean data.density = 1425 :=
  (mean_poly det_metric (1344 / 6) (2240 / 6) (-1264 / 6) (-1280 / 6) (8768 / 6) (14720 / 6) (12544 / 6)
    (7680 / 6) (2304 / 6) 0 0 _ fun y ↦ by rw [density_data]; ring).trans (by norm_num)

theorem mean_normSq : data.mean (normSqCoord data.h data.s) = 560 / 3 :=
  (mean_poly det_metric (128 / 3) (-320 / 3) 696 (4480 / 3) (-352 / 3) (-1280) (-512) 0 0 0 0 _ fun y ↦ by
    rw [show normSqCoord data.h data.s y = _ from normSq_shear y]; ring).trans (by norm_num)

theorem variance_data : data.variance = 2109 / 2 := by
  unfold TorusData.variance
  rw [mean_expansion]
  refine (mean_poly det_metric 289 (-340) (-444) (-1040) 240 1760 2368 1920 576 0 0 _ fun y ↦ ?_).trans
    (by norm_num)
  change (thz (y 2) - 37) ^ 2 = _
  rw [thz]; ring

theorem backreaction_data : data.backreaction = 1549 / 3 := by
  unfold TorusData.backreaction
  rw [variance_data, mean_normSq]
  norm_num

theorem hubble_data : data.hubble = 37 / 3 := by
  unfold TorusData.hubble
  rw [mean_expansion]

theorem deceleration_data : data.deceleration = -1921 / 5476 := by
  unfold TorusData.deceleration
  rw [mean_density, hubble_data, backreaction_data]
  norm_num

theorem omegaCurvature_data : data.omegaCurvature = 6 / 1369 := by
  unfold TorusData.omegaCurvature
  rw [mean_scalar, hubble_data]
  norm_num

theorem isPotential_potential : data.IsPotential potential := by
  refine ⟨contDiff_potential, periodic_potential, fun y ↦ ?_⟩
  rw [mean_expansion]
  exact (laplacian_metric potential y).trans (laplacian_potential y)

/-- `Rᵢⱼ Dⁱφ Dʲφ = -8 cos² z · φ'(z)²` for every potential `φ`. -/
theorem ricci_gradient {φ : Coord3 → ℝ} (hφ : data.IsPotential φ) (y : Coord3) :
    ∑ i, ∑ j, ricci data.h i j y * (∑ k, (data.h y)⁻¹ i k * partialCoord k φ y) *
      (∑ k, (data.h y)⁻¹ j k * partialCoord k φ y) = -8 * Real.cos (y 2) ^ 2 * dpz (y 2) ^ 2 := by
  have hg := gradient_unique hφ.1 hφ.2.1 (fun y ↦ by
    have h := hφ.2.2 y
    rw [mean_expansion] at h
    exact (laplacian_metric φ y).symm.trans h)
  change ∑ i, ∑ j, ricci metric i j y * (∑ k, (metric y)⁻¹ i k * partialCoord k φ y) *
      (∑ k, (metric y)⁻¹ j k * partialCoord k φ y) = _
  simp only [ricci_metric, metric_inv, hg]
  simp only [ricz, hzInv, Fin.sum_univ_three]
  simp [Matrix.diagonal]
  ring1

theorem alignment_data {φ : Coord3 → ℝ} (hφ : data.IsPotential φ) : data.alignment φ = -151561 / 75924 := by
  unfold TorusData.alignment
  have h : data.mean (fun y ↦ ∑ i, ∑ j, ricci data.h i j y * (∑ k, (data.h y)⁻¹ i k * partialCoord k φ y) *
      (∑ k, (data.h y)⁻¹ j k * partialCoord k φ y)) = -151561 / 72 := by
    refine (mean_poly det_metric 0 0 (-8 * (110 / 3) ^ 2) (-8 * (2 * (110 / 3) * 17))
      (-8 * (17 ^ 2 + 2 * (110 / 3) * (40 / 3) - (110 / 3) ^ 2))
      (-8 * (2 * (110 / 3) * 6 + 2 * 17 * (40 / 3) - 2 * (110 / 3) * 17))
      (-8 * ((40 / 3) ^ 2 + 2 * 17 * 6 - (17 ^ 2 + 2 * (110 / 3) * (40 / 3))))
      (-8 * (2 * (40 / 3) * 6 - (2 * (110 / 3) * 6 + 2 * 17 * (40 / 3))))
      (-8 * (6 ^ 2 - ((40 / 3) ^ 2 + 2 * 17 * 6))) (-8 * (-(2 * (40 / 3) * 6))) (-8 * (-6 ^ 2)) _
      fun y ↦ ?_).trans (by norm_num)
    rw [ricci_gradient hφ, dpz, mul_pow, eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (y 2))]
    ring
  rw [h, variance_data]
  norm_num

theorem ceiling_data {φ : Coord3 → ℝ} (hφ : data.IsPotential φ) :
    data.backreaction / data.ceiling φ = 313172173 / 319642149 := by
  unfold TorusData.ceiling
  rw [alignment_data hφ, variance_data, backreaction_data]
  norm_num

/-- The shear in the form of the paper, with `μ = -20 sin z - 8 sin 2z`, `s₃ = -μ'/3`, `u = -xμ`. -/
theorem shear_eq (y : Coord3) :
    let μ : ℝ → ℝ := fun z ↦ -20 * Real.sin z - 8 * Real.sin (2 * z)
    let s₃ := -deriv μ (y 2) / 3
    let u := -Real.cos (y 2) * μ (y 2)
    shear y = Matrix.diagonal ![Real.exp (4 * Real.sin (y 2)) * (-s₃ / 2 + u),
      Real.exp (-4 * Real.sin (y 2)) * (-s₃ / 2 - u), s₃] := by
  intro μ s₃ u
  have hμ : HasDerivAt μ (-20 * Real.cos (y 2) - 16 * (2 * Real.cos (y 2) ^ 2 - 1)) (y 2) := by
    have h2 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 (y 2) := by
      simpa using (hasDerivAt_id (y 2)).const_mul 2
    have h := ((Real.hasDerivAt_sin (y 2)).const_mul (-20)).sub (h2.sin.const_mul 8)
    refine h.congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  have hs : s₃ = s3z (y 2) := by
    simp only [s₃, hμ.deriv, s3z]; ring
  have hu : u = uz (y 2) := by
    simp only [u, μ, uz, Real.sin_two_mul]; ring
  rw [hs, hu]
  rfl

end Torus5

open Torus5 in
/-- **Theorem 5 (2).** The explicit data on the torus `[0, 2π)³` with `γ = diag(e^{4 sin z}, e^{-4 sin z}, 1)`. With
`x = cos z`, `μ = -20 sin z - 8 sin 2z`, `s₃ = -μ'/3`, `u = -xμ`, the mixed components of the shear are
`diag(-s₃/2 + u, -s₃/2 - u, s₃)`. The momentum constraint holds (it is part of `TorusData`), the shear is `LW` for
`W = -(μ/4) ∂_z`, the density is positive everywhere with the minimum `16πGρ ≈ 33.74`, `θ > 0` everywhere, and all
averages have the printed values. The number `q` is the one that the averaged equations give for these initial data. -/
theorem theorem_5_2 : ∃ T : TorusData cube,
    (∀ y, T.h y = Matrix.diagonal ![Real.exp (4 * Real.sin (y 2)), Real.exp (-4 * Real.sin (y 2)), 1]) ∧
    (∀ y, T.θ y = 20 + 10 * Real.cos (y 2) + 16 * Real.cos (y 2) ^ 2 + 40 * Real.cos (y 2) ^ 3 +
      24 * Real.cos (y 2) ^ 4) ∧
    (∀ y, let μ : ℝ → ℝ := fun z ↦ -20 * Real.sin z - 8 * Real.sin (2 * z)
      let s₃ := -deriv μ (y 2) / 3
      let u := -Real.cos (y 2) * μ (y 2)
      T.s y = Matrix.diagonal ![Real.exp (4 * Real.sin (y 2)) * (-s₃ / 2 + u),
        Real.exp (-4 * Real.sin (y 2)) * (-s₃ / 2 - u), s₃]) ∧
    (∀ y i j, let w : Fin 3 → Coord3 → ℝ := fun k z ↦
        if k = 2 then (20 * Real.sin (z 2) + 8 * Real.sin (2 * z 2)) / 4 else 0
      T.s y i j = (∑ k, (T.h y j k * covVector T.h w i k y + T.h y i k * covVector T.h w j k y)) -
        2 / 3 * T.h y i j * (∑ k, covVector T.h w k k y)) ∧
    (∀ y, Real.sqrt (T.h y).det = 1) ∧ (∀ y, scalarCoord T.h y = -8 * Real.cos (y 2) ^ 2) ∧
    (∀ y, 0 < T.density y) ∧ (∀ y, 33.735 < T.density y) ∧ (∃ y, T.density y < 33.745) ∧ (∀ y, 0 < T.θ y) ∧
    T.mean T.θ = 37 ∧ T.mean (scalarCoord T.h) = -4 ∧ T.mean T.density = 1425 ∧
    T.backreaction = 1549 / 3 ∧ T.deceleration = -1921 / 5476 ∧ T.omegaCurvature = 6 / 1369 ∧
    (∃ φ, T.IsPotential φ) ∧ ∀ φ, T.IsPotential φ → T.alignment φ = -151561 / 75924 ∧
      T.backreaction / T.ceiling φ = 313172173 / 319642149 := by
  have hρ (y : Coord3) : 33.735 < data.density y := by
    have h := density_bound (Real.neg_one_le_cos (y 2)) (Real.cos_le_one (y 2))
    rw [density_data]
    linarith
  refine ⟨data, fun _ ↦ rfl, fun _ ↦ rfl, shear_eq, shear_eq_conformalKilling, fun y ↦ ?_, scalar_metric,
    fun y ↦ lt_trans (by norm_num) (hρ y), hρ, ⟨EuclideanSpace.single 2 (Real.arccos (-(685 / 1000))), ?_⟩,
    fun y ↦ expansion_bound (Real.neg_one_le_cos (y 2)) (Real.cos_le_one (y 2)), mean_expansion, mean_scalar,
    mean_density, backreaction_data, deceleration_data, omegaCurvature_data, ⟨potential, isPotential_potential⟩,
    fun φ hφ ↦ ⟨alignment_data hφ, ceiling_data hφ⟩⟩
  · rw [show (data.h y).det = 1 from det_metric y, Real.sqrt_one]
  · rw [density_data]
    have h : Real.cos ((EuclideanSpace.single 2 (Real.arccos (-(685 / 1000))) : Coord3) 2) = -(685 / 1000) := by
      rw [show (EuclideanSpace.single 2 (Real.arccos (-(685 / 1000))) : Coord3) 2 = Real.arccos (-(685 / 1000)) by simp]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    rw [h]
    norm_num

end CosmicBackreaction

end
