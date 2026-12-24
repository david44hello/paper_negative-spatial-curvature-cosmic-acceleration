-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Collar

@[expose] public section

/-!
# Theorem 6: the Neumann potential of a spherically symmetric ball in flat space

The proof uses only the weak maximum principle. Let `L = yᵢ ∂ⱼ - yⱼ ∂ᵢ` be a rotation field, `E = ∑ yₖ ∂ₖ` the radial
field and `u = L φ`.

* `L` commutes with `Δ`, and `L` of a radial function is zero, so `Δ u = L Δ φ = 0` in the open ball.
* `Δ (E u) = E (Δ u) + 2 Δ u = 0` in the open ball, so `E u` is harmonic too.
* `E` commutes with `L`, `E φ = 0` on the sphere and `L` is tangential to the sphere, so `E u = L (E φ) = 0` on the sphere.
* By the maximum principle `E u = 0` in the ball. So `u` is constant on every ray, and `u = u(0) = 0`.
* On the sphere `yᵢ ∂ⱼ φ = yⱼ ∂ᵢ φ` and `∑ yᵢ ∂ᵢ φ = 0` give `|y|² ∂ⱼ φ = yⱼ ∑ yᵢ ∂ᵢ φ = 0`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace CosmicBackreaction

namespace Ball

/-! ### Rules for the coordinate derivatives of smooth functions -/

lemma smooth_partial {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialCoord i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma smooth_coord (i : Fin 3) : ContDiff ℝ ∞ (fun y : Coord3 ↦ y i) := by fun_prop

lemma diff {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma partial_add {f g : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (y : Coord3) :
    partialCoord i (fun z ↦ f z + g z) y = partialCoord i f y + partialCoord i g y := by
  simp only [partialCoord]
  rw [fderiv_fun_add (diff hf y) (diff hg y)]
  rfl

lemma partial_sub {f g : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (y : Coord3) :
    partialCoord i (fun z ↦ f z - g z) y = partialCoord i f y - partialCoord i g y := by
  simp only [partialCoord]
  rw [fderiv_fun_sub (diff hf y) (diff hg y)]
  rfl

lemma partial_const_mul {g : Coord3 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (i : Fin 3) (y : Coord3) :
    partialCoord i (fun z ↦ c * g z) y = c * partialCoord i g y := by
  simp only [partialCoord]
  rw [fderiv_const_mul (diff hg y)]
  rfl

lemma partial_sum {f : Fin 3 → Coord3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (i : Fin 3) (y : Coord3) :
    partialCoord i (fun z ↦ ∑ k, f k z) y = ∑ k, partialCoord i (f k) y := by
  simp only [partialCoord]
  rw [fderiv_fun_sum fun k _ ↦ diff (hf k) y]
  simp

lemma partial_coord (i j : Fin 3) (y : Coord3) :
    partialCoord i (fun z ↦ z j) y = if j = i then 1 else 0 := by
  have h : HasFDerivAt (fun z : Coord3 ↦ z j) (EuclideanSpace.proj j : Coord3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj j : Coord3 →L[ℝ] ℝ).hasFDerivAt
  simp [partialCoord, h.fderiv, e]

/-- `∂ₖ (yᵢ g) = δᵢₖ g + yᵢ ∂ₖ g`. -/
lemma partial_coord_mul {g : Coord3 → ℝ} (hg : ContDiff ℝ ∞ g) (k i : Fin 3) (y : Coord3) :
    partialCoord k (fun z ↦ z i * g z) y = (if i = k then 1 else 0) * g y + y i * partialCoord k g y := by
  rw [← partial_coord k i y]
  simp only [partialCoord]
  rw [fderiv_fun_mul (diff (smooth_coord i) y) (diff hg y)]
  simp [mul_comm, add_comm]

/-- Coordinate derivatives of a smooth function commute. -/
lemma partial_comm {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (y : Coord3) :
    partialCoord i (partialCoord j f) y = partialCoord j (partialCoord i f) y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have key : ∀ a b : Fin 3, partialCoord a (partialCoord b f) y = fderiv ℝ (fderiv ℝ f) y (e a) (e b) := by
    intro a b
    change fderiv ℝ (fun z ↦ fderiv ℝ f z (e b)) y (e a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- Functions that agree near a point have the same coordinate derivatives there. -/
lemma partial_congr {f g : Coord3 → ℝ} {y : Coord3} (h : f =ᶠ[nhds y] g) (i : Fin 3) :
    partialCoord i f y = partialCoord i g y := by
  simp only [partialCoord, h.fderiv_eq]

/-! ### The Laplacian, the rotation fields and the radial field -/

/-- The Laplacian `Δ f = ∑ ∂ₖ ∂ₖ f`. -/
def lap (f : Coord3 → ℝ) (y : Coord3) : ℝ := ∑ k, partialCoord k (partialCoord k f) y

/-- The rotation field `L f = yᵢ ∂ⱼ f - yⱼ ∂ᵢ f`. -/
def rot (i j : Fin 3) (f : Coord3 → ℝ) (y : Coord3) : ℝ :=
  y i * partialCoord j f y - y j * partialCoord i f y

/-- The radial field `E f = ∑ yₖ ∂ₖ f`. -/
def euler (f : Coord3 → ℝ) (y : Coord3) : ℝ := ∑ k, y k * partialCoord k f y

lemma smooth_mul_partial {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z ↦ z i * partialCoord j f z) := (smooth_coord i).mul (smooth_partial hf j)

lemma smooth_lap {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  ContDiff.sum fun k _ ↦ smooth_partial (smooth_partial hf k) k

lemma smooth_rot {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) : ContDiff ℝ ∞ (rot i j f) :=
  (smooth_mul_partial hf i j).sub (smooth_mul_partial hf j i)

lemma smooth_euler {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (euler f) :=
  ContDiff.sum fun k _ ↦ smooth_mul_partial hf k k

lemma lap_zero (y : Coord3) : lap (fun _ ↦ 0) y = 0 := by
  have h : ∀ k, partialCoord k (fun _ : Coord3 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun k ↦ funext fun z ↦ by
    simp [partialCoord]
  simp [lap, h]

lemma lap_add {f g : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : Coord3) :
    lap (fun z ↦ f z + g z) y = lap f y + lap g y := by
  simp only [lap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show partialCoord k (fun z ↦ f z + g z) = fun z ↦ partialCoord k f z + partialCoord k g z from
    funext fun z ↦ partial_add hf hg k z]
  exact partial_add (smooth_partial hf k) (smooth_partial hg k) k y

lemma lap_sub {f g : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : Coord3) :
    lap (fun z ↦ f z - g z) y = lap f y - lap g y := by
  simp only [lap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show partialCoord k (fun z ↦ f z - g z) = fun z ↦ partialCoord k f z - partialCoord k g z from
    funext fun z ↦ partial_sub hf hg k z]
  exact partial_sub (smooth_partial hf k) (smooth_partial hg k) k y

lemma lap_const_mul {g : Coord3 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (y : Coord3) :
    lap (fun z ↦ c * g z) y = c * lap g y := by
  simp only [lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show partialCoord k (fun z ↦ c * g z) = fun z ↦ c * partialCoord k g z from
    funext fun z ↦ partial_const_mul hg c k z]
  exact partial_const_mul (smooth_partial hg k) c k y

lemma lap_sum {f : Fin 3 → Coord3 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (y : Coord3) :
    lap (fun z ↦ ∑ k, f k z) y = ∑ k, lap (f k) y := by
  simp only [Fin.sum_univ_three]
  rw [lap_add ((hf 0).add (hf 1)) (hf 2), lap_add (hf 0) (hf 1)]

/-- `Δ (yᵢ g) = 2 ∂ᵢ g + yᵢ Δ g`. -/
lemma lap_coord_mul {g : Coord3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) (y : Coord3) :
    lap (fun z ↦ z i * g z) y = 2 * partialCoord i g y + y i * lap g y := by
  have h : ∀ k, partialCoord k (partialCoord k (fun z ↦ z i * g z)) y =
      2 * ((if i = k then 1 else 0) * partialCoord k g y) + y i * partialCoord k (partialCoord k g) y := by
    intro k
    rw [show partialCoord k (fun z ↦ z i * g z) =
      fun z ↦ (if i = k then 1 else 0) * g z + z i * partialCoord k g z from
      funext fun z ↦ partial_coord_mul hg k i z]
    rw [partial_add (contDiff_const.mul hg) (smooth_mul_partial hg i k), partial_coord_mul (smooth_partial hg k),
      partial_const_mul hg]
    ring
  simp only [lap, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- `Δ ∂ᵢ f = ∂ᵢ Δ f`. -/
lemma lap_partial {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (y : Coord3) :
    lap (partialCoord i f) y = partialCoord i (lap f) y := by
  have h : partialCoord i (lap f) y = ∑ k, partialCoord i (partialCoord k (partialCoord k f)) y :=
    partial_sum (fun k ↦ smooth_partial (smooth_partial hf k) k) i y
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show partialCoord k (partialCoord i f) = partialCoord i (partialCoord k f) from
    funext fun z ↦ partial_comm hf k i z]
  exact partial_comm (smooth_partial hf k) k i y

/-- The rotation fields commute with the Laplacian. -/
lemma lap_rot {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (y : Coord3) :
    lap (rot i j f) y = rot i j (lap f) y := by
  have h : lap (rot i j f) y = _ := lap_sub (smooth_mul_partial hf i j) (smooth_mul_partial hf j i) y
  rw [h, lap_coord_mul (smooth_partial hf j), lap_coord_mul (smooth_partial hf i), lap_partial hf, lap_partial hf,
    partial_comm hf i j, rot]
  ring

/-- `Δ (E f) = E (Δ f) + 2 Δ f`. -/
lemma lap_euler {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (y : Coord3) :
    lap (euler f) y = euler (lap f) y + 2 * lap f y := by
  have h : lap (euler f) y = _ := lap_sum (fun k ↦ smooth_mul_partial hf k k) y
  rw [h]
  simp only [lap_coord_mul (smooth_partial hf _), lap_partial hf, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  rfl

/-- `∂ⱼ (E f) = ∂ⱼ f + E (∂ⱼ f)`. -/
lemma partial_euler {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (y : Coord3) :
    partialCoord j (euler f) y = partialCoord j f y + euler (partialCoord j f) y := by
  have h : partialCoord j (euler f) y = _ := partial_sum (fun k ↦ smooth_mul_partial hf k k) j y
  rw [h]
  simp only [partial_coord_mul (smooth_partial hf _), Finset.sum_add_distrib, partial_comm hf j]
  simp [euler]

/-- `E (yᵢ g) = yᵢ g + yᵢ E g`. -/
lemma euler_coord_mul {g : Coord3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) (y : Coord3) :
    euler (fun z ↦ z i * g z) y = y i * g y + y i * euler g y := by
  simp only [euler, partial_coord_mul hg, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The radial field commutes with the rotation fields. -/
lemma euler_rot {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (y : Coord3) :
    euler (rot i j f) y = rot i j (euler f) y := by
  have h : euler (rot i j f) y =
      euler (fun z ↦ z i * partialCoord j f z) y - euler (fun z ↦ z j * partialCoord i f z) y := by
    simp only [euler, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← partial_sub (smooth_mul_partial hf i j) (smooth_mul_partial hf j i)]
    rfl
  rw [h, euler_coord_mul (smooth_partial hf j), euler_coord_mul (smooth_partial hf i), rot, partial_euler hf,
    partial_euler hf]
  ring

/-! ### Rotation fields are tangential to the spheres -/

/-- The rotation of `y` by the angle `s` in the plane of the coordinates `i`, `j`. -/
def turn (i j : Fin 3) (y : Coord3) (s : ℝ) : Coord3 :=
  y + ((Real.cos s - 1) * y i - Real.sin s * y j) • e i + (Real.sin s * y i + (Real.cos s - 1) * y j) • e j

lemma norm_turn {i j : Fin 3} (hij : i ≠ j) (y : Coord3) (s : ℝ) : ‖turn i j y s‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hs := Real.sin_sq_add_cos_sq s
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, turn, e]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
  first
  | linear_combination (y 0 ^ 2 + y 1 ^ 2) * hs
  | linear_combination (y 0 ^ 2 + y 2 ^ 2) * hs
  | linear_combination (y 1 ^ 2 + y 2 ^ 2) * hs

lemma hasDerivAt_turn (i j : Fin 3) (y : Coord3) :
    HasDerivAt (turn i j y) ((-(y j)) • e i + (y i) • e j) 0 := by
  have hs := Real.hasDerivAt_sin 0
  have hc := (Real.hasDerivAt_cos 0).sub_const 1
  have h1 := (((hc.mul_const (y i)).sub (hs.mul_const (y j))).smul_const (e i)).const_add y
  have h2 := h1.add (((hs.mul_const (y i)).add (hc.mul_const (y j))).smul_const (e j))
  have h3 : (-(y j)) • e i + (y i) • e j = (-Real.sin 0 * y i - Real.cos 0 * y j) • e i +
      (Real.cos 0 * y i + -Real.sin 0 * y j) • e j := by simp
  rw [h3]
  exact h2

/-- If `f` is constant on the sphere through `y`, then `L f = 0` at `y`. -/
lemma rot_eq_zero {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) {y : Coord3}
    (h : ∀ z, ‖z‖ = ‖y‖ → f z = f y) : rot i j f y = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [rot]
  have h0 : turn i j y 0 = y := by simp [turn]
  have h1 : HasFDerivAt f (fderiv ℝ f y) (turn i j y 0) := by rw [h0]; exact (diff hf y).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_turn i j y)
  have h3 : f ∘ turn i j y = fun _ ↦ f y := funext fun s ↦ h _ (norm_turn hij y s)
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) (f y))
  simp only [map_add, map_smul, smul_eq_mul] at h4
  simp only [rot, partialCoord]
  linarith

/-! ### The weak maximum principle -/

lemma hasDerivAt_line {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (y : Coord3) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (y + s • e i)) (partialCoord i f (y + s • e i)) s := by
  have h := ((hasDerivAt_id s).smul_const (e i)).const_add y
  have h2 := (diff hf (y + s • e i)).hasFDerivAt.comp_hasDerivAt s h
  rw [one_smul] at h2
  exact h2

/-- At a local maximum the second derivatives `∂ᵢ ∂ᵢ f` are not positive. -/
lemma second_partial_nonpos {f : Coord3 → ℝ} (hf : ContDiff ℝ ∞ f) {y : Coord3} (hy : IsLocalMax f y)
    (i : Fin 3) : partialCoord i (partialCoord i f) y ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set g : ℝ → ℝ := fun s ↦ f (y + s • e i) with hg
  have hd : deriv g = fun s ↦ partialCoord i f (y + s • e i) := funext fun s ↦ (hasDerivAt_line hf i y s).deriv
  have hdd : deriv (deriv g) 0 = partialCoord i (partialCoord i f) y := by
    rw [hd, (hasDerivAt_line (smooth_partial hf i) i y 0).deriv]
    simp
  have hcont : Continuous fun s : ℝ ↦ y + s • e i := by fun_prop
  have hmax : IsLocalMax g 0 := by
    have ht : Filter.Tendsto (fun s : ℝ ↦ y + s • e i) (nhds 0) (nhds y) := by
      simpa using hcont.tendsto 0
    have := ht.eventually hy
    simpa [IsLocalMax, IsMaxFilter, hg] using this
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hmax.deriv_eq_zero
      (hasDerivAt_line hf i y 0).continuousAt
  have hconst : g =ᶠ[nhds 0] fun _ ↦ g 0 := by
    filter_upwards [hmax, hmin] with s h1 h2 using le_antisymm h1 h2
  have h0 : deriv (deriv g) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith [h0 ▸ hdd]

lemma smooth_normSq : ContDiff ℝ ∞ (fun z : Coord3 ↦ ∑ k, z k * z k) :=
  ContDiff.sum fun k _ ↦ (smooth_coord k).mul (smooth_coord k)

lemma normSq_eq (y : Coord3) : ∑ k, y k * y k = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- `Δ |y|² = 6`. -/
lemma lap_normSq (y : Coord3) : lap (fun z ↦ ∑ k, z k * z k) y = 6 := by
  rw [lap_sum (f := fun k z ↦ z k * z k) fun k ↦ (smooth_coord k).mul (smooth_coord k)]
  have h1 : ∀ k : Fin 3, lap (fun z : Coord3 ↦ z k) y = 0 := by
    intro k
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [show partialCoord l (fun z : Coord3 ↦ z k) = fun _ ↦ if k = l then 1 else 0 from
      funext fun z ↦ partial_coord l k z]
    simp [partialCoord]
  have h2 : ∀ k : Fin 3, lap (fun z : Coord3 ↦ z k * z k) y = 2 := by
    intro k
    rw [lap_coord_mul (smooth_coord k), h1, partial_coord]
    simp
  simp only [h2]
  norm_num

/-- A function that is harmonic in the open ball and zero on the sphere is not positive in the ball: otherwise
`v + δ |y|²` with a small `δ > 0` has an interior maximum, where its Laplacian `6 δ` is not positive. -/
lemma le_zero_of_harmonic {R : ℝ} {v : Coord3 → ℝ} (hv : ContDiff ℝ ∞ v)
    (hlap : ∀ y, ‖y‖ < R → lap v y = 0) (hbd : ∀ y, ‖y‖ = R → v y = 0) {y : Coord3} (hy : ‖y‖ ≤ R) :
    v y ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hR2 : 0 < R ^ 2 + 1 := by positivity
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (R ^ 2 + 1) = v y :=
    ⟨v y / (R ^ 2 + 1), div_pos hpos hR2, div_mul_cancel₀ _ hR2.ne'⟩
  have hq : ContDiff ℝ ∞ (fun z : Coord3 ↦ δ * ∑ k, z k * z k) := contDiff_const.mul smooth_normSq
  have hw : ContDiff ℝ ∞ (fun z ↦ v z + δ * ∑ k, z k * z k) := hv.add hq
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall (0 : Coord3) R).exists_isMaxOn
    ⟨y, by simpa using hy⟩ hw.continuous.continuousOn
  have hmR : ‖m‖ ≤ R := by simpa using hm
  have hge : v y + δ * ‖y‖ ^ 2 ≤ v m + δ * ‖m‖ ^ 2 := by
    have := hmax (show y ∈ Metric.closedBall (0 : Coord3) R by simpa using hy)
    simpa [normSq_eq] using this
  have hnn : 0 ≤ δ * ‖y‖ ^ 2 := by positivity
  rcases hmR.eq_or_lt with heq | hlt
  · rw [hbd m heq, heq] at hge
    nlinarith
  · have hloc : IsLocalMax (fun z ↦ v z + δ * ∑ k, z k * z k) m :=
      hmax.isLocalMax (Metric.closedBall_mem_nhds_of_mem (by simpa using hlt))
    have hle : lap (fun z ↦ v z + δ * ∑ k, z k * z k) m ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ second_partial_nonpos hw hloc k
    rw [lap_add hv hq, hlap m hlt, lap_const_mul smooth_normSq, lap_normSq] at hle
    linarith

/-- A function that is harmonic in the open ball and zero on the sphere is zero in the ball. -/
lemma eq_zero_of_harmonic {R : ℝ} {v : Coord3 → ℝ} (hv : ContDiff ℝ ∞ v)
    (hlap : ∀ y, ‖y‖ < R → lap v y = 0) (hbd : ∀ y, ‖y‖ = R → v y = 0) {y : Coord3} (hy : ‖y‖ ≤ R) :
    v y = 0 := by
  refine le_antisymm (le_zero_of_harmonic hv hlap hbd hy) ?_
  have h0 : ContDiff ℝ ∞ (fun _ : Coord3 ↦ (0 : ℝ)) := contDiff_const
  have h := le_zero_of_harmonic (R := R) (v := fun z ↦ 0 - v z) (h0.sub hv) (fun z hz ↦ by
    rw [lap_sub h0 hv, hlap z hz, lap_zero, sub_zero]) (fun z hz ↦ by rw [hbd z hz, sub_zero]) hy
  linarith

/-! ### The rotation fields annihilate the potential -/

/-- A function with `E u = 0` in the ball is constant on the rays from the centre. -/
lemma eq_center_of_euler {R : ℝ} {u : Coord3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hE : ∀ y, ‖y‖ ≤ R → euler u y = 0) {y : Coord3} (hy : ‖y‖ ≤ R) : u y = u 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ u (s • y)) (fderiv ℝ u (s • y) y) s := by
    intro s
    have h := (hasDerivAt_id s).smul_const y
    have h2 := (diff hu (s • y)).hasFDerivAt.comp_hasDerivAt s h
    rw [one_smul] at h2
    exact h2
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ u (s • y)) (fun s ↦ fderiv ℝ u (s • y) y)
    zero_lt_one (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
  have hsum : ∀ z x : Coord3, fderiv ℝ u z x = ∑ k, x k * partialCoord k u z := by
    intro z x
    have hx : x = ∑ k, x k • e k := by
      ext l
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [partialCoord]
  have hcy : ‖c • y‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
    nlinarith [norm_nonneg y, hc.1, hc.2]
  have h1 := hE _ hcy
  have h2 : euler u (c • y) = c * fderiv ℝ u (c • y) y := by
    rw [hsum, euler, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]
  have h3 : fderiv ℝ u (c • y) y = 0 := by
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc.1.ne'
  rw [h3] at hcs
  simp at hcs
  linarith

lemma ball_mem_nhds {R : ℝ} {y : Coord3} (hy : ‖y‖ < R) : ∀ᶠ z in nhds y, ‖z‖ < R :=
  continuous_norm.continuousAt.eventually_lt continuousAt_const hy

/-- If `f = 0` in the open ball, then `E f = 0` there. -/
lemma euler_eq_zero {f : Coord3 → ℝ} {R : ℝ} (hf : ∀ y, ‖y‖ < R → f y = 0) {y : Coord3} (hy : ‖y‖ < R) :
    euler f y = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h : f =ᶠ[nhds y] fun _ ↦ 0 := (ball_mem_nhds hy).mono fun z hz ↦ hf z hz
  rw [partial_congr h]
  simp [partialCoord]

/-- If `Δ φ` is radial in the open ball and `E φ = 0` on the sphere, then `L φ = 0` in the closed ball. -/
lemma rot_potential {R : ℝ} {φ : Coord3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hrad : ∀ y z, ‖y‖ < R → ‖z‖ = ‖y‖ → lap φ z = lap φ y)
    (hneu : ∀ y, ‖y‖ = R → euler φ y = 0) (i j : Fin 3) {y : Coord3} (hy : ‖y‖ ≤ R) : rot i j φ y = 0 := by
  have hu := smooth_rot hφ i j
  have hharm : ∀ z, ‖z‖ < R → lap (rot i j φ) z = 0 := by
    intro z hz
    rw [lap_rot hφ]
    exact rot_eq_zero (smooth_lap hφ) i j fun x hx ↦ hrad z x hz hx
  have hE : ∀ z, ‖z‖ ≤ R → euler (rot i j φ) z = 0 := by
    intro z hz
    refine eq_zero_of_harmonic (smooth_euler hu) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hz
    · rw [lap_euler hu, hharm x hx, euler_eq_zero hharm hx]
      simp
    · rw [euler_rot hφ]
      exact rot_eq_zero (smooth_euler hφ) i j fun w hw ↦ by rw [hneu w (hw.trans hx), hneu x hx]
  rw [eq_center_of_euler hu hE hy]
  simp [rot]

end Ball

/-- **Theorem 6, spherically symmetric balls.** On the ball of radius `R > 0` in flat space let `θ` be radial and let `φ` be
any solution of the Neumann problem `Δφ = θ - ⟨θ⟩`, `∂_ν φ = 0`. Then the whole gradient of `φ` vanishes on the sphere
`|y| = R`, so `∇^∂ φ = 0` there. -/
theorem theorem_6_ball {R : ℝ} (hR : 0 < R) {θ φ : Coord3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ)
    {t : ℝ → ℝ} (hθr : ∀ y, ‖y‖ ≤ R → θ y = t ‖y‖)
    (hlap : ∀ y, ‖y‖ ≤ R → ∑ i, partialCoord i (partialCoord i φ) y =
      θ y - ⨍ z in Metric.ball (0 : Coord3) R, θ z)
    (hneu : ∀ y, ‖y‖ = R → ∑ i, y i * partialCoord i φ y = 0) :
    ∀ y, ‖y‖ = R → ∀ i, partialCoord i φ y = 0 := by
  intro y hy j
  have hrot : ∀ i, y i * partialCoord j φ y = y j * partialCoord i φ y := by
    intro i
    refine sub_eq_zero.1 (Ball.rot_potential hφ (fun x z hx hz ↦ ?_) hneu i j hy.le)
    have h1 : Ball.lap φ x = _ := hlap x hx.le
    have h2 : Ball.lap φ z = _ := hlap z (hz.trans_lt hx).le
    rw [h1, h2, hθr x hx.le, hθr z (hz.trans_lt hx).le, hz]
  have h : ‖y‖ ^ 2 * partialCoord j φ y = 0 := by
    rw [← Ball.normSq_eq, Finset.sum_mul]
    calc ∑ i, y i * y i * partialCoord j φ y = ∑ i, y j * (y i * partialCoord i φ y) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, hrot i]; ring
      _ = 0 := by rw [← Finset.mul_sum, hneu y hy, mul_zero]
  have hy0 : ‖y‖ ^ 2 ≠ 0 := by rw [hy]; positivity
  exact (mul_eq_zero.1 h).resolve_left hy0

end CosmicBackreaction

end
