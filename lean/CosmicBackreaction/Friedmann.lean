-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Sphere
public import CosmicBackreaction.Defs
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# An example of a dust spacetime: the closed Friedmann universe on a short time interval

The slices are round 3-spheres of radius `a(t)`, with `a(0) = 1`, `a'(0) = 0` and `a'' = -(1 + a'²)/(2a)`. The shear is
zero, `θ = 3a'/a` and `16πG ρ = 6(1 + a'²)/a²`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set Filter Topology

noncomputable section

namespace CosmicBackreaction

namespace Friedmann

/-- The scale factor `a` and its derivative `b`, from the theorem of Picard and Lindelöf. -/
theorem exists_scale : ∃ (a b : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ∀ t ∈ Ioo (-δ) δ, 0 < a t ∧ HasDerivAt a (b t) t ∧
    HasDerivAt b (-(1 + b t ^ 2) / (2 * a t)) t := by
  have hv : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ (z.2, -(1 + z.2 ^ 2) / (2 * z.1))) (1, 0) := by
    refine contDiffAt_snd.prodMk (ContDiffAt.div ?_ ?_ (by norm_num))
    · exact (contDiffAt_const.add (contDiffAt_snd.pow 2)).neg
    · exact contDiffAt_const.mul contDiffAt_fst
  obtain ⟨α, h0, ε, hε, h⟩ := hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hc : ContinuousAt (fun t ↦ (α t).1) 0 :=
    continuous_fst.continuousAt.comp (h 0 (by simp [hε])).continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (α t).1 := hc.eventually (lt_mem_nhds (by simp [h0]))
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.mp hpos
  have h1 := min_le_left ε η
  have h2 := min_le_right ε η
  refine ⟨fun t ↦ (α t).1, fun t ↦ (α t).2, min ε η, lt_min hε hη, fun t ht ↦ ?_⟩
  have hd := h t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hb ?_, ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t hd
  · exact (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t hd

theorem smooth_scale {a b : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hpos : ∀ t ∈ I, 0 < a t)
    (ha : ∀ t ∈ I, HasDerivAt a (b t) t) (hb : ∀ t ∈ I, HasDerivAt b (-(1 + b t ^ 2) / (2 * a t)) t) :
    ContDiffOn ℝ ∞ a I ∧ ContDiffOn ℝ ∞ b I := by
  have h (n : ℕ) : ContDiffOn ℝ n a I ∧ ContDiffOn ℝ n b I := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.2 fun t ht ↦ (ha t ht).continuousAt.continuousWithinAt,
        contDiffOn_zero.2 fun t ht ↦ (hb t ht).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      push_cast
      rw [contDiffOn_succ_iff_deriv_of_isOpen hI, contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨⟨fun t ht ↦ (ha t ht).differentiableAt.differentiableWithinAt, by simp,
        ih.2.congr fun t ht ↦ (ha t ht).deriv⟩,
        fun t ht ↦ (hb t ht).differentiableAt.differentiableWithinAt, by simp,
        ContDiffOn.congr ?_ fun t ht ↦ (hb t ht).deriv⟩
      exact (contDiffOn_const.add (ih.2.pow 2)).neg.div (contDiffOn_const.mul ih.1)
        fun t ht ↦ (mul_pos two_pos (hpos t ht)).ne'
  exact ⟨contDiffOn_infty.2 fun n ↦ (h n).1, contDiffOn_infty.2 fun n ↦ (h n).2⟩

/-- The tensor field zero. -/
def zeroTensor : SymTensor Sphere3 where
  form _ := 0
  symm _ _ _ := rfl
  smooth := Bundle.contMDiff_zeroSection ℝ
    (fun x : Sphere3 ↦ TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ)

theorem comp_zeroTensor (x : Sphere3) (y : Coord3) : zeroTensor.comp x y = 0 := by
  ext i j
  rfl

/-- The round metric of radius `r`. -/
theorem exists_round {r : ℝ} (hr : 0 < r) : ∃ g : Metric3 Sphere3,
    ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      r ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w) :=
  exists_warped (u := fun _ ↦ r) contDiff_const fun _ _ ↦ hr

theorem coeff_round {r : ℝ} {g : Metric3 Sphere3}
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      r ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (p : Sphere3) :
    g.coeff p = fun y ↦ ((r * Sphere.factor y) ^ 2) • (1 : Mat3) :=
  Sphere.coeff_warped (u := fun _ ↦ r) g hg p

theorem scalar_round {r : ℝ} (hr : 0 < r) {g : Metric3 Sphere3}
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      r ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) (p : Sphere3) :
    g.scalarCurvature p = 3 * 2 / r ^ 2 := by
  have hc : g.coeff p (here p) = r ^ 2 • (1 : Mat3) := by
    rw [coeff_round hg, Sphere.here_eq]
    beta_reduce
    rw [Sphere.factor_zero, mul_one]
  refine Sphere.scalar_of_ricci (pow_ne_zero 2 hr.ne') hc fun i j ↦ ?_
  rw [ricci_round hr g hg, hc, Matrix.smul_apply, smul_eq_mul]
  field_simp

end Friedmann

open Friedmann in
/-- **The conditions on a dust spacetime can be met together.** The closed Friedmann universe with dust, on a time
interval around `t = 0`: the slices are round 3-spheres of radius `a(t) > 0`, the shear is zero and the density is
positive. -/
theorem dustSpacetime_friedmann : ∃ D : DustSpacetime Sphere3, (0 : ℝ) ∈ D.I ∧ ∀ t ∈ D.I,
    (∀ p, 0 < D.ρ t p) ∧ (∀ p, (D.σ t).form p = 0) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), (D.γ t).inner p v w =
        a ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w) := by
  obtain ⟨a, b, δ, hδ, h⟩ := exists_scale
  have hI : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  obtain ⟨hsa, hsb⟩ := smooth_scale hI (fun t ht ↦ (h t ht).1) (fun t ht ↦ (h t ht).2.1) fun t ht ↦ (h t ht).2.2
  -- outside of the interval any positive radius will do
  let r : ℝ → ℝ := fun t ↦ if 0 < a t then a t else 1
  have hr (t : ℝ) : 0 < r t := by
    by_cases h0 : 0 < a t <;> simp [r, h0]
  have hra (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : r t = a t := by simp [r, (h t ht).1]
  choose γ hγ using fun t ↦ exists_round (hr t)
  have hne (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : a t ≠ 0 := (h t ht).1.ne'
  have hsq (t : ℝ) (x : Sphere3) : (γ t).normSq zeroTensor.comp x = 0 := by
    simp [Metric3.normSq, Metric3.pairing, comp_zeroTensor]
  have hθ : ContDiffOn ℝ ∞ (fun t ↦ 3 * b t / a t) (Ioo (-δ) δ) := (contDiffOn_const.mul hsb).div hsa hne
  have hρ : ContDiffOn ℝ ∞ (fun t ↦ (6 + 6 * b t ^ 2) / (16 * Real.pi * a t ^ 2)) (Ioo (-δ) δ) :=
    (contDiffOn_const.add (contDiffOn_const.mul (hsb.pow 2))).div (contDiffOn_const.mul (hsa.pow 2))
      fun t ht ↦ mul_ne_zero (by positivity) (pow_ne_zero 2 (hne t ht))
  have hπ := Real.pi_pos
  let D : DustSpacetime Sphere3 :=
    { G := 1
      I := Ioo (-δ) δ
      γ := γ
      θ := fun t _ ↦ 3 * b t / a t
      σ := fun _ ↦ zeroTensor
      ρ := fun t _ ↦ (6 + 6 * b t ^ 2) / (16 * Real.pi * a t ^ 2)
      G_pos := one_pos
      isOpen := hI
      interval := ordConnected_Ioo
      smooth_metric := fun c i j ↦ by
        have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Coord3 ↦ (a p.1 * Sphere.factor p.2) ^ 2 * (1 : Mat3) i j)
            (Ioo (-δ) δ ×ˢ (chartAt Coord3 c).target) :=
          (((hsa.comp contDiffOn_fst fun p hp ↦ hp.1).mul
            (Sphere.contDiff_factor.comp contDiff_snd).contDiffOn).pow 2).mul contDiffOn_const
        refine h1.congr fun p hp ↦ ?_
        rw [coeff_round (hγ p.1), hra p.1 hp.1]
        rfl
      smooth_expansion := hθ.contMDiffOn.comp contMDiffOn_fst fun p hp ↦ hp.1
      smooth_density := hρ.contMDiffOn.comp contMDiffOn_fst fun p hp ↦ hp.1
      metric_evolution := fun t ht x v w ↦ by
        have h1 : HasDerivAt (fun s ↦ a s ^ 2 * inner ℝ (sphereInclusion x v) (sphereInclusion x w))
            (2 * a t * b t * inner ℝ (sphereInclusion x v) (sphereInclusion x w)) t := by
          simpa using ((h t ht).2.1.pow 2).mul_const (inner ℝ (sphereInclusion x v) (sphereInclusion x w))
        refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [hI.mem_nhds ht] with s hs
          rw [hγ, hra s hs]
        · have h2 : (zeroTensor.form x) v w = 0 := rfl
          have h3 := hne t ht
          rw [h2, hγ, hra t ht]
          field_simp
          ring
      traceFree := fun t _ x ↦ by simp [Metric3.trace, comp_zeroTensor]
      hamiltonian := fun t ht x ↦ by
        have h3 := hne t ht
        rw [scalar_round (hr t) (hγ t), hsq, hra t ht]
        field_simp
        ring
      momentum := fun t _ x i ↦ by
        have h1 (j k : Fin 3) : covTensor ((γ t).coeff x) (zeroTensor.comp x) k i j (here x) = 0 := by
          have : zeroTensor.comp x = fun _ ↦ 0 := funext (comp_zeroTensor x)
          simp [covTensor, this, partialCoord]
        have h2 : inChart (fun _ : Sphere3 ↦ 3 * b t / a t) x = fun _ ↦ 3 * b t / a t := rfl
        simp [Metric3.divergence, h1, h2, partialCoord]
      raychaudhuri := fun t ht x ↦ by
        have h3 := hne t ht
        refine (((h t ht).2.2.const_mul 3).div (h t ht).2.1 h3).congr_deriv ?_
        rw [hsq]
        field_simp
        ring }
  refine ⟨D, ⟨by linarith, hδ⟩, fun t ht ↦ ⟨fun p ↦ ?_, fun p ↦ rfl, r t, hr t, hγ t⟩⟩
  have h1 : 0 < a t := (h t ht).1
  change 0 < (6 + 6 * b t ^ 2) / (16 * Real.pi * a t ^ 2)
  positivity

end CosmicBackreaction

end
