/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Conformal rescaling of Riemannian metrics

Multiplying a `C^n` Riemannian metric `g` on a vector bundle by a positive `C^n` function `f` on
the base gives another `C^n` Riemannian metric `f • g`, conformal to `g`. Many model metrics are
written this way: the upper half-space model of hyperbolic space is the Euclidean metric divided by
the square of the height, and the Poincaré ball model is the Euclidean metric multiplied by
`4 / (1 - ‖x‖²)²`.

Rescaling is an action of the multiplicative group of positive `C^n` functions: rescaling by `1`
does nothing, rescaling by `f` and then by `h` is rescaling by `h f`, and rescaling by `f⁻¹`
undoes rescaling by `f`. The *conformal class* `[g]` of `g` is the orbit of `g` under this action.
Conformality is therefore an equivalence relation, and two metrics have the same conformal class
exactly when they are conformal. On a bundle with nonzero fibres the conformal factor of a metric
in `[g]` is unique.

For every real `p ≠ 0`, the metrics in `[g]` are also exactly the metrics `u ^ p g` with `u` a
positive `C^n` function, and `u` is again unique on nonzero fibres; multiplying `u` by a constant
`c > 0` multiplies the metric by the constant `c ^ p`. On a manifold of dimension `N > 2` the
exponent `p = 4 / (N - 2)` gives the parametrization of a conformal class used in the Yamabe
problem, in which, classically, the scalar curvature of `u ^ p g` is expressed through the
conformal Laplacian of `g` applied to `u`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.rescale`: the rescaled metric `f • g`.
* `Bundle.ContMDiffRiemannianMetric.conformalClass`: the conformal class `[g]`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.rescale_one`,
  `Bundle.ContMDiffRiemannianMetric.rescale_rescale`,
  `Bundle.ContMDiffRiemannianMetric.rescale_inv_rescale`: the action laws of rescaling.
* `Bundle.ContMDiffRiemannianMetric.rescale_inj`: uniqueness of the conformal factor.
* `Bundle.ContMDiffRiemannianMetric.mem_conformalClass_comm`,
  `Bundle.ContMDiffRiemannianMetric.mem_conformalClass_trans`,
  `Bundle.ContMDiffRiemannianMetric.conformalClass_eq_conformalClass_iff`: conformality is an
  equivalence relation whose classes are the conformal classes.
* `Bundle.ContMDiffRiemannianMetric.mem_conformalClass_iff_exists_rpow`,
  `Bundle.ContMDiffRiemannianMetric.mem_conformalClass_iff_existsUnique_rpow`,
  `Bundle.ContMDiffRiemannianMetric.rescale_rpow_inj`,
  `Bundle.ContMDiffRiemannianMetric.rescale_const_mul_rpow`: the parametrization of `[g]` by real
  powers of positive functions, and its redundancy under constant factors.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (conformal metrics) and Chapter 3 (the models of hyperbolic space).
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Section 2.
-/

public section

open Bundle Bornology
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The Riemannian metric `f • g` obtained by multiplying a `C^n` Riemannian metric `g` by a
positive `C^n` function `f` on the base. -/
def rescale (g : ContMDiffRiemannianMetric IB n F E) (f : B → ℝ)
    (hf : ContMDiff IB 𝓘(ℝ) n f) (hf_pos : ∀ b, 0 < f b) :
    ContMDiffRiemannianMetric IB n F E where
  inner b := f b • g.inner b
  symm b v w := by
    simp only [smul_apply, g.symm b v w]
  pos b v hv := by
    simpa only [smul_apply, smul_eq_mul] using
      mul_pos (hf_pos b) (g.pos b v hv)
  isVonNBounded b := by
    -- The unit ball of `f b • g` is the unit ball of `g` scaled by `(√(f b))⁻¹`.
    set c := Real.sqrt (f b)
    have hc : 0 < c := Real.sqrt_pos.mpr (hf_pos b)
    refine ((g.isVonNBounded b).image (c⁻¹ • ContinuousLinearMap.id ℝ (E b))).subset ?_
    intro v hv
    refine ⟨c • v, ?_, by simp [smul_smul, mul_inv_cancel₀ hc.ne']⟩
    simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul, map_smul] at hv ⊢
    calc c * (c * g.inner b v v) = f b * g.inner b v v := by
          rw [← mul_assoc, Real.mul_self_sqrt (hf_pos b).le]
      _ < 1 := hv
  contMDiff := hf.smul_section g.contMDiff

/-- The rescaled metric `f • g` is `f b` times `g` on the fibre over `b`. -/
@[simp]
theorem rescale_inner (g : ContMDiffRiemannianMetric IB n F E) (f : B → ℝ)
    (hf : ContMDiff IB 𝓘(ℝ) n f) (hf_pos : ∀ b, 0 < f b) (b : B) (v w : E b) :
    (g.rescale f hf hf_pos).inner b v w = f b * g.inner b v w :=
  (rfl)

variable (g : ContMDiffRiemannianMetric IB n F E)
  {f : B → ℝ} {hf : ContMDiff IB 𝓘(ℝ) n f} {hf_pos : ∀ b, 0 < f b}

/-! ### The conformal class -/

variable {g} {g' : ContMDiffRiemannianMetric IB n F E}

end Bundle.ContMDiffRiemannianMetric
