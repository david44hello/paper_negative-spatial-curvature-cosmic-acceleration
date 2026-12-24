/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The second covariant derivative of a section

Let `∇` be a smooth connection on a vector bundle `V` and `∇ᵀ` a connection on the tangent
bundle. The second covariant derivative of a smooth section `σ` of `V` is the tensor

`∇²σ(X, Y) = ∇_X (∇_Y σ) - ∇_{∇ᵀ_X Y} σ`.

It is linear over functions in both `X` and `Y`, so at each point it is a bilinear map from pairs
of tangent vectors to the fibre. This file constructs it with globally smooth extensions of the
tangent vectors and the tensoriality criterion `TauCeti.Manifold.eq_of_contMDiff_tensorial`.
The Ricci identity, which expresses the antisymmetric part of `∇²σ` through curvature and
torsion, is `CovariantDerivative.secondCovariantDerivative_sub_swap`, in the curvature module
`Curvature/SecondCovariantDerivative.lean`.

## Main definitions and results

* `CovariantDerivative.secondCovariantDerivative`: the second covariant derivative `∇²σ` at a
  point, as a bilinear map. It is zero when `σ` is not smooth.
* `CovariantDerivative.secondCovariantDerivative_apply`: its value on a smooth vector field in
  the second slot, `∇²σ(u, Y) = ∇_u (∇_Y σ) - ∇_{∇ᵀ_u Y} σ`.
* `CovariantDerivative.eq_secondCovariantDerivative_iff`: this value characterizes `∇²σ`.
* `CovariantDerivative.covariantDerivative_covariantDerivative_smul_section`: the Leibniz rule for
  the iterated covariant derivative of a function multiple of a section, for a `C^k` connection
  with `1 ≤ k`.
* `CovariantDerivative.secondCovariantDerivative_smul_apply`: the Leibniz rule for the second
  covariant derivative of a function multiple of a section.
* `CovariantDerivative.secondCovariantDerivative_smul_smul_sub`: the double commutator of `∇²` with
  multiplication by two functions `f`, `g` is `(df ⊗ dg + dg ⊗ df) σ`, independently of the
  connections.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 4 (the total covariant derivative and the second covariant derivative).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

section Leibniz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- **Second covariant derivative of a function multiple.** For a `C^k` connection with `1 ≤ k`,
a vector field `X`, a `C^k` vector field `Y`, a `C^(k + 1)` function `f` and a `C^(k + 1)` section
`σ`,
`∇_X ∇_Y (f σ) = f ∇_X ∇_Y σ + (X f) ∇_Y σ + (Y f) ∇_X σ + (X (Y f)) σ`. -/
theorem covariantDerivative_covariantDerivative_smul_section {k : ℕ∞ω} (hk : 1 ≤ k)
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov k]
    {f : M → 𝕜} {X Y : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hf : ContMDiff I 𝓘(𝕜) (k + 1) f) (hY : CMDiff k (T% Y)) (hσ : CMDiff (k + 1) (T% σ))
    (x : M) :
    cov (fun y ↦ cov (f • σ) y (Y y)) x (X x) =
      f x • cov (fun y ↦ cov σ y (Y y)) x (X x) + d% f x (X x) • cov σ x (Y x) +
        (d% f x (Y x) • cov σ x (X x) + d% (fun y ↦ d% f y (Y y)) x (X x) • σ x) := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hk1 : k + 1 ≠ 0 := (zero_lt_one.trans_le (hk.trans le_self_add)).ne'
  have hfd : MDiff f := hf.mdifferentiable hk1
  have hσd : MDiff (T% σ) := hσ.mdifferentiable hk1
  have hYσ := cov.contMDiff_apply hY hσ
  have hYσd : MDiff (T% (fun y ↦ cov σ y (Y y))) := hYσ.mdifferentiable hk0
  have hgY : ContMDiff I 𝓘(𝕜) k fun y ↦ d% f y (Y y) :=
    (_root_.ContMDiff.contMDiff_mvfderiv_apply hf le_rfl).comp hY
  have hgYd : MDiff fun y ↦ d% f y (Y y) := hgY.mdifferentiable hk0
  have hfYσd : MDiff (T% (f • fun y ↦ cov σ y (Y y))) :=
    ((hf.of_le (le_self_add)).smul_section hYσ).mdifferentiable hk0
  have hgYσd : MDiff (T% ((fun y ↦ d% f y (Y y)) • σ)) :=
    (hgY.smul_section (hσ.of_le le_self_add)).mdifferentiable hk0
  rw [covariantDerivative_smul_section_vectorField cov hfd hσd,
    cov.isCovariantDerivativeOnUniv.add (hfYσd x) (hgYσd x),
    cov.isCovariantDerivativeOnUniv.leibniz (hYσd x) (hfd x),
    cov.isCovariantDerivativeOnUniv.leibniz (hσd x) (hgYd x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]

end Leibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {σ : Π y : M, V y}

variable [FiniteDimensional ℝ E] [T2Space M]

end CovariantDerivative
