/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Shift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ParametricFDeriv
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Parametric families of functions on a manifold

Let `F : 𝕜 → M → F'` be a one-parameter family of functions from a manifold `M` to a normed space,
jointly smooth on `𝕜 × M`. This file proves the two facts needed to differentiate expressions
built from `F` and its manifold differentials in the parameter:

* the parameter derivative `y ↦ ∂ᵣ F (t, y)` at a fixed parameter `t` loses one derivative of
  joint regularity, and so does the field of velocities of the curves of a two-parameter family
  of points of `M`;
* for a jointly `C²` family, the parameter derivative and the manifold differential commute:
  `∂ₜ (d (F t) x v) = d (∂ₜ F t) x v`.

More generally, for a family `G : P → M → F'` parametrized by a manifold `P` and jointly `C^n`,
the differential `d (G r) x` at a fixed point `x`, as a covector-valued function of the parameter
`r`, loses one derivative of joint regularity. This is the regularity input for mixed second
derivatives of functions on a product of manifolds.

The second fact is the manifold form of the symmetry of mixed partial derivatives. It is read in
the extended chart at `x`, within the range of the model with corners, so it also holds at
boundary points.

## Main results

* `TauCeti.Manifold.contDiffWithinAt_extChartAt_symm_prod_of_contMDiffAt_uncurry`:
  joint smoothness of a family
  in the extended charts of both the parameter and spatial manifolds.
* `TauCeti.Manifold.contDiffAt_extChartAt_family`: a jointly `C^n` family of maps of `M` fixing
  `x` is jointly `C^n` when read in the chart at `x`.
* `TauCeti.Manifold.eventuallyEq_extChartAt_family_of_eq_id`: a family of maps which is the
  identity near `x` at time `t` is, read in the chart at `x`, the identity near the image of `x`.
* `TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry`: the parameter derivative of a
  jointly `C^n` family is `C^m` for `m + 1 ≤ n`.
* `TauCeti.Manifold.contMDiffAt_deriv_fst_of_contMDiffAt`: the partial derivative in the parameter
  of a `C^n` function on `𝕜 × M` is `C^m` for `m + 1 ≤ n`.
* `ContMDiffAt.contMDiffAt_curveVelocity_snd`: for a jointly `C^n` map `f : 𝕜 → 𝕜 → M`, the
  velocities of the curves `f q`, as a map of both parameters to the tangent bundle, are `C^m`
  for `m + 1 ≤ n`. `ContMDiffAt.contMDiffAt_curveVelocity_fst` is the same statement for the
  curves `q ↦ f q r`. `ContMDiffAt.contMDiffAt_curveVelocity_snd_slice` and
  `ContMDiffAt.contMDiffAt_curveVelocity_fst_slice` restrict these fields to a fixed time and
  a fixed first parameter, respectively.
* `ContMDiffAt.contMDiffAt_variationField`: the variation field of a jointly `C^n` family
  is a `C^m` field along its central curve for `m + 1 ≤ n`.
* `TauCeti.Manifold.hasDerivAt_mvfderiv_apply`: the parameter derivative of the differential of a
  jointly `C²` family is the differential of its parameter derivative.
  `TauCeti.Manifold.mvfderiv_deriv_apply_of_mvfderiv_eq` restates it for a family of primitives of
  given one-forms: the parameter derivative is a primitive of the parameter derivative of the forms.
* `TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry`: the differential at a fixed point
  of a jointly `C^n` family parametrized by a manifold is `C^m` in the parameter for `m + 1 ≤ n`.
* `TauCeti.Manifold.contMDiff_mfderiv_apply_one_zero`: the velocity `q ↦ dΓ_q (1, 0)` of a `C^n`
  map `Γ` out of `𝕜 × M` is a `C^m` section along it for `m + 1 ≤ n`.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {F : 𝕜 → M → F'} {t : 𝕜} {x : M} {m n : WithTop ℕ∞}

variable [IsManifold I 1 M]

/-- **Regularity of the velocity field of a two-parameter family.** If `f : 𝕜 → 𝕜 → M` is jointly
`C^n` at `(u, v)`, then the velocities of its curves `f q`, as a map of both parameters to the
tangent bundle, are `C^m` at `(u, v)` for every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd {f : 𝕜 → 𝕜 → M} {u v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I.tangent m
      (fun z : 𝕜 × 𝕜 ↦ TotalSpace.mk' E (f z.1 z.2) (curveVelocity I (f z.1) z.2)) (u, v) := by
  let ι : 𝕜 × 𝕜 → TangentBundle 𝓘(𝕜, 𝕜 × 𝕜) (𝕜 × 𝕜) := fun z ↦ TotalSpace.mk' (𝕜 × 𝕜) z (0, 1)
  have hι : ContMDiff 𝓘(𝕜, 𝕜 × 𝕜) 𝓘(𝕜, 𝕜 × 𝕜).tangent m ι := by
    intro z
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := ((0 : 𝕜), (1 : 𝕜)))).congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [trivializationAt_model_space_apply]
  have htangent := (hf.contMDiffAt_tangentMap (X := ι (u, v)) hmn).comp (u, v) (hι (u, v))
  have hone : (1 : WithTop ℕ∞) ≤ n := le_trans le_add_self hmn
  have hnear : ∀ᶠ z in 𝓝 (u, v), MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le hone)).mono fun z hz ↦
      hz.mdifferentiableAt one_ne_zero
  refine htangent.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with z hz
  simp only [Function.comp_apply, ι, tangentMap, curveVelocity_eq_mfderiv_snd hz]

end TauCeti.Manifold
