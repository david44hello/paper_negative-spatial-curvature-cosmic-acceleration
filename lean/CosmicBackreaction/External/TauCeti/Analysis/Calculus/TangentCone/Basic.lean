/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.TangentCone.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Tangent cones of linear subspaces and of curves

Basic facts about Mathlib's tangent cone `tangentConeAt` in topological modules.
The subspace calculation lets flattening charts identify their model subspaces with intrinsic
tangent spaces, while the curve lemma places velocities of invariant flows in the tangent cones
of their invariant sets. Polyhedral cones cut out by independent linear coordinates, and their
faces inside the kernels of the coordinates defining them, determine derivatives, so that corner
charts can test germs on a face. Differentials carry positive tangent cones into positive tangent
cones, which lets chart transitions of a manifold with corners compare the corners of the model.

## Main results

* `TauCeti.isClosed_tangentConeAt`: the tangent cone of any set at any point is closed.
* `Submodule.tangentConeAt_eq`: the tangent cone of a closed subspace at one of its points is the
  subspace itself.
* `TauCeti.uniqueDiffOn_pi_halfSpace`: a coordinate half-space is a set of unique differentiability.
* `ContinuousLinearMap.uniqueDiffOn_halfSpace`: a closed half-space `{a ≤ ℓ}` of a real normed
  space is a set of unique differentiability.
* `TauCeti.uniqueDiffOn_pi_Ici`: a closed coordinate orthant is a set of unique differentiability.
* `TauCeti.uniqueDiffOn_preimage_Ici_of_surjective`: so is its preimage under a surjective
  continuous linear map, and `TauCeti.uniqueDiffOn_ker_setOf_nonneg`: a face of such a cone has
  unique derivatives within the kernel of the coordinates defining the face.
* `TauCeti.uniqueDiffOn_setOfPred_le_im`: a closed half-plane `{z : ℂ | a ≤ z.im}` is a set of
  unique differentiability.
* `IsOpen.uniqueDiffOn_inter_setOf_im_nonneg`: so is its relatively open subset
  `Ω ∩ {z | 0 ≤ z.im}`, for an open `Ω`.
* `TauCeti.uniqueDiffOn_closedBall`: a closed ball of positive radius is a set of unique
  differentiability.
* `TauCeti.mem_tangentConeAt_setOf_im_eq`: a real direction is tangent to a horizontal line in `ℂ`.
* `IsPreconnected.uniqueDiffOn`: a preconnected set of reals containing two distinct points is a
  set of unique differentiability.
* `HasDerivAt.mem_tangentConeAt`: the velocity of a curve lying in a set is tangent to the set.
* `HasFDerivWithinAt.mapsTo_posTangentConeAt`: a differential carries positive tangent cones into
  positive tangent cones.
* `ContinuousLinearEquiv.mem_posTangentConeAt_image_iff`: a continuous linear equivalence carries
  positive tangent cones onto positive tangent cones.
* `Filter.Tendsto.mem_posTangentConeAt_of_tendsto_inv_smul`: limits of positively rescaled points
  of a set lie in its positive tangent cone.
* `Convex.add_sub_mem_posTangentConeAt`: the positive tangent cone of a convex set `s` at `x` is
  stable under adding the directions `y - x` towards points `y ∈ s`.
* `TauCeti.fderiv_apply_eq_self_of_mem_tangentConeAt`: a map fixing a set has derivative the
  identity on the tangent cone of that set.
-/

public section

open Filter Set Topology
open scoped NNReal

variable {𝕜 E : Type*}

variable [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- A preconnected set of reals containing two distinct points has unique derivatives. -/
theorem IsPreconnected.uniqueDiffOn {s : Set ℝ} (hs : IsPreconnected s) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) : UniqueDiffOn ℝ s :=
  uniqueDiffOn_convex hs.convex <| (nonempty_Ioo.2 (min_lt_max.2 hab)).mono <| by
    simpa only [uIcc, interior_Icc] using interior_mono (hs.ordConnected.uIcc_subset ha hb)


