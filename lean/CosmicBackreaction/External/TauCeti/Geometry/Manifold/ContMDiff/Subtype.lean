/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.ContMDiff.Subtype. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Smoothness of maps into an open submanifold

A map into an open submanifold `U ⊆ M` is `C^n` exactly when its composition with the inclusion
`U → M` is `C^n`: the charts of `U` are restrictions of the charts of `M`, so smoothness is
insensitive to whether the codomain is read in the submanifold or in the ambient manifold.

Mathlib records this through `ContMDiffWithinAt.subtypeVal_comp_iff` within a set and through
`ContMDiffAt.subtypeVal_comp_iff` at a point, both at regularity `∞`. Since smoothness into a
manifold is a local invariant property at *every* regularity, the same characterizations hold for
arbitrary `n`; this file supplies them. In a convex open subset of a normed real space, these
characterizations show that the clamped affine segment is `C^n` on `[0, 1]` at every regularity.
In the other direction, a map out of an open submanifold that is `C^n` at a point stays `C^n`
there after extension to the whole manifold, as for Mathlib's `ContMDiff.extend_one`. For the same
reason a chart of the maximal atlas of `U`, extended along the inclusion, is a chart of the maximal
atlas of `M`, so data given in every chart of `M`, such as a density, can be read in the charts of
`U`.

## Main results

* `TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff`, `TauCeti.ContMDiffAt.subtypeVal_comp_iff`,
  `TauCeti.ContMDiffOn.subtypeVal_comp_iff`, and `TauCeti.ContMDiff.subtypeVal_comp_iff`: a map
  into an open submanifold is `C^n` (within a set, at a point, on a set, globally) iff its
  composition with the inclusion is.
* `ContMDiff.restrictPreimage`: the restriction `f⁻¹(U) → U` of a `C^n` map to the preimage
  of an open subset is `C^n`.
* `ContMDiffAt.extend_subtypeVal`, `TauCeti.contMDiffAt_extend_subtypeVal_iff`,
  `ContDiffOn.contMDiff_comp_subtypeVal`, and `ContMDiff.exists_contDiffOn_extend`: an extension
  to `M` of a map on an open submanifold is `C^n` at a point of the submanifold exactly when the
  map is, a `ContDiffOn` map on an open subset of a normed space restricts to a `ContMDiff` map
  on the submanifold, and conversely a `ContMDiff` map on an open subset of a normed space has
  an ambient representative `ContDiffOn` on that subset.
* `ContMDiff.extend_one_of_mulTSupport_subset`, `ContMDiff.extend_zero_of_tsupport_subset`,
  `ContMDiff.extend_prodMap_subtypeVal_one`, and `ContMDiff.extend_prodMap_subtypeVal_zero`: global
  `C^n` extension by `1` (or `0`) of a `C^n` map on an open submanifold whose topological support
  lies in the submanifold, and of a `C^n` family `U × N → M'` trivial outside a closed subset of
  `U` in the first factor.
* `OpenPartialHomeomorph.liftOpenEmbedding_mem_maximalAtlas`: a chart of the maximal `C^n` atlas
  of an open submanifold `U ⊆ M`, extended along the inclusion, lies in the maximal `C^n` atlas of
  `M`.
* `TopologicalSpace.Opens.contMDiffAt_retraction`: the retraction of `M` onto an open subset `U`,
  the identity on `U` and constant off `U`, is `C^n` near every point of `U`.
* `TopologicalSpace.Opens.contMDiffOn_convexSegment`: the affine segment in a convex open subset
  of a normed real space is smooth on `[0, 1]` at every regularity.

## References

* Used to lift ambient curves (e.g. straight segments) to `C¹` curves in open submanifolds;
  see `TauCeti.Geometry.Manifold.Riemannian.Convex`.
-/

public section

open ChartedSpace Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω}

/-- A map into an open submanifold is `C^n` within a set at a point iff its composition with the
inclusion is, at every regularity: smoothness is a local invariant property and the charts agree. -/
@[simp]
theorem ContMDiffWithinAt.subtypeVal_comp_iff (U : Opens M') (f : M → U) (s : Set M)
    (x : M) :
    ContMDiffWithinAt I I' n (Subtype.val ∘ f) s x ↔ ContMDiffWithinAt I I' n f s x :=
  liftPropWithinAt_subtypeVal_comp_iff ..

/-- A map into an open submanifold is `C^n` iff its composition with the inclusion is, at every
regularity. -/
@[simp]
theorem ContMDiff.subtypeVal_comp_iff (U : Opens M') (f : M → U) :
    ContMDiff I I' n (Subtype.val ∘ f) ↔ ContMDiff I I' n f :=
  ⟨fun h _ => (ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ _).mp (h _),
   fun h _ => (ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ _).mpr (h _)⟩

end TauCeti


