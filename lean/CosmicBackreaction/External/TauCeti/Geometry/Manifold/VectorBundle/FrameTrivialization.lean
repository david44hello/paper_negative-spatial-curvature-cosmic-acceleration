/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Trivializations from local frames, and trivial line bundles

Let `V → B` be a `C^n` vector bundle whose model fibre `F` has a finite basis `b`. A `C^n` local
frame `s` of `V` on an open set `U` (in the sense of Mathlib's `IsLocalFrameOn`) determines a
linear trivialization over `U`: a vector `v ∈ V x` is sent to the vector of `F` having the same
coordinates in `b` as `v` has in the frame `s · x`. This file constructs that trivialization and
shows that it belongs to the maximal atlas of trivializations compatible with the `C^n` structure
of `V`. Conversely, for a member `e` of that maximal atlas, the sections `x ↦ e.symm x (b i)` form a
`C^n` local frame on its base set. So `V` admits a compatible trivialization over `U` exactly when
it admits a `C^n` local frame on `U`.

Read in a trivialization `e'` of the bundle's atlas, the frame becomes a family of invertible
operators of `F`, the coordinate change from the frame trivialization to `e'`. Its entries are the
coordinates of the frame sections in `e'`, hence `C^n`, and its inverse is `C^n` because operator
inversion is smooth. This gives both the continuity needed to define the trivialization and its
`C^n` compatibility with the atlas. The same construction for continuous local frames of a family
of subspaces of a topological vector bundle, with the subspace topology, is
`TauCeti.IsSubbundleFrameOn.trivialization`. Mathlib's `Bundle.Trivialization.localFrame`
gives the converse direction for trivializations of the bundle's own atlas.

The same operator detects local frames: `C^n` sections whose values at a point `x` form a basis of
the fibre are, read in the trivialization at `x`, an operator family equal to the identity at `x`.
It stays invertible near `x`, where the sections therefore still form a basis, so they are a `C^n`
local frame on a neighbourhood of `x`.

For a bundle of rank one a single section that vanishes nowhere on `U` is a local frame on `U`.
Hence a line bundle admits a compatible trivialization over `U` exactly when it has a `C^n`
section without zeros on `U`; with `U = univ`, it is trivial exactly when it has a nowhere-zero
`C^n` section. Over the model `𝓘(ℂ, EB)` with `n = ∞`, the maximal atlas consists of the
holomorphic trivializations of a holomorphic vector bundle, and this is the criterion that a
holomorphic line bundle is holomorphically trivial exactly when it has a nowhere-vanishing
holomorphic section.

## Main definitions

* `IsLocalFrameOn.trivialization`: the trivialization over `U` defined by a local frame on an
  open set `U` and a basis of the model fibre.

## Main results

* `IsLocalFrameOn.contMDiffOn_coeff`: a Cᵐ section has Cᵐ coefficients in a Cⁿ frame, for m ≤ n.
* `IsLocalFrameOn.exists_of_linearIndependent`: Cⁿ sections whose values at a point form a basis
  of the fibre form a Cⁿ local frame on a neighbourhood of that point.
* `IsLocalFrameOn.continuousOn_coeff_totalSpace`: the coefficients of a vector in a frame depend
  continuously on the vector, as a point of the total space.
* `IsLocalFrameOn.coeff_sum_smul`: the coefficients of a combination of frame vectors are its
  coefficients.
* `IsLocalFrameOn.trace_eq_sum_coeff`: for any local frame `s`, the trace of a fibre endomorphism
  is the sum of its diagonal coefficients.
* `IsLocalFrameOn.card_eq_finrank`: a frame has as many members as the dimension of the fibre.
* `IsLocalFrameOn.of_linearIndependent_of_card_eq_finrank`: conversely, `C^n` sections which are
  linearly independent at every point of `U` and as many as the dimension of the fibre form a
  `C^n` local frame on `U`.
* `IsLocalFrameOn.trivialization_mem_maximalAtlas`: the trivialization of a `C^n` local frame lies
  in the maximal atlas of `C^n` trivializations.
* `Bundle.Trivialization.isLocalFrameOn_symm_of_mem_maximalAtlas`: a member of the maximal atlas
  carries the basis of the model fibre to a `C^n` local frame on its base set.
* `ContMDiffVectorBundle.exists_trivialization_baseSet_eq_iff_exists_isLocalFrameOn`: a compatible
  trivialization over an open set exists exactly when a `C^n` local frame on it does.
* `IsLocalFrameOn.of_finrank_eq_one`: in a bundle of rank one, a section without zeros is a frame.
* `ContMDiffVectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_ne_zero`: a line bundle
  has a global compatible trivialization exactly when it has a nowhere-zero `C^n` section.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2
  (holomorphic vector bundles, local frames and trivializations).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 10 (local frames and the local trivializations
  associated with them).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {n : ℕ∞ω} {ι : Type*} {U : Set B}

namespace IsLocalFrameOn

variable {s : ι → Π x, V x}

/-! ### Coordinates in a frame -/

/-! ### The frame read in a trivialization -/

variable [CompleteSpace 𝕜]

/-! ### The trivialization -/

/-! ### Frames near a point -/

omit [CompleteSpace 𝕜] in
/-- The coefficient `i` of the frame vector `s j x` is `1` if `j = i` and `0` otherwise. -/
theorem coeff_apply_self [DecidableEq ι] (hs : IsLocalFrameOn IB F n s U) {x : B} (hx : x ∈ U)
    (i j : ι) : hs.coeff i x (s j x) = if j = i then 1 else 0 := by
  rw [hs.coeff_apply_of_mem hx (s j), ← hs.toBasisAt_coe hx, Basis.repr_self, Finsupp.single_apply,
    if_congr eq_comm rfl rfl]

end IsLocalFrameOn

/-! ### Frames from compatible trivializations -/

/-! ### Line bundles -/

variable [VectorBundle 𝕜 F V]


