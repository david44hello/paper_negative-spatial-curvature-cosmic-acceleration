/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# `C^n` bilinear fields

Pairing two `C^n` sections with a `C^n` bilinear field gives a `C^n` function
(`ContMDiffWithinAt.clm_bundle_apply₂_trivial` and its variant on a set). Interchanging the two
inputs of a `C^n` family of bilinear bundle maps, over any base map and within a set, preserves
its regularity (`ContMDiffWithinAt.clm_bundle_flip`, with the variants `ContMDiffAt.clm_bundle_flip`
and `ContMDiff.clm_bundle_flip`); this permits contraction of a smooth tensor
in any input slot. Precomposing both inputs of a `C^n` bilinear field with a `C^n` field of
continuous linear maps gives a `C^n` bilinear field (`ContMDiff.bilinearComp_bundle`).

In particular the transpose of a `C^n` bilinear field is `C^n`. When two is nonzero in the
scalar field, averaging a field with its transpose defines a linear projection onto the symmetric
`C^n` sections. Over the reals this provides a linear ambient space for `C^n` Riemannian metrics,
without choosing an inner product on the original bundle fibres.

The construction uses Mathlib's `ContMDiffSection` of the iterated hom bundle. In bundle
coordinates transposition is the fixed continuous linear isometry
`ContinuousLinearMap.flipₗᵢ`; in particular preservation of regularity is valid in boundary
charts as well.
The pairing, flip and composition constructions need no compactness or finite-dimensionality.
The fibres are topological vector spaces isomorphic to the normed model fibre and need not carry
chosen norms.

Conversely, when the model fibre is finite-dimensional, a field of bilinear maps is `C^n` as soon
as it pairs `C^n` sections to `C^n` functions
(`TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂`); this builds a `C^n` bilinear section
from a fibrewise formula.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

section BaseMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : ℕ∞ω} {b : M → B} {s : Set M} {x : M}

/-- Pairing two `C^n` sections with a `C^n` bilinear field, over a base map `b`, gives a `C^n`
function, within a set at a point. -/
theorem ContMDiffWithinAt.clm_bundle_apply₂_trivial
    {β : ∀ x : M, V₁ (b x) →L[𝕜] V₂ (b x) →L[𝕜] G} {U : ∀ x : M, V₁ (b x)}
    {W : ∀ x : M, V₂ (b x)}
    (hβ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] G)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] G)
        (E := fun z ↦ V₁ z →L[𝕜] V₂ z →L[𝕜] G) (b y) (β y)) s x)
    (hU : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ (b y) (U y)) s x)
    (hW : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ (b y) (W y)) s x) :
    ContMDiffWithinAt IM 𝓘(𝕜, G) n (fun y ↦ β y (U y) (W y)) s x :=
  (contMDiffWithinAt_totalSpace.mp (hβ.clm_bundle_apply₂ (F₃ := G)
    (E₃ := Bundle.Trivial B G) hU hW)).2

/-- Pairing two `C^n` sections with a `C^n` bilinear field, over a base map `b`, gives a `C^n`
function on a set. -/
theorem ContMDiffOn.clm_bundle_apply₂_trivial
    {β : ∀ x : M, V₁ (b x) →L[𝕜] V₂ (b x) →L[𝕜] G} {U : ∀ x : M, V₁ (b x)}
    {W : ∀ x : M, V₂ (b x)}
    (hβ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] G)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] G)
        (E := fun z ↦ V₁ z →L[𝕜] V₂ z →L[𝕜] G) (b y) (β y)) s)
    (hU : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ (b y) (U y)) s)
    (hW : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ (b y) (W y)) s) :
    ContMDiffOn IM 𝓘(𝕜, G) n (fun y ↦ β y (U y) (W y)) s :=
  fun y hy ↦ (hβ y hy).clm_bundle_apply₂_trivial (hU y hy) (hW y hy)

end BaseMap

