/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.Scalar. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Smooth scalar rescaling of vector bundles

Multiplying a vector in a bundle by a smooth scalar preserves smoothness even when its base
point varies. A nowhere-zero scalar function on the base therefore defines a diffeomorphism
of the total space, with inverse given by reciprocal multiplication. This construction fixes
the zero section and preserves the projection, without a choice of global trivialization.
More generally, over a `𝕜`-charted base, scalar multiplication by `𝕜'`-valued maps along a normed
field extension `𝕜 ⊆ 𝕜'` preserves `C^n` regularity and equips `C^n` sections with compatible
`Module 𝕜'` and `IsScalarTower 𝕜 𝕜'` instances (`ContMDiffSection.instModuleOfNormedAlgebra`);
multiplication by a differentiable `𝕜'`-valued map preserves differentiability
(`MDifferentiableAt.smul_totalSpace`), in particular multiplication by a constant of `𝕜'`
preserves differentiability of sections (`MDifferentiableAt.const_smul_section`); and multiplying
the trivial line bundle by a `C^n` section `s`, `r ↦ r • s x`, is a `C^n` bundle map
(`ContMDiffSection.contMDiff_toSpanSingleton_totalSpace`).

For normal bundles, positive rescaling converts unit-radius fibre coordinates to a radius
varying over the submanifold. It is the rescaling step in the variable-radius tubular
neighbourhood construction of J. M. Lee, *Introduction to Smooth Manifolds*, second edition,
Theorem 6.24.
-/

public section

open Bundle Filter Topology
open scoped Bundle Manifold ContDiff

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜' (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜' F V] {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Multiplying a bundle-valued map by a scalar-valued map preserves `C^n` regularity within
a set at a point. The base point of the bundle-valued map may vary. -/
theorem ContMDiffWithinAt.smul_totalSpace {a : M → 𝕜'} {g : M → TotalSpace F V}
    {s : Set M} {x : M} (ha : ContMDiffWithinAt J 𝓘(𝕜, 𝕜') n a s x)
    (hg : ContMDiffWithinAt J (I.prod 𝓘(𝕜, F)) n g s x) :
    ContMDiffWithinAt J (I.prod 𝓘(𝕜, F)) n
      (fun y => (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) s x := by
  obtain ⟨hb, hv⟩ := Bundle.contMDiffWithinAt_totalSpace.mp hg
  refine Bundle.contMDiffWithinAt_totalSpace.mpr ⟨hb, ?_⟩
  let e := trivializationAt F V (g x).proj
  have he : ∀ᶠ y in 𝓝[s] x, (g y).proj ∈ e.baseSet :=
    hb.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (g x).proj))
  refine (contDiff_smul.comp_contMDiffWithinAt (ha.prodMk_space hv)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he] with y hy
    exact (e.linear 𝕜' hy).map_smul (a y) (g y).snd
  · exact (e.linear 𝕜' (mem_baseSet_trivializationAt F V (g x).proj)).map_smul
      (a x) (g x).snd

/-- Multiplying a bundle-valued map by a scalar-valued map preserves `C^n` regularity at
a point, with the base point of the vector allowed to vary. -/
theorem ContMDiffAt.smul_totalSpace {a : M → 𝕜'} {g : M → TotalSpace F V} {x : M}
    (ha : ContMDiffAt J 𝓘(𝕜, 𝕜') n a x)
    (hg : ContMDiffAt J (I.prod 𝓘(𝕜, F)) n g x) :
    ContMDiffAt J (I.prod 𝓘(𝕜, F)) n
      (fun y => (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) x :=
  contMDiffWithinAt_univ.mp (ha.contMDiffWithinAt.smul_totalSpace hg.contMDiffWithinAt)

/-- Multiplying a bundle-valued map by a scalar-valued map preserves `C^n` regularity
on a set. -/
theorem ContMDiffOn.smul_totalSpace {a : M → 𝕜'} {g : M → TotalSpace F V} {s : Set M}
    (ha : ContMDiffOn J 𝓘(𝕜, 𝕜') n a s) (hg : ContMDiffOn J (I.prod 𝓘(𝕜, F)) n g s) :
    ContMDiffOn J (I.prod 𝓘(𝕜, F)) n
      (fun y => (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) s :=
  fun x hx => (ha x hx).smul_totalSpace (hg x hx)

/-- Multiplying a bundle-valued map by a scalar-valued map preserves `C^n` regularity. -/
theorem ContMDiff.smul_totalSpace {a : M → 𝕜'} {g : M → TotalSpace F V}
    (ha : ContMDiff J 𝓘(𝕜, 𝕜') n a) (hg : ContMDiff J (I.prod 𝓘(𝕜, F)) n g) :
    ContMDiff J (I.prod 𝓘(𝕜, F)) n
      (fun y => (⟨(g y).proj, a y • (g y).snd⟩ : TotalSpace F V)) :=
  fun x => (ha x).smul_totalSpace (hg x)


