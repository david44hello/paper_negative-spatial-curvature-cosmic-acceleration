/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# Smooth Gram–Schmidt in Riemannian vector bundles

Gram–Schmidt preserves the differentiability of a family of sections wherever the input
vectors are linearly independent. These local statements apply without choosing a bundle
trivialization and allow the construction of smooth orthonormal frames from smooth frames.
The orthogonalization and normalization are Mathlib's `InnerProductSpace.gramSchmidt` and
`InnerProductSpace.gramSchmidtNormed`.

The sectionwise induction follows `ContinuousWithinAt.gramSchmidt_bundle` in
`TauCeti.Topology.VectorBundle.GramSchmidt`, which adapts Patrick Massot and Michael Rothgang's
construction in Mathlib PR [#26221](https://github.com/leanprover-community/mathlib4/pull/26221).
Here smooth section operations replace the coordinate calculations of the continuity proof.
In particular, the Gram–Schmidt orthonormal basis `Bundle.Trivialization.orthonormalBasis` of a
compatible local trivialization of a finite-rank Riemannian bundle is smooth over its base set
(`Bundle.Trivialization.contMDiffOn_orthonormalBasis`).

Orthonormalizing the local frame of a bundle trivialization shows that every point of a `C^n`
Riemannian vector bundle with finite-dimensional model fibre has a neighbourhood carrying a `C^n`
orthonormal local frame (`TauCeti.exists_isLocalFrameOn_orthonormal`). Cutting such a frame off by
a bump function gives global `C^n` sections which form an orthonormal basis of every fibre over a
neighbourhood of the point (`TauCeti.exists_nhds_orthonormal_sections`).
-/

public section

open Bundle InnerProductSpace
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [hmetric : IsContMDiffRiemannianBundle I n F V]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {v : ι → Π x : M, V x} {x : M}

attribute [local instance] IsWellOrder.toHasWellFounded

section Along

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] [TopologicalSpace P] [ChartedSpace HP P]
  {IP : ModelWithCorners ℝ EP HP} {b : P → M} {v : ι → ∀ y, V (b y)}
  {s : Set P} {x : P}

/-- Fiberwise Gram–Schmidt preserves `C^n` regularity within a set along an arbitrary base
map. Only the inputs through `j` need to be regular, and those before `j` independent. -/
theorem ContMDiffWithinAt.gramSchmidt_bundle (j : ι)
    (hv : ∀ i ≤ j, ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (v i y)) s x)
    (hli : LinearIndepOn ℝ (fun i ↦ v i x) (Set.Iio j)) :
    ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (gramSchmidt ℝ (fun i ↦ v i y) j)) s x := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hg (i : ι) (hi : i < j) :=
      ih i hi (fun k hk ↦ hv k (hk.trans hi.le)) (hli.mono (Set.Iio_subset_Iio hi.le))
    have hc (i : ι) (hi : i < j) :
        ContMDiffWithinAt IP 𝓘(ℝ) n
          (fun y ↦ inner ℝ (gramSchmidt ℝ (fun k ↦ v k y) i) (v j y) /
            inner ℝ (gramSchmidt ℝ (fun k ↦ v k y) i)
              (gramSchmidt ℝ (fun k ↦ v k y) i)) s x :=
      ((hg i hi).inner_bundle (hv j le_rfl)).div₀ ((hg i hi).inner_bundle (hg i hi))
        (inner_self_ne_zero.mpr (gramSchmidt_ne_zero_coe i
          (hli.mono (Set.Iic_subset_Iio.mpr hi))))
    have hformula : (fun y ↦ gramSchmidt ℝ (fun i ↦ v i y) j) =
        v j - ∑ i ∈ Finset.Iio j,
          (fun y ↦ inner ℝ (gramSchmidt ℝ (fun k ↦ v k y) i) (v j y) /
            inner ℝ (gramSchmidt ℝ (fun k ↦ v k y) i)
              (gramSchmidt ℝ (fun k ↦ v k y) i)) •
            (fun y ↦ gramSchmidt ℝ (fun k ↦ v k y) i) := by
      funext y
      simp only [Pi.sub_apply, Finset.sum_apply, real_inner_self_eq_norm_sq]
      exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (fun i ↦ v i y) j).symm
    have hb := (contMDiffAt_proj V).comp_contMDiffWithinAt x (hv j le_rfl)
    have hs := (hv j le_rfl).sub_sectionAlong
      (ContMDiffWithinAt.sum_sectionAlong (Finset.Iio j) _ hb
        fun i hi ↦ (hc i (Finset.mem_Iio.mp hi)).smul_totalSpace (hg i (Finset.mem_Iio.mp hi)))
    have heq (y : P) := congrArg (TotalSpace.mk' F (b y)) (congrFun hformula y)
    exact hs.congr (fun y _ ↦ by simpa using heq y) (by simpa using heq x)

/-- Fiberwise normalized Gram–Schmidt preserves `C^n` regularity within a set along an
arbitrary base map, assuming regularity and independence only through the requested index. -/
theorem ContMDiffWithinAt.gramSchmidtNormed_bundle (j : ι)
    (hv : ∀ i ≤ j, ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (v i y)) s x)
    (hli : LinearIndepOn ℝ (fun i ↦ v i x) (Set.Iic j)) :
    ContMDiffWithinAt IP (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (gramSchmidtNormed ℝ (fun i ↦ v i y) j)) s x := by
  have hg := ContMDiffWithinAt.gramSchmidt_bundle j hv (hli.mono Set.Iio_subset_Iic_self)
  have hh : ContMDiffWithinAt IP 𝓘(ℝ) n (fun y ↦ inner ℝ (gramSchmidt ℝ (fun i ↦ v i y) j)
      (gramSchmidt ℝ (fun i ↦ v i y) j)) s x := hg.inner_bundle hg
  have hn : ContMDiffWithinAt IP 𝓘(ℝ) n
      (fun y ↦ ‖gramSchmidt ℝ (fun i ↦ v i y) j‖) s x := by
    have hr : ContDiffAt ℝ n Real.sqrt ((fun y : P ↦
        inner ℝ (gramSchmidt ℝ (fun i ↦ v i y) j)
          (gramSchmidt ℝ (fun i ↦ v i y) j)) x) :=
      Real.contDiffAt_sqrt (inner_self_ne_zero.mpr (gramSchmidt_ne_zero_coe j hli))
    simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using
      hr.comp_contMDiffWithinAt (I := IP)
        (f := fun y : P ↦ inner ℝ (gramSchmidt ℝ (fun i ↦ v i y) j)
          (gramSchmidt ℝ (fun i ↦ v i y) j)) hh
  exact (hn.inv₀ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero_coe j hli))).smul_totalSpace hg

/-- Fiberwise normalized Gram–Schmidt preserves regularity on a set along a base map,
using only regularity and independence through `j`. -/
theorem ContMDiffOn.gramSchmidtNormed_bundle (j : ι)
    (hv : ∀ i ≤ j, ContMDiffOn IP (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (v i y)) s)
    (hli : ∀ x ∈ s, LinearIndepOn ℝ (fun i ↦ v i x) (Set.Iic j)) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (gramSchmidtNormed ℝ (fun i ↦ v i y) j)) s :=
  fun x hx ↦ ContMDiffWithinAt.gramSchmidtNormed_bundle j
    (fun i hi ↦ hv i hi x hx) (hli x hx)

end Along

end
