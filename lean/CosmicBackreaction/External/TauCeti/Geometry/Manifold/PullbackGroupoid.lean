/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Shin, The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.PullbackGroupoid. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Pulling back charted-space and groupoid structures along a homeomorphism

Given a charted space `M` modelled on `H` and a homeomorphism `e : N ≃ₜ M`, the space `N`
receives the pulled-back charted-space structure `Homeomorph.pullbackChartedSpace e`, whose
atlas is `{e.transOpenPartialHomeomorph c | c ∈ atlas H M}` and whose chart at `x` is the chart of
`M` at `e x` precomposed with `e`.

The coordinate changes of the pulled-back atlas are *equal* to the coordinate changes of the
original atlas (Mathlib's `Homeomorph.transOpenPartialHomeomorph_symm_trans`): for a global
homeomorphism nothing of the transport survives in the overlaps. Consequently the pulled-back
structure satisfies every structure groupoid that `M` satisfies, with no
`ClosedUnderRestriction` assumption, and `e` itself is a structomorphism. For the `C^n` groupoid
of a model `I` this makes `N` a `C^n` manifold, and `e` a `C^n` diffeomorphism whose underlying map
is `e`.

This complements Mathlib's `Homeomorph.chartedSpace`, which pushes charts forward through local
inverses chosen by the `IsLocalHomeomorph` machinery, and Tau Ceti's
`IsLocalHomeomorph.chartedSpaceComap`, which pulls charts back along local inverses of a local
homeomorphism. Composing with the global homeomorphism instead keeps the charts explicit, and makes
the transport strictly functorial: pulling back along `Homeomorph.refl` returns the original
structure, pulling back along a composite is pulling back twice, and pulling back along `e` and then
along `e.symm` returns the original structure.

The construction does not by itself compare the pulled-back structure with a structure that `N`
already carries. When `N` is a `C^n` manifold and `e` is a `C^n` diffeomorphism, the pulled-back
charts belong to the maximal atlas of `N`, so the two structures are compatible.

## Main definitions

* `Homeomorph.pullbackChartedSpace e`: the charted-space structure on `N` pulled back along
  `e : N ≃ₜ M`.
* `Homeomorph.pullbackStructomorph e G`: `e` as a `G`-structomorphism for the pulled-back
  structure.
* `Homeomorph.pullbackDiffeomorph e I n`: `e` as a `C^n` diffeomorphism for the pulled-back
  structure.

## Main results

* `Homeomorph.pullback_hasGroupoid`: the pulled-back structure satisfies every structure groupoid
  that the original structure satisfies.
* `Homeomorph.pullback_isManifold`: the pulled-back structure of a `C^n` manifold is a `C^n`
  manifold.
* `Homeomorph.pullbackChartedSpace_refl`, `Homeomorph.pullbackChartedSpace_trans` and
  `Homeomorph.pullbackChartedSpace_symm_pullbackChartedSpace`: the identity, composition and
  inverse laws of the transport.
* `Diffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas`: a `C^n` diffeomorphism pulls a chart
  of the maximal `C^m` atlas of its target, for `m ≤ n`, back to a chart of the maximal `C^m` atlas
  of its source.
* `Diffeomorph.atlas_pullbackChartedSpace_subset_maximalAtlas`: the charts pulled back along a
  `C^n` diffeomorphism belong to the maximal atlas of its source.

The definitions and the first lemmas follow the Mathlib pull request
[mathlib4#42847](https://github.com/leanprover-community/mathlib4/pull/42847) by Ryan Shin, which
adds `Mathlib.Geometry.Manifold.PullbackGroupoid`.

## References

* Shoshichi Kobayashi and Katsumi Nomizu, *Foundations of Differential Geometry*, Volume I,
  Chapter I, Section 1, for atlases compatible with a pseudogroup.
-/

public section

open Set ChartedSpace
open scoped Manifold ContDiff

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [cM : ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {P : Type*} [TopologicalSpace P]

namespace Homeomorph

/-- The charted-space structure on `N` pulled back along a homeomorphism `e : N ≃ₜ M`: the atlas
is `{e.transOpenPartialHomeomorph c | c ∈ atlas H M}` and the chart at `x` is the chart of `M` at
`e x` precomposed with `e`. -/
@[expose, instance_reducible]
def pullbackChartedSpace (e : N ≃ₜ M) : ChartedSpace H N where
  atlas := (e.transOpenPartialHomeomorph ·) '' atlas H M
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ (e x), rfl⟩

/-- The pulled-back chart at `x` is the chart of `M` at `e x` precomposed with `e`. -/
@[simp, mfld_simps]
theorem pullbackChartedSpace_chartAt (e : N ≃ₜ M) (x : N) :
    letI := e.pullbackChartedSpace (H := H)
    chartAt H x = e.transOpenPartialHomeomorph (chartAt H (e x)) :=
  (rfl)

/-- The pulled-back structure satisfies every structure groupoid that the original structure
satisfies, since its coordinate changes are coordinate changes of `M`. -/
theorem pullback_hasGroupoid (e : N ≃ₜ M) (G : StructureGroupoid H) [HasGroupoid M G] :
    letI := e.pullbackChartedSpace (H := H)
    HasGroupoid N G := by
  let := e.pullbackChartedSpace (H := H)
  refine ⟨?_⟩
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  rw [transOpenPartialHomeomorph_symm_trans]
  exact StructureGroupoid.compatible _ hc hc'

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)

/-- The structure pulled back from a `C^n` manifold along a homeomorphism is a `C^n` manifold. -/
theorem pullback_isManifold (e : N ≃ₜ M) [manifoldM : IsManifold I n M] :
    letI := e.pullbackChartedSpace (H := H)
    IsManifold I n N :=
  letI := e.pullbackChartedSpace (H := H)
  letI : HasGroupoid M (contDiffGroupoid n I) := manifoldM.toHasGroupoid
  haveI := e.pullback_hasGroupoid (contDiffGroupoid n I)
  { }

/-- A homeomorphism onto a charted space is a `C^n` diffeomorphism for the pulled-back structure:
read in a pulled-back chart and in the corresponding chart of `M`, both it and its inverse are the
identity. -/
def pullbackDiffeomorph (e : N ≃ₜ M) :
    letI := e.pullbackChartedSpace (H := H)
    N ≃ₘ^n⟮I, I⟯ M :=
  letI := e.pullbackChartedSpace (H := H)
  -- In matching charts `e` and `e.symm` read as the identity, since the pulled-back chart at `x`
  -- is the chart of `M` at `e x` precomposed with `e` (`pullbackChartedSpace_chartAt`, a simp
  -- lemma). So both fields reduce to the smoothness of the identity of `M`.
  { e.toEquiv with
    contMDiff_toFun := fun x ↦ by
      have h := contMDiffAt_id (I := I) (n := n) (x := e x)
      rw [contMDiffAt_iff] at h ⊢
      refine ⟨e.continuous.continuousAt, ?_⟩
      convert h.2 using 1 <;> simp [Function.comp_def]
    contMDiff_invFun := fun y ↦ by
      have h := contMDiffAt_id (I := I) (n := n) (x := y)
      rw [contMDiffAt_iff] at h ⊢
      refine ⟨e.symm.continuous.continuousAt, ?_⟩
      convert h.2 using 1
      simp [Function.comp_def] }

/-- The underlying map of the pulled-back diffeomorphism is `e`. -/
@[simp]
theorem coe_pullbackDiffeomorph (e : N ≃ₜ M) :
    letI := e.pullbackChartedSpace (H := H)
    ⇑(e.pullbackDiffeomorph I n) = e :=
  (rfl)

end Manifold

end Homeomorph

