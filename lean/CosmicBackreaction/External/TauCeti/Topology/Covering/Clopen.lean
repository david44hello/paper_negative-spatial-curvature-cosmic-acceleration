/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Topology.Covering.Clopen. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Covering maps and clopen sets

A covering map `p : E → ↥s` onto a subspace of `X` is also a covering map `E → X` as soon as `s`
is clopen: over a point of `s` an evenly covered neighbourhood in `↥s` is one in `X` because `s`
is open, and over a point outside `s` the open set `sᶜ` has empty preimage, which
`IsEvenlyCovered.of_preimage_eq_empty` accepts as an evenly covered neighbourhood with empty
fibre.

Openness alone is not enough: for `s` open but not closed, a point of `frontier s` has every
neighbourhood meeting `s`, so no neighbourhood of it is evenly covered by a surjection onto `s`.
Mathlib's `IsCoveringMap` allows empty fibres, which is exactly what makes the clopen statement
work without assuming `p` surjective or `s = X`. In particular the inclusion of a clopen subset is
a covering map, so a covering map with finite fibres restricts to a covering map on every clopen
subset of its domain. Over a locally connected base the finite-fibre assumption is unnecessary.
This applies to connected components of a locally connected total space. Likewise a
covering map into one summand of a disjoint union is a covering map into the union, with empty
fibres over the other summand.

The number of points in a fibre of a covering map is locally constant: an evenly covered
neighbourhood identifies the fibres over all of its points. So for any type `α`, the set of points
whose fibre is in bijection with `α` is clopen.

## Main declarations

* `IsCoveringMap.subtypeVal_comp`: the composite of a covering map onto a clopen
  subspace with the subspace inclusion is a covering map.
* `IsCoveringMap.domRestrict_of_isClopen`: the restriction of a covering map with finite fibres to a
  clopen subset of its domain is a covering map.
* `IsCoveringMap.domRestrict_of_isClopen_of_locallyConnectedSpace`: over a locally connected
  base a covering map restricts to every clopen subset, with no finiteness assumption.
* `IsCoveringMap.sumInl_comp`, `IsCoveringMap.sumInr_comp`: a covering map into one summand of a
  disjoint union is a covering map into the union.
* `IsCoveringMap.isClopen_setOf_nonempty_fiber_equiv`: the points whose fibre is in bijection
  with a given type form a clopen set.
* `IsCoveringMap.nonempty_fiber_equiv`: over a preconnected base all fibres are in bijection, and
  `IsCoveringMap.surjective`: a covering map from a nonempty space onto a preconnected space is
  surjective.
-/

public section

open Set Topology

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {s : Set X}

/-- **The number of points in a fibre of a covering map is locally constant.** Over an evenly
covered neighbourhood all fibres are in bijection, so both the points whose fibre is in bijection
with `α` and the points whose fibre is not are open. -/
theorem isClopen_setOf_nonempty_fiber_equiv {p : E → X} (hp : IsCoveringMap p)
    (α : Type*) : IsClopen {x : X | Nonempty (p ⁻¹' {x} ≃ α)} := by
  have key : ∀ y : X, ∃ U : Set X, y ∈ U ∧ IsOpen U ∧
      ∀ z ∈ U, Nonempty (p ⁻¹' {z} ≃ p ⁻¹' {y}) := by
    intro y
    obtain ⟨hd, U, hyU, hU, hfU, H, hH⟩ := hp y
    exact ⟨U, hyU, hU, fun z hz =>
      ⟨(IsEvenlyCovered.fiberHomeomorph ⟨hd, U, hz, hU, hfU, H, hH⟩).toEquiv.symm⟩⟩
  refine ⟨?_, isOpen_iff_forall_mem_open.2 fun y ⟨ν⟩ => ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
    obtain ⟨U, hyU, hU, hUy⟩ := key y
    exact ⟨U, fun z hz ⟨ν⟩ => hy ⟨(hUy z hz).some.symm.trans ν⟩, hU, hyU⟩
  · obtain ⟨U, hyU, hU, hUy⟩ := key y
    exact ⟨U, fun z hz => ⟨(hUy z hz).some.trans ν⟩, hU, hyU⟩

/-- **Over a preconnected base, all fibres of a covering map are in bijection.** The points whose
fibre is in bijection with the fibre over `y` form a clopen set containing `y`, hence everything. -/
theorem nonempty_fiber_equiv [PreconnectedSpace X] {p : E → X}
    (hp : IsCoveringMap p) (x y : X) : Nonempty (p ⁻¹' {x} ≃ p ⁻¹' {y}) :=
  (hp.isClopen_setOf_nonempty_fiber_equiv (p ⁻¹' {y})).connectedComponent_subset
    (x := y) ⟨Equiv.refl _⟩
    (by simp only [PreconnectedSpace.connectedComponent_eq_univ, Set.mem_univ])

/-- **A covering map from a nonempty space onto a preconnected space is surjective:** every fibre
is in bijection with the fibre through a given point. -/
theorem surjective [PreconnectedSpace X] [Nonempty E] {p : E → X}
    (hp : IsCoveringMap p) : Function.Surjective p := fun x => by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨ν⟩ := hp.nonempty_fiber_equiv x (p e)
  exact ⟨(ν.symm ⟨e, rfl⟩).val, (ν.symm ⟨e, rfl⟩).property⟩

end IsCoveringMap
