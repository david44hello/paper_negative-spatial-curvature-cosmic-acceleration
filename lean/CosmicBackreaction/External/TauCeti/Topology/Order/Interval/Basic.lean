/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Topology.Order.Interval.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.Rolle

/-!
# Intervals in order topologies

An unordered closed interval is a neighbourhood of each of its points other than its endpoints.
A point of a closed interval at which a property fails, while it holds at both endpoints, is an
interior point; at an interior point, continuity on the closed interval and properties holding on
it hold nearby.
The inclusions `Ioc a b → Icc a b` and `Ioo a b → Ioc a b` are open embeddings when the relevant
open ray is open.
The frontier of a closed or half-open interval avoids every set that misses both endpoints.
In `ℝ`, an interval with endpoints near a point lies in the ball about that point, and the
interval from a point of an order-connected set to a nearby point of that set stays in the ball
about the first point.
Two points of an order-connected set lie in a closed interval inside the set that is a
neighbourhood of the second point within the set, and an order-connected set is a neighbourhood of
every point strictly between two of its points.
Each point of the open interval between two endpoints that avoids a closed set lies in an open
interval `Ioo c d` avoiding that set, with `Icc c d` contained in the original closed interval.
A nonempty compact subset of an open interval lies in the interior of a smaller closed interval.
An open set containing a closed interval contains an open interval around it.
Every closed unbounded order-connected set in a conditionally complete linear order is
a left half-line, a right half-line, or the whole space.

A continuous function on a half-infinite interval, above `v`, tending to `v` at infinity and to `+∞`
at the finite endpoint, has image `Ioi v`.
The image of a half-infinite interval under a continuous strictly monotone map is determined
by its value at the finite endpoint and its limit at infinity.  The endpoint at infinity is omitted
when the limit is finite.
A continuous strictly increasing function on a compact interval has a continuous inverse on
its range, extended to the whole codomain by clamping.
A function continuous on every closed interval `[a, b]` with `b ≥ a` is continuous on `[a, ∞)`.
A path that starts in an open set and leaves it has a first exit time.
A function continuous on `[a, b]` and strictly monotone or antitone on `(a, b)` is so on `[a, b]`.

## Main results

* `ContinuousOn.piecewise_Iic` — paste continuous maps across a closed cut on any set.
* `ContinuousOn.piecewise_Iic_Icc` — the adjacent-interval version, with a conditional join.

* `TauCeti.uIcc_mem_nhds_of_ne` — `uIcc a b` is a neighbourhood of each of its points other than
  `a` and `b`.
* `TauCeti.Icc_eventuallyEq_Ici`, `TauCeti.Icc_eventuallyEq_Iic` — `Icc a b` eventually agrees
  with `Ici a` around any `t < b`, and dually with `Iic b` around any `a < t`.
* `TauCeti.mem_Ioo_of_mem_Icc_of_not` — a point of `[a, b]` at which a property holding at `a`
  and `b` fails lies in `(a, b)`.
* `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc`, `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc` — the
  inclusions `Ioc a b → Icc a b` and `Ioo a b → Ioc a b` are open embeddings when `Ioi a`,
  respectively `Iio b`, is open.
* `ContinuousOn.eventually_continuousAt_and_eventually_of_mem_Ioo` — near a point of `(a, b)`, a
  function continuous on `[a, b]` is continuous and a property holding on `[a, b]` holds.
* `TauCeti.disjoint_frontier_Icc`, `TauCeti.disjoint_frontier_Ioc` — the frontier of `[a, b]` or
  `(a, b]` avoids a set containing neither `a` nor `b`.
* `Real.Icc_subset_ball` — in `ℝ`, an interval whose endpoints lie within `ε` of `x` is
  contained in `ball x ε`.
* `Set.OrdConnected.uIcc_subset_ball_inter` — in `ℝ`, the interval between a point `x` of an
  order-connected set `s` and a point of `ball x ε ∩ s` lies in `ball x ε ∩ s`.
* `Set.OrdConnected.exists_Icc_mem_nhdsWithin` — for points `a` and `b` of an order-connected
  set `I`, a closed interval in `I` contains both and is a neighbourhood of `b` within `I`.
* `Set.OrdConnected.mem_nhds` — an order-connected set is a neighbourhood of every point strictly
  between two of its points.
* `TauCeti.continuousOn_Ici_of_forall_Icc` — continuity on `Ici a` from continuity on `Icc a b`
  for every `b ≥ a`.
* `TauCeti.exists_Icc_subset_uIcc_disjoint` — a point of the open interval between `a` and `b`
  outside a closed set `s` lies in an open interval `Ioo c d` disjoint from `s`, with
  `Icc c d ⊆ [[a, b]]`.
* `IsClosed.exists_Ioo_disjoint_and_lt_iff` — a point outside a closed set `s` lies in an open
  interval `Ioo a b` disjoint from `s` on which every element lies on the same side of every
  element of `s` as `x₀`.
* `TauCeti.exists_Icc_mem_subset_of_mem_nhdsWithin_Icc` — every neighbourhood of `t₀ ∈ [u, v]`
  (`u < v`) within `[u, v]` contains a nondegenerate closed subinterval `[p, q] ⊆ [u, v]` that is
  itself a neighbourhood of `t₀` within `[u, v]`.
* `Filter.Tendsto.eventually_Icc_mem_nhdsWithin_Icc_right` and
  `Filter.Tendsto.eventually_Icc_mem_nhdsWithin_Icc_left` — varying an endpoint of a closed
  interval gives eventual relative neighborhoods away from that endpoint.
* `TauCeti.tendsto_sub_nhdsGT_nhdsWithin_Icc` — the curve `δ ↦ b - δ` tends to `b` within `[a, b]`
  as `δ → 0⁺`.
* `TauCeti.continuous_neg_Ioo` — negation maps the symmetric open interval `(-a, a)` continuously
  to itself.
* `TauCeti.homeomorphNegIoo`: negation as a homeomorphism of the symmetric open interval
  `(-a, a)`.
* `TauCeti.neg_preimage_Ioo_neg_neg`, `TauCeti.Ioo_neg_neg_subset_closure_range_neg` — `-c` takes
  values in `(-b, -a)` where `c` takes values in `(a, b)`, and its values are dense there when
  those of `c` are dense in `(a, b)`.
* `IsCompact.exists_Icc_between` — a nonempty compact subset of `Ioo a b` lies in the interior of
  a closed interval contained in `Ioo a b`.
* `IsOpen.exists_Ioo_subset_of_uIcc_subset` — an open set containing `[[a, b]]` contains an open
  interval around it.
* `Set.OrdConnected.eq_Ici_or_eq_Iic_or_eq_univ` — classification of closed unbounded
  order-connected sets.
* `Set.OrdConnected.injOn_of_forall_lt_or_lt` — a continuous function on an interval which at
  each point increases strictly across it or decreases strictly across it is injective.
* `ContinuousOn.apply_ne_apply_of_injOn_Ico` — a continuous function injective on `[a, b)` takes
  different values at `a` and `b`.
* `ContinuousOn.strictMonoOn_Icc_of_strictMonoOn_Ioo`,
  `ContinuousOn.strictAntiOn_Icc_of_strictAntiOn_Ioo` — a function continuous on `[a, b]` and
  strictly monotone (antitone) on `(a, b)` is strictly monotone (antitone) on `[a, b]`.
* `ContinuousOn.image_Ici_of_strictMonoOn_of_tendsto` — a continuous strictly increasing map on
  `Ici p` with a finite limit at `+∞` maps that interval to the half-open interval between its
  endpoint value and its limit.
* `ContinuousOn.image_Ioi_eq_Ioi_of_tendsto`, `ContinuousOn.image_Iio_eq_Ioi_of_tendsto` — a
  continuous function on a half-infinite interval that stays above `v`, tends to `v` at infinity
  and to `+∞` at the finite endpoint has image `Ioi v`.
* `TauCeti.exists_continuous_projIcc_inverse` — a continuous strictly increasing function on
  `[a, b]` has a continuous inverse on its range, clamped to be constant outside it.
* `IsOpen.exists_first_exit` — a path continuous on `[a, b]` that starts in an open set and leaves
  it has a first exit time.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **First exit from an open set.** A path continuous on `[a, b]` that starts in an open set `V`
and leaves it has a first exit time `T > a`: the path stays in `V` on `[a, T)`, and `γ T` lies in
the closure of `V` but not in `V`. -/
theorem _root_.IsOpen.exists_first_exit {α X : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [TopologicalSpace X] {V : Set X}
    (hV : IsOpen V) {γ : α → X} {a b : α} (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ V)
    (hex : ∃ t ∈ Icc a b, γ t ∉ V) :
    ∃ T ∈ Icc a b, a < T ∧ γ T ∉ V ∧ γ T ∈ closure V ∧ ∀ t ∈ Ico a T, γ t ∈ V := by
  obtain ⟨t₀, ht₀, ht₀V⟩ := hex
  have hA_closed : IsClosed (Icc a b ∩ γ ⁻¹' Vᶜ) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl
  obtain ⟨T, hTA, hT⟩ := (isCompact_Icc.of_isClosed_subset hA_closed fun t ht ↦ ht.1).exists_isLeast
    ⟨t₀, ht₀, ht₀V⟩
  have hbefore : ∀ t ∈ Ico a T, γ t ∈ V := by
    intro t ht
    by_contra hnot
    exact (not_le.mpr ht.2) (hT ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hnot⟩)
  have hTpos : a < T := lt_of_le_of_ne hTA.1.1 fun h ↦ hTA.2 (h ▸ ha)
  have := right_nhdsWithin_Ioo_neBot hTpos
  have htend : Tendsto γ (𝓝[Ioo a T] T) (𝓝 (γ T)) :=
    ((hγ T hTA.1).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hTA.1.2))).tendsto
  exact ⟨T, hTA.1, hTpos, hTA.2, mem_closure_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩), hbefore⟩

end TauCeti
