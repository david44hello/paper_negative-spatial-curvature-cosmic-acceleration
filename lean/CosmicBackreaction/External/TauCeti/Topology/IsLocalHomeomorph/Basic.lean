/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Topology.IsLocalHomeomorph.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Local homeomorphisms: path-connectedness, local inverses, fiber sums, products, base change

A map that is a local homeomorphism at each point of an open set sends that set to an open set.
Being a local homeomorphism at a point only depends on the germ of the map there. A continuous
closed map that sends the preimage of an open set bijectively onto it restricts to a homeomorphism
there, so it is a local homeomorphism on that preimage; this is how the local degree of a map of
spheres is read at a point with a single preimage nearby.

A local homeomorphism `p : E → B` identifies a neighbourhood of each point of `E` with an open
subset of `B`, so `E` inherits any property of `B` that is local and stable under passing to open
subspaces. This file records that for local path-connectedness.

The intended use is a covering map, whose total space is therefore locally path-connected as soon
as the base is; this is what lets the covers built over a locally path-connected base be fed back
into results that require a locally path-connected source, such as the lifting criterion.

A local inverse `L` of `p` composed with `p` is a local deck transformation of `p`. Near a point
`z` it agrees with every local deck transformation of `p` that is continuous at `z` and sends `z`
into the target of `L`. This is what identifies the transition maps of charts pushed forward along
`p` with deck transformations.

The fibers of a local homeomorphism are discrete, so their compact subsets are finite
(`IsLocallyInjective.finite_preimage_singleton_inter` in `TauCeti.Topology.SeparatedMap`). Let
`E` and `B` be Hausdorff with `B` weakly locally compact. If the support of `f : E → M` meets the
preimage of each compact set in a compact set, then summing `f` over the fibers of `p` gives a
function on `B` which near each point is a finite sum of `f` composed with local sections of `p`.
This is how the regularity of such fiber sums is controlled, as for the source map of an étale
groupoid.

## Main results

* `IsLocalHomeomorphOn.isOpen_image`: a local homeomorphism on an open set maps it to an open
  set.
* `IsLocalHomeomorphOn.isLocalHomeomorph_domRestrict`: a local homeomorphism on an open set
  restricts to a local homeomorphism on that set.
* `IsLocalHomeomorphOn.congr_of_eventuallyEq`: being a local homeomorphism at a point depends only
  on the germ of the map there.
* `IsClosedMap.isLocalHomeomorphOn_preimage`: a continuous closed map that sends the preimage of
  an open set bijectively onto it is a local homeomorphism on that preimage.
* `IsLocalHomeomorphOn.exists_ncard_inter_preimage_eq`: a local homeomorphism has one preimage
  nearby.
* `IsClosedMap.eventually_ncard_preimage_eq_finsum`: for a closed map with finite fibres, the local
  preimage counts at the points of a fibre add up to the number of preimages of nearby points.
* `IsLocalHomeomorph.locallyPathConnectedSpace`: the domain of a local homeomorphism into a
  locally path-connected space is locally path-connected.
* `IsLocalHomeomorph.localInverseAt_comp_eventuallyEq`: near `z`, a local inverse composed with
  `p` agrees with any continuous local deck transformation sending `z` into the target of that
  local inverse.
* `IsLocalHomeomorph.continuousOn_of_comp`: a function on the base is continuous on a subset of the
  range as soon as its composite with the local homeomorphism is continuous on the preimage.
* `IsLocalHomeomorph.eventually_finsum_mem_preimage_singleton_eq_sum`: if the support of `f`
  meets the preimage of each compact set in a compact set, then near each point of the base the
  sum of `f` over the fibers is a fixed finite sum of `f` composed with local sections.
* `IsLocalHomeomorph.prodMap`: the product of two local homeomorphisms is a local homeomorphism.
* `IsLocalHomeomorph.pullback_snd`: the base change of a local homeomorphism along a continuous
  map is a local homeomorphism.
* `IsLocalHomeomorph.of_isEmbedding_of_range_eq`: a local homeomorphism restricts to one along a
  pullback square of embeddings, such as the restriction to the full preimage of any subspace.
* `IsLocalHomeomorph.of_comp_of_surjective`: if `g ∘ f` and a surjective `f` are local
  homeomorphisms, so is `g`.
* `IsLocalHomeomorph.isClosedEmbedding_of_injective`: an injective local homeomorphism with closed
  range is a closed embedding. `IsLocalHomeomorph.isClosedEmbedding_of_isCompl_range` gets the
  closed range from an open map with complementary range.
* `TauCeti.isLocalHomeomorph_of_discreteTopology`: every map between discrete spaces is a local
  homeomorphism.
-/

public section

open Topology

namespace IsLocalHomeomorph

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The image of an open set under a local homeomorphism on that set is open. -/
theorem _root_.IsLocalHomeomorphOn.isOpen_image {f : E → B} {s : Set E}
    (hf : IsLocalHomeomorphOn f s) (hs : IsOpen s) : IsOpen (f '' s) :=
  isOpen_iff_mem_nhds.2 <| Set.forall_mem_image.2 fun _ hx ↦
    hf.map_nhds_eq hx ▸ Filter.image_mem_map (hs.mem_nhds hx)

end IsLocalHomeomorph
