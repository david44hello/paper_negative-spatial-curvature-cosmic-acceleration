/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Sphere.Connected. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-!
# Nonemptiness and connectedness of spheres

Unit spheres in nontrivial real normed spaces, and more generally in real seminormed spaces
with a nontrivial topology, are nonempty (`TauCeti.instNonemptySphere`), and spheres in real
normed spaces of dimension at least two are connected. In particular, the unit sphere in
`EuclideanSpace ℝ ι` is connected when `ι` has at least two elements.
`TauCeti.connectedSpace_sphere` and `TauCeti.connectedSpace_euclideanSphere` supply the
connected-space instances used by covering-space, separation and orientation arguments on spheres,
independently of their manifold structure, and the instance
`TauCeti.pathConnectedSpace_euclideanSphere` makes the unit spheres of
`EuclideanSpace ℝ (Fin (n + 2))` path-connected spaces; more generally, the spheres of a real
normed space of dimension at least two are path-connected
(`TauCeti.pathConnectedSpace_sphere_of_finrank_eq`). Every sphere of nonzero radius in a real
normed space of rank greater than one also contains a point distinct from any given antipodal pair
(`TauCeti.exists_sphere_ne_and_ne_neg_of_one_lt_rank`, `TauCeti.exists_sphere_ne_and_ne_neg`).
-/

public section

namespace TauCeti

open Metric Module
open scoped EuclideanSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- For `n ≥ 1`, the unit sphere in an `(n + 1)`-dimensional real normed space is connected. -/
theorem isConnected_sphere_of_one_le (hn : 1 ≤ n) : IsConnected (sphere (0 : E) 1) := by
  refine isConnected_sphere ?_ 0 zero_le_one
  simpa using lt_rank_of_lt_finrank (R := ℝ) (M := E) (n := 1)
    (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)

end TauCeti
