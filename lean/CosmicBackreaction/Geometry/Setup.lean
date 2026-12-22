-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.TheoremOneMore

@[expose] public section

/-!
# From a Mathlib manifold to the library and back

A smooth manifold of Mathlib carries the structures of the library, and every smooth metric has an intrinsic
partner. `transfer` hands both to a proof that needs them.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

/-- A statement about a Mathlib metric follows if it holds in the presence of the structures of the library
and of an intrinsic partner `G` of the metric. -/
theorem transfer {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]
    (g : Metric3 X) {P : Prop}
    (h : ∀ [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X]
      [CompatibleCharts (𝓡 3) X] (G : Riemannian X), Agreement3 g G → P) : P := by
  letI := spaceMathlib (𝓡 3) X
  letI : Model X Coord3 := modelMathlib (𝓡 3) X
  have := plainMathlib (𝓡 3) X
  have : RegularModel X ⊤ := regMathlib (𝓡 3) X
  have : Boundaryless X := fullMathlib (𝓡 3) X
  have := matchMathlib (𝓡 3) X
  obtain ⟨G, hG, hc⟩ := Conformal.exists_riemannian g
  exact h G ⟨hG, fun hy ↦ by ext i j; exact hc hy _ _⟩

/-- A compact manifold is second countable. -/
theorem secondCountable_of_compact (X : Type) [TopologicalSpace X] [ChartedSpace Coord3 X]
    [CompactSpace X] : SecondCountableTopology X :=
  ChartedSpace.secondCountable_of_sigmaCompact Coord3 X

end CosmicBackreaction

end
