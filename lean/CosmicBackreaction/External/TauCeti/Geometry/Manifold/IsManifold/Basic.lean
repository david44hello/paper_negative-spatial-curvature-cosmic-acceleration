/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.IsManifold.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Basic facts about manifolds, tangent spaces, and smoothness exponents

A smoothness exponent `n : ℕ∞ω` with `[ENat.LEInfty n]` is not `ω`, so it is the image of an
exponent in `ℕ∞`. Over a field satisfying `IsRCLikeNormedField`, `minSmoothness 𝕜 n = n`, so any
`Cⁿ` manifold is also a `C^(minSmoothness 𝕜 n)` manifold
(`IsManifold.minSmoothness_of_isRCLikeNormedField`). The tangent space `TangentSpace I x` of a
manifold modelled on `I : ModelWithCorners 𝕜 E H` is linearly equivalent to the model vector space
`E`, so its dimension is that of `E`. Tangent spaces at propositionally equal points are identified
by `tangentSpaceCast`.

## Main results

* `ENat.LEInfty.ne_top`: an exponent at most `∞` is not `ω`.
* `ENat.LEInfty.add`: a sum of exponents at most `∞` is at most `∞`.
* `IsManifold.minSmoothness_of_isRCLikeNormedField`: a `Cⁿ` manifold over an `IsRCLikeNormedField`
  is a `C^(minSmoothness 𝕜 n)` manifold (opt-in local instance).
* `IsManifold.one_of_two`, `IsManifold.two_of_three`, `IsManifold.three_of_infty`: shortcut
  instances that lower the order of a manifold from `2`, `3` and `∞` to `1`, `2` and `3`.
* `TopologicalSpace.Opens.isManifold_one`, `TopologicalSpace.Opens.isManifold_two`,
  `TopologicalSpace.Opens.isManifold_three`: shortcut instances that make an open subset of a
  manifold of order `1`, `2` or `3` a manifold of the same order.
* `ContMDiffVectorBundle.one_of_infty`, `ContMDiffVectorBundle.two_of_infty`: shortcut instances
  that make a smooth vector bundle a `C^1` and a `C^2` vector bundle.
* `TauCeti.isManifold_natCast_zero`: every charted space is a `C⁰` manifold for the order `0`
  written as the cast of the natural number `0`.
* `TauCeti.finrank_tangentSpace`, `TauCeti.fact_finrank_tangentSpace`: the tangent space at any
  point has the dimension of the model vector space.
* `TauCeti.norm_sum_fin_finrank_tangentSpace_le`: a sum indexed by the dimension of a tangent
  space of terms of norm at most `A` has norm at most `dim E · A`.
* `TauCeti.heq_tangentSpaceCast`: over equal base points, `tangentSpaceCast` is heterogeneously
  the identity.
* `TauCeti.tangentSpaceCast_self`: identifying a tangent space with itself is the identity.
* `TauCeti.apply_eq_of_tangentSpaceCast`: evaluating a basepoint-dependent expression at equal
  base points and `tangentSpaceCast`-related tangent vectors gives equal values.
* `TauCeti.tangentSpaceCast_trans`: composing two `tangentSpaceCast` identifications across equal
  base points gives the direct identification.
* `TauCeti.eq_tangentSpaceCast_iff_tangentSpaceCast_eq`: tangent vectors over base points equal to
  a common point agree under direct transport if and only if they agree after transport to that
  common point.
-/

public section

open scoped ContDiff

/-- A smoothness exponent which is at most `∞` is not `ω`, the top element of `ℕ∞ω`. This is the
hypothesis needed to `lift` such an exponent to `ℕ∞`. -/
theorem ENat.LEInfty.ne_top (n : ℕ∞ω) [ENat.LEInfty n] : n ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top ENat.LEInfty.out

section Regularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Shortcut instances for the orders `1`, `2` and `3`

`IsManifold.one_of_two` and `IsManifold.two_of_three` restate Mathlib's
`IsManifold.instOfNatWithTopENat_1` and `IsManifold.instOfNatWithTopENat_2`, and
`IsManifold.three_of_infty` is the case `3` of `IsManifold.instOfSomeENatTopOfLEInfty`. They are
declared again only for the order in which instances are tried: among instances with the same
priority and the same pattern, the one declared last is tried first. Mathlib's instances
`instIsManifoldOfNatWithTopENatOfMinSmoothness_1` and
`instIsManifoldOfNatWithTopENatOfMinSmoothness` (`Mathlib.Geometry.Manifold.VectorField.Pullback`),
which give the order `n` from the order `minSmoothness 𝕜 n`, are declared later than those above
and so are tried first. A search for `IsManifold I 1 M` then climbs to the order
`minSmoothness 𝕜 3`, trying every class that extends `IsManifold` on the way, before it finds a
hypothesis of order `∞`. The three instances below are declared after both and go from `1` to `2`,
`3` and `∞` directly.

This file imports `Mathlib.Geometry.Manifold.VectorField.Pullback` only so that these instances
come after Mathlib's in every file, whatever the order of that file's imports. -/

/-- A `C^2` manifold is a `C^1` manifold. -/
instance IsManifold.one_of_two [IsManifold I 2 M] : IsManifold I 1 M :=
  .of_le (n := 2) one_le_two

/-- A `C^3` manifold is a `C^2` manifold. -/
instance IsManifold.two_of_three [IsManifold I 3 M] : IsManifold I 2 M :=
  .of_le (n := 3) (by norm_cast)

/-- A smooth manifold is a `C^3` manifold. -/
instance IsManifold.three_of_infty [IsManifold I ∞ M] : IsManifold I 3 M :=
  .of_le (n := ∞) ENat.LEInfty.out

/-! ### Shortcut instances for open subsets at the orders `1`, `2` and `3`

`TopologicalSpace.Opens.isManifold_one`, `TopologicalSpace.Opens.isManifold_two` and
`TopologicalSpace.Opens.isManifold_three` restate Mathlib's
`TopologicalSpace.Opens.instIsManifoldSubtypeMem` for these three orders. They are declared again
only for the order in which instances are tried. Mathlib's instance for open subsets is declared
before the instances above and before Mathlib's `minSmoothness` instances, so a search for
`IsManifold I 1 U` with `U : Opens M` first climbs through the orders `2`, `3` and `∞` on both `U`
and `M` before it reaches the open subset instance. When `M` has no structure at those orders (as
for the cotangent bundle of a `C^2` manifold), each step of that climb fails and is undone; when it
has, the search succeeds only after that detour. The three instances below are declared after all
of them and go from `U` to `M` at the same order. -/

end Regularity

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent space at any point of a manifold has the dimension of the model vector space. -/
@[simp]
theorem finrank_tangentSpace (x : M) : Module.finrank 𝕜 (TangentSpace I x) = Module.finrank 𝕜 E :=
  (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq

/-- Over equal base points, `tangentSpaceCast` is heterogeneously the identity. This identifies
tangent vectors over base points that agree only propositionally, for instance when comparing
points of tangent bundles with `Bundle.TotalSpace.ext`. -/
theorem heq_tangentSpaceCast {x y : M} (hxy : x = y) (w : TangentSpace I x) :
    HEq (tangentSpaceCast I x y w) w := by
  subst hxy
  rfl

end TauCeti
