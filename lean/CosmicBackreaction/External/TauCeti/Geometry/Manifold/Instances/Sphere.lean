/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Instances.Sphere. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import CosmicBackreaction.External.TauCeti.Geometry.Sphere.LinearIsometry
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.PullbackGroupoid
public import CosmicBackreaction.External.TauCeti.Topology.Order.Interval.Basic

/-!
# The stereographic charts of the sphere, and the smooth embeddings of spheres induced by
linear isometries

Mathlib charts the unit sphere of an `(n + 1)`-dimensional real inner product space by
stereographic projection, the preferred chart at `v` projecting from the antipode `-v`
(`EuclideanSpace.instChartedSpaceSphere`). This file records the facts about these charts
that computations in a chart at a chosen point use: which stereographic projection the preferred
chart is, that the extended chart at `v` sends `v` to the origin of the model space, and that the
inverse of a stereographic chart is a smooth embedding of the model space into the sphere. Read in
the ambient space, the inverse of stereographic projection has injective derivative, so it is a
regular parametrization of the sphere minus a point. Stereographic projection from `v` is a
diffeomorphism from the sphere minus `v` onto the model space, and from the sphere minus `v` and
`-v` onto the punctured model space, since it sends exactly `-v` to the origin.

It then uses the charts to show that a linear isometry `ι : F →ₗᵢ[ℝ] E` restricts to a smooth
embedding of unit spheres, `LinearIsometry.unitSphereMap`. Stereographic projection is defined
from inner products and orthogonal projections, both of which `ι` preserves, so `ι` carries the
stereographic chart at `v` to the stereographic chart at `ι v`: in those two charts, `ι` reads as a
linear isometry `LinearIsometry.stereographicModelMap` of the model Euclidean spaces, and a linear
isometry is the inclusion of a factor in a product decomposition
(`LinearIsometry.prodOrthogonalRangeEquiv`). That is the normal form Mathlib's
`Manifold.IsImmersionAt` asks for, and together with the isometric embedding of the spheres it
makes the restriction a smooth embedding. Great circles, the geometric presentation of the unknot,
are the case of a linear isometry `ℂ →ₗᵢ[ℝ] E`. A family of linear isometries depending smoothly on
a parameter likewise acts smoothly on the sphere.

Finally, the covering map `Circle.exp : ℝ → S¹` has injective derivative everywhere, so that a
loop and its lift to `ℝ` have the same tangent lines, and its local inverse, the argument, is smooth
away from `-1`. A differentiable path or loop in a sphere of dimension at least two omits a point,
allowing the entire path or loop to be read in one stereographic chart.

A `C¹` map from the unit sphere into a normed real vector space is Lipschitz for
the chord distance induced by the ambient norm.

## Main results

* `TauCeti.finrank_euclideanSpace_fin_succ_fact`: the dimension of `ℝⁿ⁺¹`, in the form the
  stereographic charts of its unit sphere take it.
* `TauCeti.injective_fderiv_stereoInvFunAux_comp_coe`: the inverse of stereographic projection
  from `v`, as a map from `(ℝ ∙ v)ᗮ` to the ambient space, has injective derivative.
* `TauCeti.coe_stereographic_symm_apply`: the value of the inverse of stereographic projection
  from `v`, read in the ambient space.
* `TauCeti.inner_coe_stereographic_symm_apply`, `TauCeti.inner_coe_stereographic'_symm_apply`:
  the inner product with `v` of the point of the sphere at `w` under the inverse of stereographic
  projection from `v`.
* `TauCeti.fact_finrank_orthogonal_span_singleton_coe_sphere`: the orthogonal complement `v^⊥` of
  a point `v` of `Sⁿ⁺¹` has dimension `n + 1`, so its unit sphere, the sphere of unit tangent
  vectors at `v`, is an `n`-dimensional manifold.
* `LinearIndependent.finCons_mvfderiv_coe_sphere`: a point `u` of the sphere followed by the image
  in the ambient space of a linearly independent family of tangent vectors at `u` is linearly
  independent.
* `TauCeti.exists_mvfderiv_coe_sphere_eq`: a vector orthogonal to a point of the sphere is the
  image in the ambient space of a tangent vector at that point.
* `TauCeti.chartAt_sphere`: the preferred chart at `v` is `stereographic' n (-v)`.
* `ContMDiff.exists_lipschitzWith_of_sphere`: a `C¹` map from the unit sphere into a normed real
  vector space is Lipschitz for chord distance.
* `TauCeti.extChartAt_sphere`: the same identification for the preferred extended chart.
* `TauCeti.extChartAt_sphere_apply_self`: the preferred extended chart at `v` sends `v` to `0`.
* `TauCeti.extChartAt_sphere_apply_neg`: its total extension also sends the pole `-v` to `0`.
* `TauCeti.stereographic'_apply_self`: the total stereographic projection sends its pole to `0`.
* `TauCeti.isSmoothEmbedding_stereographic'_symm`: the inverse of a stereographic chart is a
  smooth embedding of the model space into the sphere.
* `TauCeti.coe_comp_stereographic'_symm`, `TauCeti.contDiff_coe_comp_stereographic'_symm`,
  `TauCeti.injective_fderiv_coe_comp_stereographic'_symm`: read in the ambient space, the inverse
  of a stereographic chart is `stereoInvFunAux` precomposed with a linear isometry, so it is smooth
  with injective derivative.
* `TauCeti.norm_coe_stereographic'_symm_sub_sq`, `TauCeti.norm_coe_stereographic'_symm_add_sq`:
  in the stereographic chart from `v`, the point at `y` is at squared distance `16 / (‖y‖² + 4)`
  from `v` and `4 ‖y‖² / (‖y‖² + 4)` from `-v`.
* `TauCeti.compl_singleton_sup_compl_singleton_neg_eq_top`: the complements of two antipodal
  points cover the sphere.
* `TauCeti.stereographicDiffeomorph`, `TauCeti.stereographicPuncturedDiffeomorph`: stereographic
  projection from `v` as a diffeomorphism from the sphere minus `v` onto `ℝⁿ`, and from the sphere
  minus `v` and `-v` onto `ℝⁿ \ {0}`.
* `LinearIsometry.stereographic'_unitSphereMap`: the stereographic charts read a linear isometry
  of unit spheres as a linear isometry of the model spaces.
* `LinearIsometry.isSmoothEmbedding_unitSphereMap`: the restriction of a linear isometry to the
  unit spheres is a smooth embedding, at every differentiability order.
* `TauCeti.contMDiff_unitSphereEquiv_apply`: a smooth family of linear isometries acts smoothly
  on the unit sphere.
* `Circle.instContMDiffSMul`, `Circle.instContMDiffConstSMul`: the circle acts smoothly on every
  complex normed space by scalar multiplication.
* `Circle.instContMDiffSMulSphere`: the circle acts smoothly on the unit sphere of a complex inner
  product space.
* `TauCeti.contMDiff_circleExp_two_pi_mul`: the standard loop `t ↦ exp (2π i t)` of the circle is
  smooth.
* `TauCeti.injective_mfderiv_circleExp`, `TauCeti.surjective_mfderiv_circleExp`: the derivative of
  `Circle.exp : ℝ → S¹` is bijective.
* `TauCeti.mvfderiv_coe_mfderiv_circleExp`: read in `ℂ`, the generator of `t ↦ exp (t i)`, the
  velocity of `Circle.exp` at `0`, is `i`.
* `TauCeti.contMDiffAt_circle_arg`: the argument is smooth on the circle away from `-1`.
* `TauCeti.isLocalDiffeomorphAt_circleExp`: `Circle.exp : ℝ → S¹` is a `Cⁿ` local diffeomorphism
  at every point, for every `n`.
* `TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`: so is the covering `t ↦ exp (2π i t)` of the
  circle by the real line.
* `TauCeti.toSpanSingleton_deriv_comp_circleExp`,
  `TauCeti.toSpanSingleton_deriv_chart_comp_circleExp`: the chain rule for a map of the circle read
  along `Circle.exp`, into a normed space or, through a chart, into a manifold.
* `TauCeti.contDiffOn_chart_comp_circleExp`: a `Cⁿ` map of the circle, read in a chart of the
  maximal atlas along `Circle.exp` on an arc, is `Cⁿ`.
* `TauCeti.deriv_chart_comp_circleExp_eq`, `TauCeti.deriv_chart_comp_circleExp_ne_zero`: two maps
  of the circle agreeing to first order at `exp (t i)` have the same velocity at `t` when read in a
  chart of the maximal atlas along `Circle.exp`, and that velocity is nonzero for an immersion.
* `TauCeti.mfderiv_eq_of_deriv_comp_circleExp_eq`: two maps of the circle into a normed space
  with the same velocity at `t` along `Circle.exp` have the same derivative at `exp (t i)`.
* `TauCeti.deriv_comp_circleExp_ne_zero_and_range_mfderiv`: lifting along `Circle.exp` a map of
  the circle with injective derivative at `exp (t i)` gives a nonzero derivative at `t` spanning
  its tangent line there.
* `TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero`: conversely, a map of the circle
  whose lift along `Circle.exp` has nonzero derivative at `t` has injective derivative at
  `exp (t i)`.
* `TauCeti.smul_deriv_coe_comp_circleExp`: the chain rule for a loop in a sphere read along
  `Circle.exp` in the ambient space.
* `TauCeti.inner_deriv_coe_comp_circleExp_eq_zero`,
  `TauCeti.deriv_coe_comp_circleExp_ne_zero`: the velocity of a loop in a sphere, read along
  `Circle.exp` in the ambient space, is tangent to the sphere, and nonzero where the loop is
  immersive.
* `TauCeti.mfderiv_eq_of_deriv_coe_comp_circleExp_eq`,
  `TauCeti.deriv_coe_comp_circleExp_eq_of_mfderiv_eq`: two loops in a sphere through the same point
  have the same derivative there exactly when they have the same velocity, read along
  `Circle.exp`.
* `TauCeti.mfderiv_eq_of_deriv_comp_circleExp_eq_prod`: two maps of `S¹ × ℝ` into `Sⁿ × ℝ` which
  agree on a line `{z₀} × ℝ` have the same derivative at `(z₀, t)` when their slices at time `t`
  have the same velocity at `z₀` along `Circle.exp`.
* `TauCeti.deriv_coe_fst_comp_circleExp_ne_zero`: for such a map which is the line `s ↦ (y, s)`
  over `z₀` and has injective derivative, the sphere component of the slice has nonzero velocity.
* `TauCeti.exists_contMDiff_circle_hasDerivAt`: an arbitrarily small smooth function on the circle
  vanishing at a given point with velocity `1` there along `Circle.exp`.
* `TauCeti.exists_notMem_range_circle_sphere`: a differentiable loop in a sphere of dimension
  at least two omits a point.
* `TauCeti.contMDiff_coe_sphere_compl_zero`, `TauCeti.contMDiff_normalize_sphere`: the inclusion
  of the unit sphere into the punctured space `E \ {0}` and the radial projection
  `x ↦ x / ‖x‖` back onto the sphere are smooth; `TauCeti.contMDiff_normalize_compl_zero` is the
  radial projection read in `E`, and `TauCeti.contDiffAt_sphereExtend` pulls back `C^m` regularity
  along the radial projection to the `0`-homogeneous radial extension, and
  `TauCeti.contDiffAt_sphereCone` to the cone over a map on the sphere.
* `TauCeti.norm_sub_le_of_norm_fderiv_sphereExtend_le`: a bound on the derivative of the radial
  extension on the annulus `1 / 2 ≤ ‖y‖ ≤ 1` bounds the differences of a map on short chords.
* `TauCeti.coeSphereMap`, `TauCeti.normalizeSphereMap`: the inclusion of the sphere into `E` and
  the radial projection of the punctured space onto the sphere, as bundled `C^m` maps.
* `TauCeti.conjSphere`, `TauCeti.contMDiff_conjSphere`: complex conjugation on the unit circle
  of `ℂ`, a smooth involution.
* `TauCeti.contMDiff_zpow_sphere`, `TauCeti.mvfderiv_coe_zpow_sphere_apply`: the power maps
  `z ↦ z ^ k` of the unit circle of `ℂ` are smooth, and read in `ℂ` the derivative of `z ↦ z ^ k`
  at `z` is multiplication by `k z ^ (k - 1)`.
-/

public section

noncomputable section

open Function Manifold Metric Module Set TopologicalSpace
open scoped Manifold InnerProductSpace ContDiff

namespace TauCeti

/-- The dimension of `ℝⁿ⁺¹`, in the form `Fact (finrank ℝ E = n + 1)` taken by the stereographic
charts of the unit sphere of `E`. Installed with `attribute [local instance]`, it lets results
stated for the unit sphere of a general `E` apply to the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem finrank_euclideanSpace_fin_succ_fact (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

end TauCeti

/-! ### Smooth embeddings of spheres induced by linear isometries -/

/-! ### Smooth families of linear isometries acting on the sphere -/

/-! ### The circle acting on complex normed spaces -/

/-! ### The derivative of the circle exponential -/

