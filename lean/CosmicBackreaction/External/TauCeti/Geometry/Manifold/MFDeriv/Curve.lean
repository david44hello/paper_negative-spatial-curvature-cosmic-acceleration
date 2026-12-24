/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.MFDeriv.Curve. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Constancy
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Differentiating along a curve in a manifold

A curve `γ : 𝕜 → M` in a manifold has a one-dimensional parameter, so a function on `M`
restricted along it has an honest `HasDerivWithinAt` derivative rather than only a manifold
differential.  Mathlib's composition lemmas for `mvfderiv` are stated for a manifold source, and
its `deriv` composition lemmas for a normed-space source, so neither directly produces that
derivative.  This file records the resulting chain rule, and the special case of reading the
curve in the extended chart centred at the current point, where the derivative is the velocity
itself.

Following Mathlib's `IsMIntegralCurveOn`, the velocity `w : TangentSpace I (γ t)` is presented
through `HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)`, since
`TangentSpace 𝓘(𝕜, 𝕜) t` carries no `One` instance and `mfderivWithin ... 1` therefore does not
elaborate.

The velocity itself is named here: `TauCeti.Manifold.curveVelocityWithin` reads the derivative
within a parameter set on the unit tangent vector, so that a statement about the velocity of a
curve need not carry a `HasMFDerivWithinAt` witness for it.

## Main definitions and results

* `TauCeti.Manifold.hasDerivWithinAt_comp_curve`: the chain rule
  `(g ∘ γ)' (t) = d g (γ t) (γ' t)` for a function `g` from the manifold to a normed space,
  with `TauCeti.Manifold.hasDerivAt_comp_curve` its unrestricted case.
* `TauCeti.Manifold.hasMFDerivWithinAt_curve_iff`: a curve has a given velocity within a
  parameter set exactly when it is continuous there and its reading in the chart centred at the
  current point has that velocity as its derivative, with
  `TauCeti.Manifold.hasMFDerivAt_curve_iff` its unrestricted case.
* `TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq`: every tangent vector on a
  manifold interior point is realized by a curve of the given regularity at the given parameter.
* `TauCeti.Manifold.exists_contMDiff_curveVelocity_eq`: every tangent vector at an interior
  point is the velocity of a curve which is `C^n` on all of `ℝ`, on a `C^n` manifold.
* `TauCeti.Manifold.fromTangentSpace_curveVelocityWithin`: the velocity of a curve in an open
  subset of a real normed space is the within derivative of its coordinate curve.
* `TauCeti.Manifold.curveVelocityWithin` and `TauCeti.Manifold.curveVelocity`: the velocity of a
  curve within a parameter set and its unrestricted case, computed by
  `TauCeti.Manifold.curveVelocityWithin_apply` and `TauCeti.Manifold.curveVelocity_apply` and
  related by `TauCeti.Manifold.curveVelocityWithin_univ`; for a curve in a normed space they are
  its derivatives (`TauCeti.Manifold.curveVelocityWithin_eq_derivWithin`).  Where the derivative
  within `s` is not unique the velocity is `0`
  (`TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), and
  `TauCeti.Manifold.curveVelocityWithin_map` is the chain rule for the velocity of an image curve.
* `TauCeti.Manifold.tangentSpaceProdEquiv_curveVelocityWithin_prod`: the velocity of a product
  curve within a set is the pair of factor velocities under `tangentSpaceProdEquiv`.
* `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin` and
  `TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt`: the two directions relating the
  named velocity to a `HasMFDerivWithinAt` witness.
* `TauCeti.Manifold.injective_mfderiv_iff_curveVelocity_ne_zero`: the derivative of a curve is
  injective exactly when its velocity is nonzero.
* `TauCeti.Manifold.isMIntegralCurve_iff_curveVelocity_eq`: a curve is an integral curve of a
  vector field exactly when it is differentiable with velocity given by the field at every time.
* `TauCeti.Manifold.curveVelocityWithin_subset`,
  `TauCeti.Manifold.curveVelocityWithin_Icc_eq_of_subset`, and
  `TauCeti.Manifold.curveVelocityWithin_comp`: velocity is unchanged by restriction (in particular
  between a subinterval `[c, d] ⊆ [a, b]` and `[a, b]` for a curve differentiable on `(a, b)`)
  and obeys the
  chain rule under reparametrization, with `MDifferentiableAt.curveVelocity_comp_mfderiv` for a
  curve through a normed space and `TauCeti.Manifold.curveVelocity_comp` for scalar
  reparametrizations. `MDifferentiableAt.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero` is the
  velocity of a family `f : F → M → N` along a curve of parameters at a fixed point.
* `Filter.EventuallyEq.curveVelocity_eq`: the velocity of a curve depends only on its germ.
* `Function.Periodic.curveVelocity_add`: the velocity of a periodic curve is periodic.
* `TauCeti.Manifold.curveVelocity_eq_mfderiv_snd` and
  `TauCeti.Manifold.curveVelocity_eq_mfderiv_fst`: the two partial velocities of a two-parameter
  family `f : 𝕜 → 𝕜 → M` are the differential of the uncurried family in the coordinate
  directions, and `TauCeti.Manifold.hasMFDerivAt_apply_fst` gives the corresponding derivative
  of the curve `q ↦ w (q, t)` of a map `w : 𝕜 × 𝕜 → M`.
* `TauCeti.Manifold.curveVelocity_apply_curve`: the velocity of a curve `u ↦ f u (γ u)` carried by
  a moving family is the velocity of the family plus the image of the velocity of `γ`.
* `TauCeti.Manifold.mfderiv_comp_snd_apply_one_zero` and
  `TauCeti.Manifold.mfderiv_comp_snd_apply_zero_one`: the coordinate derivatives of a map
  `(a, b) ↦ x b` are `0` and the velocity of `x`.
* `TauCeti.Manifold.mfderiv_comp_fst_apply_one_zero` and
  `TauCeti.Manifold.mfderiv_comp_fst_apply_zero_one`: the coordinate derivatives of a map
  `(a, b) ↦ x a` are the velocity of `x` and `0`.
* `TauCeti.Manifold.mfderiv_apply_one_zero_eq_zero_of_apply_eq` and
  `TauCeti.Manifold.apply_eq_of_mfderiv_apply_one_zero_eq_zero`: a map of the plane is constant
  along a horizontal line exactly when its derivative in the first coordinate direction vanishes
  there.
* `HasMFDerivAt.fst_curve` and `HasMFDerivAt.snd_curve`:
  the components of a curve in a product move with the components of its velocity, and
  `HasMFDerivAt.prodMk_curve` and `HasMFDerivWithinAt.prodMk_curve` are the converse.
* `HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp` and
  `HasMFDerivAt.hasDerivAt_extChartAt_comp`: a curve read in any fixed extended chart containing
  its value has the coordinate expression of its velocity as velocity.
* `TauCeti.Manifold.variationField`: the variation field `V(t) = ∂F/∂s (0, t)` of a two-parameter
  family `F : 𝕜 → 𝕜 → M`, the transverse velocity at `s = 0`; it vanishes where the curves near
  `s = 0` share a point (`TauCeti.Manifold.variationField_eq_zero`) and is the differential of the
  uncurried family in the first coordinate direction (`TauCeti.Manifold.variationField_eq_mfderiv`).
* `TauCeti.Manifold.hasDerivWithinAt_extChartAt_comp_curve`: reading the curve in the chart
  centred at the current point differentiates it to the velocity itself, with
  `TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve` its unrestricted case and
  `TauCeti.Manifold.derivWithin_extChartAt_comp_curve` its form for the named velocity.
* `TauCeti.Manifold.curveVelocity_chartInverse_eq`: a model-space curve through the chart centre
  retains its velocity when carried back through the inverse chart.
* `TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve`: for a `C²` curve, the
  second within-derivative of its reading in the chart at `γ t` is a genuine derivative of the
  first one.
* `TauCeti.Manifold.mfderiv_eq_zero_of_eqOn_Iic` and
  `TauCeti.Manifold.mfderiv_eq_zero_of_eqOn_Ici`: a real curve constant on a closed half-line has
  zero manifold derivative in the interior of that half-line.
* `TauCeti.Manifold.hasMFDerivAt_if_le`: curves meeting at an endpoint glue differentiably when
  their derivatives follow the same dependent family of continuous linear maps.
* `TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp`: the chain rule for the inverse
  extended chart along a curve in the model space, with
  `TauCeti.Manifold.hasMFDerivAt_extChartAt_symm_add_smul` its unrestricted case for a straight
  segment.
-/

public section

open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

/-- **The chain rule along a curve.** If `g` is a normed-space-valued function which is
differentiable at `γ t`, and the curve `γ` has velocity `w` at `t` within the parameter set `s`,
then `g ∘ γ` has derivative `d g (γ t) w` there.  The velocity is presented as in Mathlib's
integral-curve API, as the value of the manifold derivative on the unit tangent vector. -/
theorem hasDerivWithinAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (g ∘ γ) (mvfderiv I g (γ t) w) s t := by
  have hmf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) (g ∘ γ) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I 𝓘(𝕜, F) g (γ t) w)) :=
    (hg.hasMFDerivAt.comp_hasMFDerivWithinAt t hγ).congr_mfderiv
      (ContinuousLinearMap.comp_toSpanSingleton (mfderiv I 𝓘(𝕜, F) g (γ t)) w)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact hmf.hasFDerivWithinAt

/-- The unrestricted case of `TauCeti.Manifold.hasDerivWithinAt_comp_curve`. -/
theorem hasDerivAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivAt (g ∘ γ) (mvfderiv I g (γ t) w) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_comp_curve hg hγ.hasMFDerivWithinAt

/-- **The manifold derivative of a curve, read in a chart.**  A curve has the velocity `w` within
the parameter set `s` at `t` exactly when it is continuous there and its reading in the extended
chart centred at `γ t` has the derivative `w`.  This is the definition of `HasMFDerivWithinAt`
once the extended chart of the parameter line is recognised as the identity. -/
theorem hasMFDerivWithinAt_curve_iff :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) ↔
      ContinuousWithinAt γ s t ∧ HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t := by
  unfold HasMFDerivWithinAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Set.preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
    Set.inter_univ, Function.comp_id]
  -- `HasDerivWithinAt` is by definition `HasFDerivWithinAt` with the derivative
  -- `(1 : 𝕜 →L[𝕜] 𝕜).smulRight w`, and `tangentSpaceCastModel` is the identity of the model
  -- spaces, so the two sides agree.
  rfl

/-! ### The velocity of a curve -/

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, taken within the parameter set `s`: the
value at the unit tangent vector of the manifold derivative of `γ` within `s`.  Where `γ` is not
differentiable within `s` at `t`, or where the derivative within `s` is not unique there
(`TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), this carries Mathlib's
junk value `0`. -/
def curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜)

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, with unrestricted derivative.  This is the
`s = Set.univ` case of `TauCeti.Manifold.curveVelocityWithin`. -/
def curveVelocity (γ : 𝕜 → M) (t : 𝕜) : TangentSpace I (γ t) :=
  curveVelocityWithin I γ Set.univ t

@[simp]
theorem curveVelocityWithin_univ : curveVelocityWithin I γ Set.univ = curveVelocity I γ :=
  (rfl)

/-- The velocity within `s` is the derivative within `s` evaluated at the unit tangent vector.
This restates the definition, whose body is not exposed across the module boundary. -/
theorem curveVelocityWithin_apply :
    curveVelocityWithin I γ s t = mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜) :=
  (rfl)

/-- Where the derivative within `s` is not unique, the velocity within `s` is Mathlib's junk
value `0`. -/
theorem curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt
    (hu : ¬ UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = 0 := by
  have h : mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = 0 := by
    by_cases hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t
    · have hf : fderivWithin 𝕜 (writtenInExtChartAt 𝓘(𝕜, 𝕜) I t γ)
          ((extChartAt 𝓘(𝕜, 𝕜) t).symm ⁻¹' s ∩ Set.range 𝓘(𝕜, 𝕜)) ((extChartAt 𝓘(𝕜, 𝕜) t) t) = 0 :=
        fderivWithin_zero_of_not_uniqueDiffWithinAt (by simpa using hu)
      rw [hγ.mfderivWithin, hf]
      simp
    · exact mfderivWithin_zero_of_not_mdifferentiableWithinAt hγ
  rw [curveVelocityWithin_apply, h]
  exact zero_apply _

/-- The unrestricted velocity is the unrestricted derivative evaluated at the unit tangent
vector. -/
theorem curveVelocity_apply : curveVelocity I γ t = mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜) := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ]

/-- The velocity of the image of a curve under a differentiable map is the differential of the
map applied to the velocity of the curve. The derivative within the parameter set is uniquely
determined at `t`. -/
theorem curveVelocityWithin_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t))
    (hs : UniqueDiffWithinAt 𝕜 s t)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin J (f ∘ γ) s t =
      mfderiv I J f (γ t) (curveVelocityWithin I γ s t) := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply]
  rw [mfderiv_comp_mfderivWithin t hf hγ hs.uniqueMDiffWithinAt]
  rfl

/-- A continuous linear map out of the scalar model is determined by its value at `1`; this is the
shape in which Mathlib's integral-curve API presents the velocity of a curve. -/
private theorem mfderivWithin_eq_smulRight_curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = (1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t) :=
  -- Reducing to the value at `1` needs `TangentSpace 𝓘(𝕜, 𝕜) t` to unfold to `𝕜`.
  ContinuousLinearMap.ext_ring (one_smul 𝕜 _).symm

/-- A curve differentiable within `s` at `t` has `TauCeti.Manifold.curveVelocityWithin` as its
velocity there. -/
theorem hasMFDerivWithinAt_curveVelocityWithin (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t)) :=
  hγ.hasMFDerivWithinAt.congr_mfderiv (mfderivWithin_eq_smulRight_curveVelocityWithin γ s t)

/-- The unrestricted case of `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin`. -/
theorem hasMFDerivAt_curveVelocity (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocity I γ t)) :=
  hasMFDerivWithinAt_univ.mp (hasMFDerivWithinAt_curveVelocityWithin hγ.mdifferentiableWithinAt)

/-- A velocity witnessed by a `HasMFDerivWithinAt` statement is *the* velocity, as soon as the
derivative within the parameter set is unique. -/
theorem curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hs : UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = w := by
  rw [curveVelocityWithin_apply,
    hγ.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)]
  exact one_smul 𝕜 w

/-- Restricting the parameter set does not change the velocity of a differentiable curve when
the smaller set has a unique derivative at the parameter. -/
theorem curveVelocityWithin_subset {u : Set 𝕜} (hus : u ⊆ s)
    (hu : UniqueDiffWithinAt 𝕜 u t) (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin I γ u t = curveVelocityWithin I γ s t := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
    mfderivWithin_subset hus hu.uniqueMDiffWithinAt hγ]

/-- The velocity within `s` of a curve in a normed space, read in its own model, is its derivative
within `s`. -/
@[simp]
theorem curveVelocityWithin_eq_derivWithin {γ : 𝕜 → F} :
    curveVelocityWithin 𝓘(𝕜, F) γ s t = derivWithin γ s t := by
  rw [curveVelocityWithin_apply, mfderivWithin_eq_fderivWithin]
  exact fderivWithin_derivWithin (f := γ) (s := s) (x := t)

/-- The velocity of a curve in a normed space, read in its own model, is its derivative. -/
@[simp]
theorem curveVelocity_eq_deriv {γ : 𝕜 → F} : curveVelocity 𝓘(𝕜, F) γ t = deriv γ t := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]

/-- Reading the curve in the extended chart centred at the *current* point differentiates it to
the velocity itself: the derivative of that chart at its own centre is the identity. -/
theorem hasDerivWithinAt_extChartAt_comp_curve
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t :=
  (hasMFDerivWithinAt_curve_iff.1 hγ).2

/-- The derivative within `s` of a curve continuous within `s` at `t`, read in the chart centred
at the current point, is its velocity within `s`.  Where the curve is not differentiable within `s`
at `t`, or where the derivative within `s` is not unique, both sides are Mathlib's junk value
`0`. -/
theorem derivWithin_extChartAt_comp_curve (hγ : ContinuousWithinAt γ s t) :
    derivWithin (extChartAt I (γ t) ∘ γ) s t = curveVelocityWithin I γ s t := by
  by_cases hd : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t
  · by_cases hs : UniqueDiffWithinAt 𝕜 s t
    · exact (hasDerivWithinAt_extChartAt_comp_curve
        (hasMFDerivWithinAt_curveVelocityWithin hd)).derivWithin hs
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hs,
        curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs]
      -- The zero of `E` and the zero of `TangentSpace I (γ t)` agree by definition.
      rfl
  · -- A continuous curve whose chart reading is differentiable is differentiable as a curve.
    have hchart : ¬ DifferentiableWithinAt 𝕜 (extChartAt I (γ t) ∘ γ) s t := fun h ↦
      hd (hasMFDerivWithinAt_curve_iff.2 ⟨hγ, h.hasDerivWithinAt⟩).mdifferentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt hchart, curveVelocityWithin_apply,
      mfderivWithin_zero_of_not_mdifferentiableWithinAt hd]
    rfl

/-- For a `C²` manifold-valued curve, the second within-derivative of its reading in the chart at
`γ t` is a genuine derivative of the first within-derivative.  This is the regularity needed to
read a second-order equation in coordinates without either `derivWithin` taking its junk value. -/
theorem hasDerivWithinAt_derivWithin_extChartAt_comp_curve
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I 2 γ s t) (hs : UniqueDiffOn 𝕜 s) (ht : t ∈ s) :
    HasDerivWithinAt (derivWithin (extChartAt I (γ t) ∘ γ) s)
      (derivWithin (derivWithin (extChartAt I (γ t) ∘ γ) s) s t) s t := by
  have hchart : ContDiffWithinAt 𝕜 2 (extChartAt I (γ t) ∘ γ) s t :=
    ((contMDiffWithinAt_iff_target.mp hγ).2).contDiffWithinAt
  have hderiv : ContDiffWithinAt 𝕜 1 (derivWithin (extChartAt I (γ t) ∘ γ) s) s t :=
    hchart.derivWithin hs (by norm_num) ht
  exact hderiv.differentiableWithinAt (by norm_num) |>.hasDerivWithinAt

end TauCeti.Manifold

namespace MDifferentiableAt

open Bundle TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {t : 𝕜}

/-- **The manifold chain rule for the velocity of a curve.** If `g` is a curve through a normed
space with velocity `w`, then the velocity of `f ∘ g` is the manifold differential of `f`
applied to `w`. -/
theorem curveVelocity_comp_mfderiv {f : F → M} {g : 𝕜 → F} {w : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F) I f (g t)) (hg : HasDerivAt g w t) :
    curveVelocity I (f ∘ g) t = mfderiv 𝓘(𝕜, F) I f (g t) w := by
  simpa only [curveVelocityWithin_univ, curveVelocity_eq_deriv, hg.deriv] using
    curveVelocityWithin_map hf uniqueDiffWithinAt_univ
      hg.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt

end MDifferentiableAt

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

section Surface

variable {u : 𝕜}

/-- **The velocity of a curve in a family.** The velocity of the curve `f u` of a
family `f : F → 𝕜 → M` is the differential of the uncurried family in the direction of the
curve parameter. -/
theorem curveVelocity_eq_mfderiv_snd {f : F → 𝕜 → M} {u : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t)) :
    curveVelocity I (f u) t =
      mfderiv 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t) ((0 : F), (1 : 𝕜)) :=
  hf.curveVelocity_comp_mfderiv (g := fun r : 𝕜 ↦ (u, r))
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

/-- **The velocity in the first parameter of a family.** The velocity of the curve
`q ↦ f q t` of a family `f : 𝕜 → F → M` is the differential of the uncurried family in the
direction of the first parameter. -/
theorem curveVelocity_eq_mfderiv_fst {f : 𝕜 → F → M} {t : F}
    (hf : MDifferentiableAt 𝓘(𝕜, 𝕜 × F) I (fun z : 𝕜 × F ↦ f z.1 z.2) (u, t)) :
    curveVelocity I (fun q ↦ f q t) u =
      mfderiv 𝓘(𝕜, 𝕜 × F) I (fun z : 𝕜 × F ↦ f z.1 z.2) (u, t) ((1 : 𝕜), (0 : F)) :=
  hf.curveVelocity_comp_mfderiv (g := fun q : 𝕜 ↦ (q, t))
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

end Surface

/-- The velocity of a reparametrized curve is the velocity of the original curve multiplied by
the derivative of the reparametrization. -/
theorem curveVelocityWithin_comp {φ : 𝕜 → 𝕜} {u : Set 𝕜} {c : 𝕜}
    (hφ : HasDerivWithinAt φ c u t) (hmaps : Set.MapsTo φ u s)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s (φ t))
    (hu : UniqueDiffWithinAt 𝕜 u t) :
    curveVelocityWithin I (γ ∘ φ) u t = c • curveVelocityWithin I γ s (φ t) := by
  apply curveVelocityWithin_eq_of_hasMFDerivWithinAt _ hu
  have hcomp := (hasMFDerivWithinAt_curveVelocityWithin hγ).comp t
    hφ.hasFDerivWithinAt.hasMFDerivWithinAt hmaps
  apply hcomp.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  -- The tangent space of the scalar model is definitionally `𝕜`, but exposing that
  -- identification is needed before the two `smulRight` applications can reduce.
  change ((show 𝕜 from z) * c) • curveVelocityWithin I γ s (φ t) =
    (show 𝕜 from z) • (c • curveVelocityWithin I γ s (φ t))
  rw [mul_smul]

/-- The velocity of a reparametrized curve is the velocity of the original curve multiplied by
the derivative of the reparametrization. -/
theorem curveVelocity_comp {φ : 𝕜 → 𝕜} {c : 𝕜} (hφ : HasDerivAt φ c t)
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ (φ t)) :
    curveVelocity I (γ ∘ φ) t = c • curveVelocity I γ (φ t) := by
  simpa only [← curveVelocityWithin_univ] using
    curveVelocityWithin_comp (s := Set.univ) (u := Set.univ) hφ.hasDerivWithinAt
      (Set.mapsTo_univ φ Set.univ) hγ.mdifferentiableWithinAt
      (uniqueDiffOn_univ t (Set.mem_univ t))

/-- On a parameter set which is a neighbourhood of `t`, the restricted velocity is the
unrestricted one. -/
theorem curveVelocityWithin_of_mem_nhds (hs : s ∈ 𝓝 t) :
    curveVelocityWithin I γ s t = curveVelocity I γ t := by
  rw [curveVelocityWithin_apply, curveVelocity_apply, mfderivWithin_of_mem_nhds hs]

/-- A constant curve has zero velocity within any parameter set. -/
@[simp]
theorem curveVelocityWithin_const (x : M) : curveVelocityWithin I (fun _ : 𝕜 ↦ x) s t = 0 := by
  rw [curveVelocityWithin_apply, mfderivWithin_const]
  exact zero_apply _

/-! ### The variation field of a two-parameter family -/

section Variation

variable {F : 𝕜 → 𝕜 → M}

variable (I) in
/-- The **variation field** of a two-parameter family `F : 𝕜 → 𝕜 → M`: the velocity at `s = 0` of
the transverse curve `s ↦ F s t`, a tangent vector at `F 0 t`.  In the classical notation it is
`V(t) = ∂F/∂s (0, t)`. -/
def variationField (F : 𝕜 → 𝕜 → M) (t : 𝕜) : TangentSpace I (F 0 t) :=
  curveVelocity I (fun s ↦ F s t) 0

/-- The defining formula for the variation field. -/
theorem variationField_apply (F : 𝕜 → 𝕜 → M) (t : 𝕜) :
    variationField I F t = curveVelocity I (fun s ↦ F s t) 0 :=
  (rfl)

/-- The variation field as a function of the curve parameter: the unapplied form of
`variationField_apply`. -/
theorem variationField_def (F : 𝕜 → 𝕜 → M) :
    variationField I F = fun t ↦ curveVelocity I (fun s ↦ F s t) 0 :=
  (rfl)

/-- At a parameter where the curves of the family near `s = 0` all pass through the same point,
the variation field vanishes. -/
@[simp]
theorem variationField_eq_zero {t : 𝕜} (h : ∀ᶠ s in 𝓝 (0 : 𝕜), F s t = F 0 t) :
    variationField I F t = 0 := by
  rw [variationField_apply, curveVelocity_apply,
    Filter.EventuallyEq.mfderiv_eq (f := fun _ ↦ F 0 t) h, mfderiv_const]
  exact zero_apply _

end Variation

end TauCeti.Manifold

end

namespace HasMFDerivWithinAt

open TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {x : M} {w : TangentSpace I (γ t)}

/-- Reading a curve in a fixed extended chart converts its within-set velocity to its
coordinate expression. This includes derivatives at interval endpoints. -/
theorem hasDerivWithinAt_extChartAt_comp
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivWithinAt ((extChartAt I x) ∘ γ)
      (tangentCoordChange I (γ t) x (γ t) w) s t := by
  replace hsrc := extChartAt_source I x ▸ hsrc
  have hderiv := TauCeti.Manifold.hasDerivWithinAt_comp_curve
    (mdifferentiableAt_extChartAt (I := I) hsrc) hγ
  convert hderiv using 1
  simp only [mvfderiv]
  rw [(hasMFDerivAt_extChartAt (I := I) hsrc).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hsrc]
  rfl

end HasMFDerivWithinAt

namespace HasMFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {t : 𝕜}

/-- A curve with velocity `w` at time `t`, read in any fixed extended chart containing its value,
has velocity the coordinate expression of `w` in that chart. For an integral curve this says
that, read in the chart, it solves the coordinate equation of the field. -/
theorem hasDerivAt_extChartAt_comp [IsManifold I 1 M] {γ : 𝕜 → M} {x : M}
    {w : TangentSpace I (γ t)} (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivAt ((extChartAt I x) ∘ γ) (tangentCoordChange I (γ t) x (γ t) w) t :=
  (hγ.hasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp hsrc).hasDerivAt Filter.univ_mem

end HasMFDerivAt


