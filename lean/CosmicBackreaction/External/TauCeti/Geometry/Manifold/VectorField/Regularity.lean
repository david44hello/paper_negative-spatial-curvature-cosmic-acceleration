/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorField.Regularity. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Regularity of tangent-bundle-valued maps and directional derivatives

This file records reusable regularity facts for maps into a tangent bundle and for applying the
manifold differential of a function to tangent vectors whose base point varies.

## Main results

* `contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const`: a constant model vector gives a
  smooth section of the tangent bundle of a model space.
* `contMDiff_tangentBundle_mk_zero`: smoothness of the zero tangent vector over a varying point.
* `contMDiff_tangentBundle_mk_constBase`: smoothness of a varying model vector over a fixed point.
* `contMDiff_tangentBundle_mk_modelSpace`: smoothness of a varying model vector over a varying
  point of the model space.
* `ContMDiff.contDiff_tangentBundle_mk_constBase`: a `C^n` function on the tangent bundle is `C^n`
  along each tangent fibre.
* `TauCeti.mdifferentiableAt_mvfderiv_apply`: a directional derivative of a `C²` function
  along a differentiable vector field is differentiable at the point.
* `ContMDiffAt.contMDiffAt_mvfderiv_apply`: applying the differential of a function that is
  `C^n` at a point is `C^m` at every tangent vector over that point, when `m + 1 ≤ n`.
* `ContMDiff.contMDiff_mvfderiv_apply`: applying the differential of a `C^n` function on the
  tangent bundle is `C^m` when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_mvfderiv_apply`: the derivative of a `C^n` function along a `C^m`
  vector field is `C^m` on an open set, when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_mvfderiv_snd_apply`: the partial derivative in the second variable of
  a `C^n` function on a product, along a `C^m` family of tangent vectors, is jointly `C^m` on an
  open set, when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_snd_apply`: the lifted partial differential
  `q ↦ (f q, d(f (q.1, ·))_{q.2} (A q))` of a `C^n` map from a product into a manifold, along a
  `C^m` family of tangent vectors, is `C^m` into the tangent bundle on an open set, when
  `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply`: the lifted directional derivative
  `z ↦ (f z, df_z ξ)` of a `C^n` map from an open subset of a normed space into a manifold is
  `C^m` into the tangent bundle, when `m + 1 ≤ n`.
* `VectorField.mpullbackWithin_extChartAt_symm_apply`: inverse-chart pullbacks are the
  tangent-bundle coordinate expressions of vector fields.
* `VectorField.continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm`: the
  same statement with the trivialization read as a continuous linear map on the fibre.
* `VectorField.eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem`: near any point of the
  chart domain, a vector field is the chart pullback of its inverse-chart pullback.
* `VectorField.mpullbackWithin_extChartAt_symm_self`: at the chart centre, the inverse-chart
  pullback is the value of the field.
* `VectorField.mpullbackWithin_extChartAt_symm_trivializationAt_symm_eventuallyEq`: a vector
  field with constant coordinates in the tangent-bundle trivialization at `x` pulls back to a
  constant field near the chart centre.
* `VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv`: where the model range is a
  neighbourhood, the inverse-chart pullback is the image of the field under the differential of
  the chart.
* `ContMDiffOn.contDiffOn_mpullback_extChartAt_symm`: the inverse-chart pullback of a `C^m` vector
  field is `C^m` on the interior of the chart target, when `m + 1 ≤ n`.
* `ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm`: on a boundaryless model, the
  inverse-chart pullbacks of a jointly `C^m` time-dependent vector field are jointly `C^m`, when
  `m + 1 ≤ n`.
* `VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm`: near the
  chart centre, these pullbacks are the coordinates in the tangent-bundle trivialization.
* `TauCeti.snd_writtenInExtChartAt_eventuallyEq_mpullback_extChartAt_symm`: on a boundaryless
  model, the fibre coordinate of a vector field read in the tangent-bundle chart is its
  inverse-chart pullback.
* `MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm`:
  differentiability of these coordinate expressions without a completeness assumption.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm`: the same within
  `range I` for a vector field differentiable at the point.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem`: the same at
  the chart image of any point of the chart domain, on a `C²` manifold.
* `MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm`: on a boundaryless model,
  these coordinate expressions are differentiable at the chart image of the point.
* `TauCeti.mdifferentiableAt_section_iff_differentiableAt_mpullbackWithin_extChartAt_symm`: on a
  boundaryless model, this differentiability characterizes differentiability of the section.
* `ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm`: `C^n` regularity of
  these coordinate expressions, over any model with corners.
* `HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin`: a curve moving with the velocity of a
  vector field, read in an extended chart containing its value, moves with the coordinate velocity
  of the field.
* `TauCeti.eventually_hasDerivAt_extChartAt_family`: read in the chart at `y`, the points near `y`
  of a family of maps which is the identity at time `t` move with the coordinate velocity of the
  field.
* `TauCeti.fderivWithin_chart_apply_mpullbackWithin`: the chain rule identifies coordinate
  directional derivatives with manifold directional derivatives.
* `TauCeti.eventuallyEq_fderivWithin_chart_apply_mpullbackWithin`: this identification holds near
  the chart centre within the model range.
* `TauCeti.fderivWithin_fderivWithin_chart_apply_mpullbackWithin`: the chart derivative of a
  coordinate directional derivative, applied to a pulled-back field, is the manifold
  directional derivative of the directional derivative.
* `TauCeti.mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt` and its `At` and `On`
  forms: a vector field on a normed space is differentiable in the manifold sense exactly when it
  is differentiable as a map of the space.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n m : ℕ∞ω}

section TangentBundleInputs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The zero tangent vector over a smoothly varying manifold point varies smoothly. -/
theorem contMDiff_tangentBundle_mk_zero {f : N → M} (hf : ContMDiff J I n f) :
    ContMDiff J I.tangent n
      (fun p => TotalSpace.mk' E (f p) 0 : N → TangentBundle I M) :=
  (contMDiff_zeroSection 𝕜 (TangentSpace I : M → Type _)).comp hf

/-- A model-space vector placed in the tangent fiber over a fixed point varies smoothly. -/
theorem contMDiff_tangentBundle_mk_constBase {v : N → E}
    (hv : ContMDiff J 𝓘(𝕜, E) n v) (x : M) :
    ContMDiff J I.tangent n
      (fun p => TotalSpace.mk' E x (v p) : N → TangentBundle I M) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, (hv p).congr_of_eventuallyEq ?_⟩
  filter_upwards with q
  rw [TangentBundle.trivializationAt_apply]
  -- Both fibers are over `x`, so their coordinate change is the identity on the model space.
  change tangentCoordChange I x x x (v q) = v q
  exact tangentCoordChange_self (mem_extChartAt_source x)

end TangentBundleInputs

/-- If `f` is `C^n` at a point, its differential evaluated on tangent vectors is `C^m` at
every vector over that point, provided `m + 1 ≤ n`. -/
theorem ContMDiffAt.contMDiffAt_mvfderiv_apply {f : M → F} {p : TangentBundle I M}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f p.proj) (hmn : m + 1 ≤ n) :
    ContMDiffAt I.tangent 𝓘(𝕜, F) m
      (fun q : TangentBundle I M ↦ mvfderiv I f q.proj q.snd) p := by
  have h := (contMDiff_snd_tangentBundle_modelSpace F 𝓘(𝕜, F) (n := m)).contMDiffAt.comp p
    (hf.contMDiffAt_tangentMap hmn)
  -- `NormedSpace.fromTangentSpace` is definitionally the identity on `F`, identifying
  -- `TangentSpace 𝓘(𝕜, F) (f q.1)` with `F` in the equality below.
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f q.proj q.snd).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans tangentMap_snd.symm)

/-- The map that applies the differential of a `C^n` function to tangent vectors is `C^m` on the
tangent bundle when `m + 1 ≤ n`. -/
theorem ContMDiff.contMDiff_mvfderiv_apply {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) n f)
    (hmn : m + 1 ≤ n) :
    ContMDiff I.tangent 𝓘(𝕜, F) m
      (fun p : TangentBundle I M => mvfderiv I f p.proj p.snd) :=
  fun p ↦ (hf p.proj).contMDiffAt_mvfderiv_apply hmn

/-- The derivative of a `C^n` function along a `C^m` vector field is `C^m` on an open set, when
`m + 1 ≤ n`. This is the set-local form of `ContMDiff.contMDiff_mvfderiv_apply`: only the germ of
`f` on the open set `s` enters, so it applies to functions built from sections that are smooth on
a chart domain only. It is the open-set case of `ContMDiffOn.mvfderivWithin`. -/
theorem ContMDiffOn.contMDiffOn_mvfderiv_apply {f : M → F} {s : Set M}
    {A : Π y : M, TangentSpace I y}
    (hf : ContMDiffOn I 𝓘(𝕜, F) n f s) (hs : IsOpen s)
    (hA : ContMDiffOn I I.tangent m (fun y ↦ (TotalSpace.mk' E y (A y) : TangentBundle I M)) s)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn I 𝓘(𝕜, F) m (fun y ↦ mvfderiv I f y (A y)) s :=
  fun y hy ↦
    ((hf.contMDiffAt (hs.mem_nhds hy)).contMDiffAt_mvfderiv_apply hmn).comp_contMDiffWithinAt
      y (hA y hy)

section Partial

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- The partial derivative in the second variable of a `C^n` function on a product, applied to a
`C^m` family of tangent vectors, is jointly `C^m` on an open set, when `m + 1 ≤ n`. For a
parameter manifold `N`, this is the joint regularity of the derivative along `M` of a family of
functions on `M`, as the parameter varies. -/
theorem ContMDiffOn.contMDiffOn_mvfderiv_snd_apply {f : N × M → F} {W : Set (N × M)}
    {A : Π q : N × M, TangentSpace I q.2}
    (hf : ContMDiffOn (J.prod I) 𝓘(𝕜, F) n f W) (hW : IsOpen W)
    (hA : ContMDiffOn (J.prod I) I.tangent m
      (fun q ↦ (TotalSpace.mk' E q.2 (A q) : TangentBundle I M)) W)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn (J.prod I) 𝓘(𝕜, F) m (fun q ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (A q)) W := by
  -- The tangent vector `(0, A q)` to the product, which has no component along `N`.
  have hlift : ContMDiffOn (J.prod I) (J.prod I).tangent m
      (fun q ↦ (equivTangentBundleProd J N I M).symm (⟨q.1, 0⟩, ⟨q.2, A q⟩)) W :=
    contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst).contMDiffOn.prodMk hA)
  refine (hf.contMDiffOn_mvfderiv_apply hW hlift hmn).congr fun q hq ↦ ?_
  have hfq : MDifferentiableAt (J.prod I) 𝓘(𝕜, F) f q :=
    ((hf q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by simp) hmn))
  -- Currying fixes `q.1`; the second-factor inclusion sends `A q` to `(0, A q)`.
  exact congrArg (· (A q)) (TauCeti.mvfderiv_curry_right q.1 q.2 hfq)

end Partial

/-- **The lifted directional derivative of a `C^(m+1)` map is `C^m`.** If `f` is `C^n` on an open
set `U` of a normed space and `m + 1 ≤ n`, then for every fixed direction `ξ` the map
`z ↦ (f z, df_z ξ)` into the tangent bundle is `C^m` on `U`.  This is the regularity input for
composing `df_z ξ` with `C^m` maps on the tangent bundle, such as a Riemannian metric. -/
theorem ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply {f : F → M} {U : Set F}
    (hf : ContMDiffOn 𝓘(𝕜, F) I n f U) (hmn : m + 1 ≤ n) (hU : IsOpen U) (ξ : F) :
    ContMDiffOn 𝓘(𝕜, F) I.tangent m
      (fun z ↦ TotalSpace.mk' E (f z) (mfderiv 𝓘(𝕜, F) I f z ξ)) U := by
  -- restrict the bundled derivative `ContMDiffOn.contMDiffOn_tangentMapWithin` to the constant
  -- section `z ↦ (z, ξ)` of `TF = F × F`; the within-set derivative is the unrestricted one
  -- because `U` is open
  have hconst : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, F).tangent m
      (fun z : F ↦ (TotalSpace.mk' F z ξ : TangentBundle 𝓘(𝕜, F) F)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : F ↦ ξ)).2 contDiff_const
  have hcomp := (hf.contMDiffOn_tangentMapWithin hmn hU.uniqueMDiffOn).comp hconst.contMDiffOn
    (fun z hz ↦ hz)
  refine hcomp.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU hz]

open Filter
open scoped Topology

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

namespace TauCeti

section ChartDirectionalDerivatives

open VectorField

/-- In inverse-chart coordinates, applying the differential to the pullback of a vector field
agrees with the manifold directional derivative. -/
theorem fderivWithin_chart_apply_mpullbackWithin
    {p : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (fderivWithin 𝕜 (p ∘ (extChartAt I x).symm) (Set.range I) z)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z) =
      mvfderiv I p ((extChartAt I x).symm z) (U ((extChartAt I x).symm z)) := by
  by_cases hpz : MDiffAt p ((extChartAt I x).symm z)
  swap
  · -- off differentiability both sides vanish, by the junk-value conventions
    have hsrc : (extChartAt I x).symm z ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hz
    have hnd : ¬ DifferentiableWithinAt 𝕜 (p ∘ (extChartAt I x).symm) (Set.range I) z := by
      rwa [mdifferentiableAt_iff_source_of_mem_source (x := x)
        (by simpa only [extChartAt_source] using hsrc), (extChartAt I x).right_inv hz,
        mdifferentiableWithinAt_iff_differentiableWithinAt] at hpz
    have h0 : mfderiv% p ((extChartAt I x).symm z) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hpz
    rw [fderivWithin_zero_of_not_differentiableWithinAt hnd, mvfderiv, h0,
      ContinuousLinearMap.comp_zero]
    exact zero_apply _
  -- `TangentSpace I _` is definitionally the model space `E`; no public rewrite lemma exposes the
  -- coordinate composition in the form needed by the chain rule.
  suffices h : (mfderiv[Set.range I] (p ∘ (extChartAt I x).symm) z)
      ((mfderiv[Set.range I] (extChartAt I x).symm z).inverse
        (U ((extChartAt I x).symm z))) =
      (mfderiv% p ((extChartAt I x).symm z)) (U ((extChartAt I x).symm z)) by
    rw [mfderivWithin_eq_fderivWithin] at h
    exact h
  have hunique : UniqueMDiffAt[Set.range I] z := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range x hz)
  rw [mfderiv_comp_mfderivWithin
    (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
    (f := (extChartAt I x).symm) (g := p) (s := Set.range I) z hpz
    (mdifferentiableWithinAt_extChartAt_symm hz) hunique]
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg (mfderiv% p ((extChartAt I x).symm z))
    ((isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _)

/-- Near the chart centre within the model range, the coordinate directional derivative
agrees with the manifold directional derivative composed with the inverse chart. -/
theorem eventuallyEq_fderivWithin_chart_apply_mpullbackWithin
    {f : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} :
    (fun z ↦ (fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) z)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z)) =ᶠ[
      𝓝[Set.range I] (extChartAt I x x)]
    (fun y ↦ mvfderiv I f y (U y)) ∘ (extChartAt I x).symm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  exact fderivWithin_chart_apply_mpullbackWithin hz

end ChartDirectionalDerivatives

end TauCeti

end

namespace TauCeti

section DirectionalDerivative

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Let `f` be a vector-valued function that is `C^n` at `x` with `n ≥ 2`, and let `U` be a vector
field differentiable at `x`. Then the directional derivative `y ↦ df_y (U y)` is differentiable
at `x`. -/
theorem mdifferentiableAt_mvfderiv_apply
    {f : M → F} {U : ∀ y : M, TangentSpace I y} {x : M}
    (hf : CMDiffAt n f x) (hn : 2 ≤ n)
    (hU : MDiffAt (fun y ↦ (U y : TangentBundle I M)) x) :
    MDiffAt (fun y ↦ mvfderiv I f y (U y)) x := by
  exact ((ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (U x : TangentBundle I M)) (m := 1) hf
    (by norm_num; exact hn)).mdifferentiableAt one_ne_zero).comp x hU

open VectorField in
/-- The chart derivative of the directional derivative `y ↦ mvfderiv I f y (U y)`, applied to the
pulled-back field `V`, is the manifold counterpart `mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x`
applied to `V x`. -/
theorem fderivWithin_fderivWithin_chart_apply_mpullbackWithin {f : M → F}
    {U V : ∀ x : M, TangentSpace I x} {x : M} :
    fderivWithin 𝕜 (fun z ↦ fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z))
      (Set.range I) (extChartAt I x x)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (Set.range I) (extChartAt I x x)) =
      mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x (V x) := by
  rw [(TauCeti.eventuallyEq_fderivWithin_chart_apply_mpullbackWithin (I := I) (U := U)
    (f := f) (x := x)).fderivWithin_eq (by
      simpa only [Function.comp_apply, extChartAt_to_inv] using
        TauCeti.fderivWithin_chart_apply_mpullbackWithin
          (I := I) (p := f) (U := U) (mem_extChartAt_target x))]
  have h := TauCeti.fderivWithin_chart_apply_mpullbackWithin
    (I := I) (p := fun y ↦ mvfderiv I f y (U y)) (U := V) (mem_extChartAt_target x)
  rw [extChartAt_to_inv] at h
  exact h

end DirectionalDerivative

end TauCeti
