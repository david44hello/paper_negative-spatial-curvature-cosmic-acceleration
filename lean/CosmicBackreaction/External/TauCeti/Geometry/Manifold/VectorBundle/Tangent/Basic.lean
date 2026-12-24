/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Tangent-bundle trivializations, coordinate changes on `T(TM)`, and open submanifolds

The canonical tangent-bundle trivialization at a point `x` is built from the chart at `x`, so on
the fibre over `x` itself it is the identity.  This file records that fact in both directions, and
notes that reading a tangent vector through the preferred trivializations of two charts is the
tangent coordinate change between them, which is `C^n` in the base point. Consequently the
differential of the preferred chart at `x` undoes the extension `FiberBundle.extend` of a tangent
vector at `x`, so differentiating a function along that extension near `x` is differentiating its
coordinate expression.

It then computes the coordinate changes of the tangent bundle of the tangent bundle: a tangent
vector `(u, w)` to `TM` at a point with `x`-coordinates `u`, read in the tangent-bundle chart
centred at the zero vector over `x₀`, has base component the tangent coordinate change of `u`, and
fibre component the product-rule sum of the derivative of that coordinate change in the base point
and the coordinate change applied to `w`.  This is the transformation law obeyed by a second-order
vector field on `TM`, such as a geodesic spray, when it is carried between tangent-bundle charts.
On a boundaryless manifold the change of charts of `TM` itself is `(q, u) ↦ (φ q, Dφ_q u)`, for
the change of base charts `φ`.

It then identifies the tangent spaces of an open submanifold with those of its ambient manifold
and shows that, near each point, the inverse tangent-bundle trivializations agree under that
identification.

It then identifies the tangent space of a product manifold with the product of the tangent
spaces of the factors and shows that differentials of product maps act componentwise.
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic` treats product tangent coordinate
changes and trivializations. For disjoint unions see
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.Sum`.

## Main results

* `TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source` and
  `TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet`: the source of the extended chart
  at `x`, and the image of its target under the inverse chart, lie in the base set of the
  canonical trivialization at `x`.
* `TangentBundle.chartFrame`: the canonical tangent trivialization of the intrinsic chart source
  at its centre, which covers the whole source
  (`TangentBundle.trivializationAt_chartSource_baseSet`).
* `TangentBundle.trivializationAt_snd_eq_tangentCoordChange`: the fibre coordinate at `x` of a
  vector at `y` is the tangent coordinate change from the chart at `y` to the chart at `x`, applied
  to that vector, and `TangentBundle.coe_chartAt_snd` is the same statement for the chart of the
  tangent bundle at a vector.
* `TangentBundle.mdifferentiableAt_trivializationAt_symm_apply` and
  `TangentBundle.trivializationAt_symm_apply_self`: a vector field with constant coordinates in
  the canonical trivialization at `x` is differentiable at `x` and takes the value `u` there.
* `TauCeti.Manifold.mfderiv_atlas_eq_continuousLinearMapAt`: the derivative of an atlas chart
  is the actual continuous linear map of its tangent-core trivialization.
* `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self` and
  `TauCeti.Manifold.symmL_trivializationAt_self`: the canonical trivialization at `x` and its
  inverse act as the identity on the fibre over `x`.
* `TauCeti.Manifold.extChartAt_tangent_self_snd`: in the tangent-bundle chart at `v`, the fibre
  coordinate of `v` is `v` itself.
* `TangentBundle.extChartAt_modelSpace_apply` and `TangentBundle.extChartAt_modelSpace_symm_apply`:
  the charts of the tangent bundle of a model space `E` identify `w ∈ T_q E` with `(q, w)`.
* `TauCeti.Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd`: a point with coordinates `y` in
  the tangent-bundle chart at `v` lies over the base set of the trivialization at `v.proj`, with
  fibre coordinate `y.2` there.
* `TauCeti.Manifold.extend_eq_trivializationAt_symm`: the extension of a tangent vector `w` at `x`
  is the vector field with constant coordinates `w` in the canonical trivialization at `x`.
* `TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq`: a field of linear maps read in the tangent
  coordinates of a point with the same base points is unchanged, and
  `TauCeti.Manifold.inCoordinates_tangentSpace_self` is the same statement for a single map;
  `TauCeti.Manifold.inCoordinates_tangentSpace_congr` replaces the target base points by equal
  points.
* `TauCeti.Manifold.localFrame_trivializationAt_self`: consequently its local frame at `x` is the
  chosen basis of the model space.
* `TauCeti.Manifold.inverse_mfderiv_extChartAt`: the inverse of the differential of an extended
  chart is the inverse of the canonical tangent-bundle trivialization at its centre.
* `TauCeti.Manifold.mfderiv_extChartAt_extend`: the differential of the preferred chart at `x`
  sends the extension `FiberBundle.extend E w` of a tangent vector at `x` back to `w`.
* `TauCeti.Manifold.mvfderiv_extend_eventuallyEq`: consequently, near `x`, differentiating a
  function along that extension is differentiating its coordinate expression along `w`.
* `TauCeti.Manifold.contDiffOn_tangentCoordChange`: the tangent coordinate change between the
  charts at two points is `C^n` on the overlap of their sources, read in the chart at the first
  point.
* `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm`: the coordinate expression, in the
  preferred trivialization at `a` and through the inverse extended chart, of a `C^n` tangent
  vector field is `C^n`.
* `TauCeti.Manifold.contMDiffAt_tangentCoordChange`: that coordinate change is `C^n` at the base
  point of its first chart, as a map of manifolds into the linear endomorphisms of the model
  space.
* `TauCeti.Manifold.extChartAt_tangent_eq_fderiv` and
  `TauCeti.Manifold.extChartAt_tangent_symm_eventuallyEq`: on a boundaryless manifold, the change
  of tangent-bundle charts is `(q, u) ↦ (φ q, Dφ_q u)` for the change of base charts `φ`.
* `TauCeti.Manifold.tangentCoordChange_tangent_apply`: the coordinate-change formula on the
  tangent bundle of the tangent bundle.
* `TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange`: reading a tangent vector through the
  preferred trivializations of two charts is the tangent coordinate change between them.
* `TauCeti.Manifold.tangentCoordChange_toMatrix`: in a finite basis, this coordinate change is the
  change-of-basis matrix between the corresponding chart-local frames.
* `TauCeti.Manifold.tangentSpaceOpenEquiv`: the canonical continuous linear equivalence between
  the tangent space of an open submanifold and the ambient tangent space.
* `TauCeti.Manifold.mfderiv_subtype_val`: the differential of the inclusion is the canonical
  tangent-space equivalence, it is injective (`TauCeti.Manifold.mfderiv_subtype_val_injective`),
  and the inclusion of nested open submanifolds has the identity of the model space as its
  differential (`TauCeti.Manifold.mfderiv_inclusion_apply`, and
  `TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply` under `tangentSpaceOpenEquiv`).
* `TauCeti.Manifold.tangentMap_subtype_val`: the tangent map of the inclusion under this
  equivalence.
* `TauCeti.Manifold.mvfderiv_subtype_val_apply` and
  `TauCeti.Manifold.injective_mvfderiv_subtype_val`: for an open subset of a normed space, the
  derivative of the inclusion, read in the normed space, fixes each tangent vector.
* `TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq`: the differential of a map between open
  submanifolds is that of any ambient map it restricts; in particular one is the identity exactly
  when the other is (`TauCeti.Manifold.mfderiv_eq_id_iff_of_comp_subtype_val`).
* `TauCeti.Manifold.instT2SpaceTangentBundleModelSpace`: a model space has a Hausdorff tangent
  bundle. It is an instance in the `TauCeti` scope, for model spaces `H` whose Hausdorffness is
  not already an instance; over a Hausdorff manifold the tangent bundle is Hausdorff by the general
  instance `TauCeti.FiberBundle.t2Space_totalSpace`.
* `TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq`: near a point, the
  inverse tangent-bundle trivializations agree through this equivalence.
* `TauCeti.Manifold.restrictOpenTangentSpaceBilinear`: restriction of a field of bilinear maps on
  the tangent spaces to an open submanifold, and
  `TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear`: restriction preserves `C^n`
  regularity.
* `TauCeti.Manifold.tangentSpaceProdEquiv`: the canonical continuous linear equivalence between
  the tangent space of a product and the product of the tangent spaces, and
  `TauCeti.Manifold.mk_tangentSpaceProdEquiv_symm`: a point of the tangent bundle of a product is
  the image of the pair of its components under Mathlib's `equivTangentBundleProd`.
* `TauCeti.Manifold.mfderiv_prodMap_apply`: differentials of product maps act componentwise
  under this equivalence.
* `TauCeti.Manifold.isInvertible_mfderiv_prodMap`: the differential of a product map is invertible
  where the differentials of both factors are, and
  `TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_right` is the case `(x, y) ↦ (f x, y)`.
* `TauCeti.Manifold.contMDiff_prod_right_comm` and
  `TauCeti.Manifold.isInvertible_mfderiv_prod_right_comm`: the map `((x, y), z) ↦ ((x, z), y)`
  exchanging the last two factors of a triple product is smooth with invertible differential;
  `TauCeti.Manifold.hasMFDerivAt_prod_right_comm` and
  `TauCeti.Manifold.mfderiv_prod_right_comm_apply` compute that differential as the same exchange
  of the components of a tangent vector.
* `TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMap_id` and
  `TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_left`: the differential of `(x, t) ↦ (x, φ t)`
  on `M × 𝕜` multiplies the `𝕜`-component by `φ' t`, so it is invertible where `φ' t ≠ 0`.
* `TauCeti.Manifold.tangentEndomorphismOfModel`: a `Cⁿ` field of continuous linear maps on a
  normed space is a `Cⁿ` section of the tangent endomorphism bundle of the model manifold.
-/

public section

open Bundle Filter Manifold Module Set TopologicalSpace
open scoped Bundle Manifold Topology ContDiff

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section BasePoint

variable [IsManifold I 1 M]

/-- Read in the canonical trivialization at `x`, a tangent vector at `x` itself is its own
coordinate vector: the trivialization is built from the chart at `x`, whose transition function
with itself has derivative the identity. -/
@[simp]
theorem continuousLinearMapAt_trivializationAt_self (x : M) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- The inverse form of `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self`: over its
own base point, the inverse of the canonical trivialization is the identity. -/
@[simp]
theorem symmL_trivializationAt_self (x : M) (v : E) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 x v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- The extension `FiberBundle.extend E w` of a tangent vector `w` at `x` is the vector field with
constant coordinates `w` in the canonical trivialization of the tangent bundle at `x`. -/
theorem extend_eq_trivializationAt_symm {x : M} (w : TangentSpace I x) :
    FiberBundle.extend E w = fun y ↦ (trivializationAt E (TangentSpace I) x).symm y w := by
  have hw : (trivializationAt E (TangentSpace I) x ⟨x, w⟩).2 = w := by
    rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt' x)]
    exact continuousLinearMapAt_trivializationAt_self x w
  funext y
  simp only [FiberBundle.extend, hw]

/-- The vector field with constant coordinates `u` in the trivialization of the tangent bundle at
`x` is differentiable at `x`. -/
theorem _root_.TangentBundle.mdifferentiableAt_trivializationAt_symm_apply (x : M) (u : E) :
    MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u :
      Π y : M, TangentSpace I y)) x := by
  have h := FiberBundle.mdifferentiableAt_extend (I := I) (V := TangentSpace I) (x := x) E u
  rwa [extend_eq_trivializationAt_symm (I := I) (x := x) u] at h

/-- The differential of the extended chart at `x₀`, at a point `x` of its source, is inverted by
the inverse of the canonical tangent-bundle trivialization at `x₀`.  This is the inverse form of
`TangentBundle.symmL_trivializationAt`. -/
theorem inverse_mfderiv_extChartAt (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    (mfderiv% (extChartAt I x₀) x).inverse =
      (trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x := by
  rw [ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx),
    ← TangentBundle.symmL_trivializationAt (by simpa using hx)]

end BasePoint

section TangentChart

/-- The tangent coordinate change between the charts at `x` and `y` is `C^n` at `x`, as a map of
manifolds into the continuous linear endomorphisms of the model space. -/
theorem contMDiffAt_tangentCoordChange {n : ℕ∞ω} [IsManifold I (n + 1) M] {x y : M}
    (hy : x ∈ (extChartAt I y).source) :
    haveI : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
    ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E) n (tangentCoordChange I x y) x :=
  ((tangentBundleCore.isContMDiff (I := I) (M := M) (n := n)).contMDiffOn_coordChange
    (achart H x) (achart H y)).contMDiffAt (by
      simp only [tangentBundleCore_baseSet, coe_achart, ← extChartAt_source I]
      exact Filter.inter_mem (extChartAt_source_mem_nhds x) (extChartAt_source_mem_nhds' hy))

/-! ### Coordinate changes on the tangent of the tangent bundle -/

/-- A point of `TM` in the common domain of the tangent charts at `z` and `q` is sent by the
change from the chart at `z` to the chart at `q` to the pair consisting of the base coordinate
change and the fibre coordinate change. -/
private theorem extChartAt_tangent_symm_trans_eq [IsManifold I 1 M] (z q : TangentBundle I M)
    {a : E × E}
    (ha : a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source) :
    extChartAt I.tangent q ((extChartAt I.tangent z).symm a) =
      (extChartAt I q.proj ((extChartAt I z.proj).symm a.1),
        tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2) := by
  change a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source at ha
  let b := (extChartAt I.tangent z).symm a
  have ha_target : a ∈ (extChartAt I.tangent z).target := ha.1
  have hbzT : b ∈ (extChartAt I.tangent z).source :=
    (extChartAt I.tangent z).map_target ha_target
  have hbqT : b ∈ (extChartAt I.tangent q).source := ha.2
  have hbz : b.proj ∈ (extChartAt I z.proj).source := by
    rw [extChartAt_source] at hbzT ⊢
    exact (TangentBundle.mem_chart_source_iff b z).1 hbzT
  have hbq : b.proj ∈ (extChartAt I q.proj).source := by
    rw [extChartAt_source] at hbqT ⊢
    exact (TangentBundle.mem_chart_source_iff b q).1 hbqT
  have hright : extChartAt I.tangent z b = a :=
    (extChartAt I.tangent z).right_inv ha_target
  -- A tangent-bundle chart is a product of the base chart and the fibre coordinate change.
  -- Projecting `hright` exposes those two definitional components.
  have hbase : extChartAt I z.proj b.proj = a.1 := by
    have h := congrArg Prod.fst hright
    change extChartAt I z.proj b.proj = a.1 at h
    exact h
  have hfiber : tangentCoordChange I b.proj z.proj b.proj b.snd = a.2 := by
    have h := congrArg Prod.snd hright
    change tangentCoordChange I b.proj z.proj b.proj b.snd = a.2 at h
    exact h
  have hy : (extChartAt I z.proj).symm a.1 = b.proj := by
    rw [← hbase]
    exact (extChartAt I z.proj).left_inv hbz
  have hsecond : (extChartAt I.tangent q b).2 =
      tangentCoordChange I z.proj q.proj b.proj a.2 := by
    rw [← hfiber]
    have hcomp := tangentCoordChange_comp (I := I) (w := b.proj) (x := z.proj)
      (y := q.proj) (z := b.proj) (v := b.snd)
      ⟨⟨mem_extChartAt_source b.proj, hbz⟩, hbq⟩
    -- The domain and codomain tangent spaces are modelled by `E`; expose that representation to
    -- apply the coordinate-change composition theorem.
    change tangentCoordChange I b.proj q.proj b.proj b.snd = _
    exact hcomp.symm
  -- Compare the two product coordinates separately.
  apply Prod.ext
  · change extChartAt I q.proj b.proj = extChartAt I q.proj ((extChartAt I z.proj).symm a.1)
    rw [hy]
  · change (extChartAt I.tangent q b).2 =
      tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2
    simpa only [hy] using hsecond

private theorem tangentCoordChange_tangent_eventuallyEq [IsManifold I 1 M] {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : E) :
    ((extChartAt I.tangent (TotalSpace.mk' E x₀ 0) : TangentBundle I M → E × E) ∘
        (extChartAt I.tangent (TotalSpace.mk' E x
          ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u))).symm) =ᶠ[nhdsWithin
          (extChartAt I.tangent
            (TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u))
            (TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u)))
            (range I.tangent)]
      fun a ↦
        let y := (extChartAt I x).symm a.1
        (extChartAt I x₀ y, tangentCoordChange I x x₀ y a.2) := by
  let z : TangentBundle I M :=
    TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u)
  let q : TangentBundle I M := TotalSpace.mk' E x₀ 0
  let p := extChartAt I.tangent z z
  let G := (extChartAt I.tangent q : TangentBundle I M → E × E) ∘
    (extChartAt I.tangent z).symm
  let T : E × E → E × E := fun a ↦
    let y := (extChartAt I x).symm a.1
    (extChartAt I x₀ y, tangentCoordChange I x x₀ y a.2)
  -- There is no rewriting lemma that folds the four local abbreviations in this `EventuallyEq`;
  -- expose their definitional expansion so the chart-source argument can use the shorter names.
  change G =ᶠ[nhdsWithin p (range I.tangent)] T
  have hz : z ∈ (chartAt (ModelProd H E) z).source := mem_chart_source _ _
  have hzq : z ∈ (chartAt (ModelProd H E) q).source := by
    rw [TangentBundle.mem_chart_source_iff (I := I) (M := M)]
    rw [← extChartAt_source I x₀]
    exact hx₀
  have hN := (I.tangent.extendCoordChange_source_mem_nhdsWithin'
    (e := chartAt (ModelProd H E) z) (e' := chartAt (ModelProd H E) q) hz hzq)
  filter_upwards [hN] with a ha
  exact extChartAt_tangent_symm_trans_eq z q ha

private theorem fderivWithin_tangentCoordChange_tangent_model [IsManifold I 2 M] {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u w : E) :
    (fderivWithin 𝕜 (fun a : E × E ↦
        (extChartAt I x₀ ((extChartAt I x).symm a.1),
          tangentCoordChange I x x₀ ((extChartAt I x).symm a.1) a.2))
      (range I ×ˢ univ) (extChartAt I x x, u)) (u, w) =
      (tangentCoordChange I x x₀ x u,
        mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y u) x
            ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u) +
          tangentCoordChange I x x₀ x w) := by
  let a₀ := extChartAt I x x
  let F : E → E := fun a ↦ extChartAt I x₀ ((extChartAt I x).symm a)
  let C : E → E →L[𝕜] E := fun a ↦ tangentCoordChange I x x₀ ((extChartAt I x).symm a)
  have ha₀ : a₀ ∈ ((extChartAt I x).symm ≫ extChartAt I x₀).source := by
    rw [PartialEquiv.trans_source]
    exact ⟨(extChartAt I x).map_source (mem_extChartAt_source x), by
      -- `PartialEquiv.trans_source` leaves this as preimage membership; there is no chart lemma
      -- rewriting that wrapper, so expose its defining application before using
      -- `extChartAt_to_inv`.
      change (extChartAt I x).symm a₀ ∈ (extChartAt I x₀).source
      simpa only [a₀, extChartAt_to_inv] using hx₀⟩
  have hF : DifferentiableWithinAt 𝕜 F (range I) a₀ :=
    (contDiffWithinAt_ext_coord_change x₀ x ha₀).differentiableWithinAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  -- Normalize `2` to the `1 + 1` instance expected by `contMDiffAt_tangentCoordChange` below.
  let hI₂ : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
  have hCMD : MDifferentiableAt I 𝓘(𝕜, E →L[𝕜] E)
      (tangentCoordChange I x x₀) x :=
    (@contMDiffAt_tangentCoordChange 𝕜 _ E _ _ H _ I M _ _ 1 hI₂ x x₀ hx₀).mdifferentiableAt
      one_ne_zero
  have hC : DifferentiableWithinAt 𝕜 C (range I) a₀ := by
    have h := (mdifferentiableAt_iff (tangentCoordChange I x x₀) x).1 hCMD |>.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe] at h
    -- With a model-space target, `writtenInExtChartAt` reduces to `C`; expose that reduction so
    -- the ordinary differentiability statement can be reused below.
    change DifferentiableWithinAt 𝕜 C (range I) a₀ at h
    exact h
  have huniqBase : UniqueDiffWithinAt 𝕜 (range I) a₀ := I.uniqueDiffWithinAt_image
  change (fderivWithin 𝕜 (fun a : E × E ↦ (F a.1, C a.1 a.2))
    (range I ×ˢ univ) (a₀, u)) (u, w) = _
  rw [TauCeti.fderivWithin_prodMk_fst_clm_apply_snd hF hC huniqBase]
  simp only [C, a₀, extChartAt_to_inv]
  have hFderiv : fderivWithin 𝕜 F (range I) a₀ = tangentCoordChange I x x₀ x := by
    rw [tangentCoordChange_def]
    rfl
  rw [hFderiv]
  have hMDu : MDifferentiableAt I 𝓘(𝕜, E)
      (fun y ↦ tangentCoordChange I x x₀ y u) x :=
    hCMD.clm_apply mdifferentiableAt_const
  have hCuDeriv := fderivWithin_clm_apply huniqBase hC
    (differentiableWithinAt_const (c := u))
  have hCuDerivApp := congrArg (fun L : E →L[𝕜] E ↦ L u) hCuDeriv
  have hMv : mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y u) x
      ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u) =
      fderivWithin 𝕜 C (range I) a₀ u u := by
    rw [hMDu.mvfderiv, symmL_trivializationAt_self]
    -- The manifold derivative is now the derivative of the model-space function `a ↦ C a u`.
    change fderivWithin 𝕜 (fun a ↦ C a u) (range I) a₀ u = _
    simpa [fderivWithin_const_apply] using hCuDerivApp
  rw [hMv]

/-- The tangent coordinate change on `TM` sends the tangent vector `(v, w)` at `u ∈ TₓM` to the
derivative of the base coordinate change together with the product-rule expression for the fibre
coordinate, where `v` is the coordinate of `u` in the preferred trivialization at `x`. The target
chart is centred at the zero vector over `x₀`. -/
theorem tangentCoordChange_tangent_apply [IsManifold I 2 M] {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) (w : E) :
    let v := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x u
    tangentCoordChange I.tangent
        (TotalSpace.mk' E x u)
        (TotalSpace.mk' E x₀ 0)
        (TotalSpace.mk' E x u) (v, w) =
      (tangentCoordChange I x x₀ x v,
        mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y v) x u +
          tangentCoordChange I x x₀ x w) := by
  dsimp only
  let v : E := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x u
  -- Fold the repeated preferred-chart reading of `u` into the local model coordinate `v`.
  change tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
      (TotalSpace.mk' E x u) (v, w) =
    (tangentCoordChange I x x₀ x v,
      mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y v) x u +
        tangentCoordChange I x x₀ x w)
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have huv : (trivializationAt E (TangentSpace I) x).symmL 𝕜 x v = u :=
    (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt hx u
  rw [← huv]
  let z : TangentBundle I M :=
    TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x v)
  let q : TangentBundle I M := TotalSpace.mk' E x₀ 0
  let p := extChartAt I.tangent z z
  let G := (extChartAt I.tangent q : TangentBundle I M → E × E) ∘
    (extChartAt I.tangent z).symm
  let T : E × E → E × E := fun a ↦
    let y := (extChartAt I x).symm a.1
    (extChartAt I x₀ y, tangentCoordChange I x x₀ y a.2)
  have hGT : G =ᶠ[nhdsWithin p (range I.tangent)] T := by
    simpa only [z, q, p, G, T] using
      tangentCoordChange_tangent_eventuallyEq (I := I) (M := M) hx₀ v
  rw [tangentCoordChange_def]
  -- By definition, a tangent coordinate change is the derivative of the extended chart change.
  change fderivWithin 𝕜 G (range I.tangent) p (v, w) = _
  have hp_mem : p ∈ range I.tangent :=
    (extChartAt_target_subset_range z) ((extChartAt I.tangent z).map_source
      (mem_extChartAt_source z))
  rw [hGT.fderivWithin_eq (hGT.self_of_nhdsWithin hp_mem)]
  have hpcoord : p = (extChartAt I x x, v) := by
    apply Prod.ext
    · rfl
    · change tangentCoordChange I x x x
          ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x v) = v
      rw [symmL_trivializationAt_self]
      exact tangentCoordChange_self (I := I) (M := M) (mem_extChartAt_source x)
  rw [hpcoord, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ 𝓘(𝕜, E)]
  exact fderivWithin_tangentCoordChange_tangent_model hx₀ v w

section TangentReading

variable [IsManifold I 1 M]

/-- The reading map of the preferred trivialization centred at `x₀` sends the tangent vector at
`y` whose `x`-coordinates are `u` to its `x₀`-coordinates. -/
theorem continuousLinearMapAt_symmL_coordChange {x x₀ y : M}
    (hyx : y ∈ (chartAt H x).source) (hyx₀ : y ∈ (chartAt H x₀).source) (u : E) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 y
        ((trivializationAt E (TangentSpace I) x).symmL 𝕜 y u)
      = tangentCoordChange I x x₀ y u := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (I := I) (b₀ := x) (b := y) hyx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (b₀ := x₀) (b := y)
      hyx₀]
  simp only [tangentBundleCore_coordChange_achart]
  have hy1 : y ∈ (extChartAt I x).source := by rw [extChartAt_source]; exact hyx
  have hy2 : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source]
    exact mem_chart_source H y
  have hy3 : y ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hyx₀
  exact tangentCoordChange_comp (I := I) (w := x) (x := y) (y := x₀) (z := y) (v := u)
    ⟨⟨hy1, hy2⟩, hy3⟩

end TangentReading

end TangentChart

/-- The canonical identification between the tangent space of an open submanifold and the ambient
tangent space. Both are Mathlib's type synonym for the common model vector space.

This is deliberately a named equivalence rather than `ContinuousLinearEquiv.refl 𝕜 E`: because
`TangentSpace` is not reducible, a statement phrased with `refl` is type-correct only after
unfolding it, so `rw` and `simp` fail on such statements. Mathlib introduces
`NormedSpace.fromTangentSpace` for the analogous identification for the same reason. -/
def tangentSpaceOpenEquiv {U : Opens M} (x : U) :
    TangentSpace I x ≃L[𝕜] TangentSpace I (x : M) where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The canonical equivalence between the tangent spaces of an open submanifold and its ambient
manifold is the identity on vectors. -/
@[simp]
theorem tangentSpaceOpenEquiv_apply {U : Opens M} (x : U) (v : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x v = v := by
  exact (rfl)

/-- In inherited charts, the tangent-bundle coordinate changes of an open submanifold and its
ambient manifold agree locally. -/
private theorem eventually_tangentBundleCore_coordChange_open_eq
    [IsManifold I 1 M] {U : Opens M} (x : U) :
    ∀ᶠ y in nhds x,
      (tangentBundleCore I U).coordChange (achart H x) (achart H y) y =
        (tangentBundleCore I M).coordChange
          (achart H (x : M)) (achart H (y : M)) (y : M) := by
  rcases mem_nhds_iff.mp
      (Opens.chartAt_subtype_val_symm_eventuallyEq (H := H) U (x := x)) with
    ⟨V, hV, hVopen, hxV⟩
  have hxV' : chartAt H x x ∈ V := by
    simpa [Opens.chartAt_eq] using hxV
  have hVevent : ∀ᶠ y in nhds x, chartAt H x y ∈ V :=
    ((chartAt H x).continuousAt (by simp)).eventually (hVopen.mem_nhds hxV')
  filter_upwards [hVevent] with y hyV
  have hinv : (chartAt H (x : M)).symm =ᶠ[nhds (chartAt H (x : M) (y : M))]
      Subtype.val ∘ (chartAt H x).symm :=
    Filter.eventuallyEq_of_mem (hVopen.mem_nhds hyV) hV
  have hIsymm : Tendsto I.symm
      (nhds (I (chartAt H (x : M) (y : M))))
      (nhds (chartAt H (x : M) (y : M))) := by
    have hc : Tendsto I.symm
        (nhds (I (chartAt H (x : M) (y : M))))
        (nhds (I.symm (I (chartAt H (x : M) (y : M))))) :=
      I.continuous_symm.continuousAt
    simpa only [I.left_inv] using hc
  have htrans := Filter.EventuallyEq.comp_tendsto
    (hinv.fun_comp (↑I ∘ chartAt H (y : M))) hIsymm
  have hd : fderivWithin 𝕜
      (((↑I ∘ chartAt H (y : M)) ∘ (chartAt H (x : M)).symm) ∘ I.symm)
        (Set.range I) (I (chartAt H (x : M) (y : M))) =
      fderivWithin 𝕜
        (((↑I ∘ chartAt H (y : M)) ∘ Subtype.val ∘ (chartAt H x).symm) ∘ I.symm)
          (Set.range I) (I (chartAt H (x : M) (y : M))) :=
    htrans.fderivWithin_eq_of_nhds
  ext z
  simpa [tangentBundleCore_coordChange_achart, Function.comp_def, Opens.chartAt_eq,
    tangentSpaceOpenEquiv_apply] using DFunLike.congr_fun hd.symm z

/-- The differential of the inclusion of an open submanifold is the canonical tangent-space
identification. -/
@[simp]
theorem mfderiv_subtype_val {U : Opens M} (x : U) :
    mfderiv I I (Subtype.val : U → M) x =
      (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap := by
  ext v
  rw [ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply, mfderiv]
  simp only [contMDiff_subtype_val.mdifferentiableAt one_ne_zero, ↓reduceIte]
  have h : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[
      nhdsWithin (extChartAt I x x) (Set.range I)] id := by
    have hmem : I.symm ⁻¹' (chartAt H x).target ∩ Set.range I ∈
        nhdsWithin (extChartAt I x x) (Set.range I) := by
      rw [← I.image_eq (chartAt H x).target]
      exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source H x)
    filter_upwards [hmem] with y hy
    rcases hy with ⟨hyT, ⟨z, rfl⟩⟩
    have hzT : z ∈ (chartAt H x).target := by
      simpa only [Set.mem_preimage, I.left_inv] using hyT
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, I.left_inv, id_eq]
    -- The chart of `U` at `x` is by definition the subtype restriction of the ambient chart, so
    -- its inverse followed by the inclusion is the ambient inverse chart on the restricted target.
    have hsymm : ((chartAt H x).symm z : M) = (chartAt H (x : M)).symm z := by
      rw [Opens.chartAt_eq]
      exact (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hzT
    rw [hsymm]
    simp only [(chartAt H (x : M)).right_inv
        ((chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hzT)]
  have hxRange : extChartAt I x x ∈ Set.range I :=
    ⟨chartAt H x x, rfl⟩
  rw [h.fderivWithin_eq_of_mem hxRange,
    fderivWithin_id
      (I.uniqueDiffOn.uniqueDiffWithinAt hxRange)]
  rfl

/-- The differential of the inclusion of an open submanifold fixes every tangent vector, the
tangent spaces of the open submanifold and of the ambient manifold being the same. -/
theorem mfderiv_subtype_val_apply {U : Opens M} (x : U) (v : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x v = v := by
  rw [mfderiv_subtype_val]
  exact tangentSpaceOpenEquiv_apply x v

section RestrictOpen

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map is differentiable at a point of an open subset exactly when its restriction to that
subset is. -/
@[simp]
theorem mdifferentiableAt_comp_subtype_val_iff {U : Opens N} {f : N → M} {x : U} :
    MDifferentiableAt J I (f ∘ (Subtype.val : U → N)) x ↔ MDifferentiableAt J I f (x : N) :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f x).symm

/-- A map into an open subset is differentiable at a point exactly when its composition with the
inclusion is. -/
@[simp]
theorem mdifferentiableAt_subtype_val_comp_iff {U : Opens M} {f : N → U} {x : N} :
    MDifferentiableAt J I ((Subtype.val : U → M) ∘ f) x ↔ MDifferentiableAt J I f x :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ x

/-- Restricting a map to an open source does not change its differential. -/
theorem mfderiv_comp_subtype_val_apply {U : Opens N} {f : N → M} {x : U}
    (v : TangentSpace J x) :
    mfderiv J I (f ∘ (Subtype.val : U → N)) x v = mfderiv J I f (x : N) v := by
  by_cases hf : MDifferentiableAt J I f (x : N)
  · rw [mfderiv_comp x hf (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      tangentSpaceOpenEquiv_apply]
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_comp_subtype_val_iff.not.mpr hf)]
    rfl

/-- Following a map into an open target by the inclusion does not change its differential. -/
theorem mfderiv_subtype_val_comp_apply {U : Opens M} {f : N → U} {x : N}
    (v : TangentSpace J x) :
    mfderiv J I ((Subtype.val : U → M) ∘ f) x v = mfderiv J I f x v := by
  by_cases hf : MDifferentiableAt J I f x
  · rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) hf,
      ContinuousLinearMap.comp_apply]
    exact mfderiv_subtype_val_apply _ _
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_subtype_val_comp_iff.not.mpr hf)]
    rfl

end RestrictOpen

/-- If a map `f` between open submanifolds is the restriction of a map `A` of the ambient
manifolds, then the differential of `f` at `x` is the differential of `A` at `x`, on the common
model space of the tangent spaces (both are `0` when `f` is not differentiable at `x`). -/
theorem mfderiv_apply_of_subtype_val_comp_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {U : Opens M} {V : Opens M'} {f : U → V} {A : M → M'} {x : U}
    (hcomp : Subtype.val ∘ f = A ∘ Subtype.val) (v : TangentSpace I x) :
    mfderiv I I' f x v = mfderiv I I' A x v := by
  rw [← mfderiv_subtype_val_comp_apply, hcomp, mfderiv_comp_subtype_val_apply]

/-- The differential of the inclusion of nested open submanifolds is the identity of the common
model vector space. -/
@[simp]
theorem mfderiv_inclusion_apply {U V : Opens M} (h : U ≤ V) (x : U)
    (v : TangentSpace I x) : mfderiv I I (Opens.inclusion h) x v = v := by
  have h' := mfderiv_apply_of_subtype_val_comp_eq (I' := I) (f := Opens.inclusion h) (A := id) rfl v
  rw [mfderiv_id] at h'
  exact h'

/-- Under the canonical tangent-space identifications of open submanifolds, the differential of the
inclusion of nested open submanifolds preserves every tangent vector. -/
theorem tangentSpaceOpenEquiv_mfderiv_inclusion_apply {U V : Opens M} (h : U ≤ V) (x : U)
    (v : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) (Opens.inclusion h x)
        (mfderiv I I (Opens.inclusion h) x v) =
      tangentSpaceOpenEquiv (I := I) x v := by
  rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply, mfderiv_inclusion_apply]

-- (4.35.0 backport) Manifold.instT2SpaceTangentBundleModelSpace not present in Mathlib 4.35.0

/-- Near a point of an open submanifold, its inverse tangent-bundle trivialization agrees with the
ambient inverse trivialization under the canonical tangent-space identification. -/
theorem eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    [IsManifold I 1 M] {U : Opens M} (x : U) :
    ∀ᶠ y in nhds x, ∀ z : E,
      tangentSpaceOpenEquiv (I := I) y
          ((trivializationAt E (TangentSpace I : U → Type _) x).symmL 𝕜 y z) =
        (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL 𝕜 (y : M) z := by
  filter_upwards [
    (trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) (x : M)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M))),
    eventually_tangentBundleCore_coordChange_open_eq (I := I) x] with y hyU hyM hcoord
  intro z
  have hyU' : y ∈ (chartAt H x).source := by
    simpa using hyU
  have hyM' : (y : M) ∈ (chartAt H (x : M)).source := by
    exact hyM
  rw [TangentBundle.symmL_trivializationAt_eq_core hyU',
    TangentBundle.symmL_trivializationAt_eq_core hyM']
  -- The preceding rewrites identify the two `symmL` maps with core coordinate changes, but their
  -- applications still use the definitional identification `TangentSpace I b = E`. The following
  -- `change` intentionally unfolds those map coercions and the local `tangentSpaceOpenEquiv`; no
  -- application-level rewrite lemma exposes this conversion.
  change (tangentBundleCore I U).coordChange (achart H x) (achart H y) y z =
    (tangentBundleCore I M).coordChange (achart H (x : M)) (achart H (y : M)) (y : M) z
  exact DFunLike.congr_fun hcoord z

section RestrictOpenBilin

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Restrict a field of continuous bilinear maps on the tangent spaces of `M` to an open
submanifold `U`, through the canonical tangent-space identification. -/
def restrictOpenTangentSpaceBilinear
    (b : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) (U : Opens M) (x : U) :
    TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F :=
  let e := tangentSpaceOpenEquiv (I := I) x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)) (b x)

/-- The restriction of a bilinear field to an open submanifold evaluates the ambient field through
the canonical tangent-space identification. -/
@[simp]
theorem restrictOpenTangentSpaceBilinear_apply
    (b : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) (U : Opens M) (x : U)
    (v w : TangentSpace I x) :
    restrictOpenTangentSpaceBilinear b U x v w =
      b x (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) :=
  (rfl)

/-- Restricting a bilinear field on the tangent bundle to an open submanifold preserves `C^n`
regularity at a point. -/
theorem contMDiffAt_restrictOpenTangentSpaceBilinear [IsManifold I 1 M] {n : ℕ∞ω}
    {b : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F} {U : Opens M} {x : U}
    (hb : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F) y (b y)) x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun y : U ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F) y (restrictOpenTangentSpaceBilinear b U y))
      x := by
  -- Pull ambient `C^n` regularity back along the inclusion and compare the inherited and ambient
  -- tangent-bundle coordinates on a common neighbourhood of `x`.
  rw [contMDiffAt_section]
  have h := hb.comp x (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  rw [contMDiffAt_totalSpace] at h
  apply h.2.congr_of_eventuallyEq
  filter_upwards [
    (trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) x.val).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x.val)),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x] with y hyU hyM hsymm
  have hyU' : y ∈ (chartAt H x).source := by simpa using hyU
  have hyM' : (y : M) ∈ (chartAt H (x : M)).source := hyM
  have hyUhom : y ∈ (trivializationAt (E →L[𝕜] F)
      (fun z : U ↦ TangentSpace I z →L[𝕜] F) x).baseSet := by
    simpa using hyU'
  have hyMhom : (y : M) ∈ (trivializationAt (E →L[𝕜] F)
      (fun z : M ↦ TangentSpace I z →L[𝕜] F) (x : M)).baseSet := by
    simpa using hyM'
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply,
    Trivialization.linearMapAt_apply,
    hyU, hyUhom, hyMhom, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ite_true]
  rw [restrictOpenTangentSpaceBilinear_apply]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
    Set.mem_univ, ite_true, Trivial.trivialization_apply]
  have hsymm' (z : E) :
      tangentSpaceOpenEquiv (I := I) y
          ((trivializationAt E (TangentSpace I : U → Type _) x).symm y z) =
        (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL 𝕜 (y : M) z := by
    simpa only [Trivialization.symmL_apply _ hyU] using hsymm z
  rw [hsymm' v, hsymm' w, Trivialization.symmL_apply _ hyM, Trivialization.symmL_apply _ hyM]

end RestrictOpenBilin

end TauCeti.Manifold
