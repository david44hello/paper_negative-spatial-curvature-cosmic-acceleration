/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Bilinear
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pullback Riemannian metrics

Let `b` be a family of bilinear forms on the tangent spaces of a manifold `N`, for instance a
Riemannian metric, that is a `C^n` section near `f x₀`, where `f : M → N` is a map that is
`C^(n+1)` at a point `x₀`. Pulling `b` back along the differential of `f` gives at each point `x`
the bilinear form `(v, w) ↦ b_{f x}(df_x v, df_x w)` on `T_x M`. This file proves that the family
of these forms is `C^n` at `x₀`, as a section of the bundle of bilinear forms on the tangent bundle
of `M`.

No injectivity of the differential is assumed: the statement is only about smoothness. When `b` is
positive definite (for instance a Riemannian metric), the pulled-back forms are positive definite
exactly where `df` is injective. This is the regularity
input for Riemannian metrics that are defined by pulling back along local diffeomorphisms, such as
the metric that a manifold with a geometric structure receives through its charts.

## Main results

* `Bundle.trivializationAt_bilinearForm_apply`: a bilinear form on `T_x M`, read in the bundle
  chart at `x₀`, is pulled back along the tangent coordinate change from `x₀` to `x`.
* `Bundle.contMDiff_const_bilinearForm`: a constant bilinear form on a model space is a `C^n`
  section of the bundle of bilinear forms on its tangent spaces.
* `Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback`: the pullback of a `C^n` family of
  bilinear forms along linear maps that are `C^n` in tangent coordinates, both depending on a
  parameter, is `C^n` when read in a bundle chart. This gives the joint regularity of pullbacks
  along families of maps.
* `Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates`: the pullback of a `C^n`
  family of bilinear forms along a family of linear maps that is `C^n` in tangent coordinates is a
  `C^n` section.
* `Bundle.contMDiffAt_bilinearForm_pullback`: the pullback of a family of bilinear forms that is
  `C^n` at `f x₀`, along a map `f` that is `C^(n+1)` at `x₀`, is a `C^n` section at `x₀`.
* `Bundle.RiemannianMetric.pullback`, `Bundle.RiemannianMetric.pullback_id`,
  `Bundle.RiemannianMetric.pullback_comp_inner_mfderiv`,
  `Bundle.RiemannianMetric.pullback_comp_inner`, and
  `Bundle.RiemannianMetric.pullback_comp`: the bare Riemannian metric pulled back along a map
  with injective manifold derivative and its identity/composition laws.
* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_pullback`: the special case of a `C^n` Riemannian
  metric.
* `Bundle.ContMDiffRiemannianMetric.pullback` and
  `Bundle.ContMDiffRiemannianMetric.orthonormal_pullback_iff`: the `C^n` Riemannian metric obtained
  from an immersion by pulling back the target metric (built on `Bundle.RiemannianMetric.pullback`),
  and its orthonormality criterion.
* `Bundle.ContMDiffRiemannianMetric.pullback_id`,
  `Bundle.ContMDiffRiemannianMetric.pullback_comp_inner`, and
  `Bundle.ContMDiffRiemannianMetric.pullback_comp`: the functoriality laws for smooth pullback
  metrics, derived from the bare laws.
* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_uncurry_bilinearForm_pullback` and
  `Bundle.ContMDiffRiemannianMetric.contMDiffAt_uncurry_pullback`: the bilinear forms induced by
  a family of maps jointly `C^(n+1)` at a point are jointly `C^n` there, and so are the metrics
  induced by a jointly `C^(n+1)` family of immersions.
* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_uncurry_pullback_metric`: the metrics induced by
  a fixed `C^(n+1)` immersion inherit joint `C^n` regularity from an ambient metric
  parametrised by a manifold.
* `Bundle.ContMDiffRiemannianMetric.pullback_rescale`: pulling back commutes with conformal
  rescaling, `f^* (h g) = (h ∘ f) f^* g`.
* `Bundle.ContMDiffRiemannianMetric.conformalClass_pullback`: along a map with a `C^n` left
  inverse, such as a diffeomorphism, the conformal class of `f^* g` is the pullback of the
  conformal class of `g`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (pullback metrics).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

/-! ### Bilinear forms on tangent spaces in bundle coordinates -/

/-! ### Pullbacks of bilinear forms -/

/- The proof of `Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback`, which reads the
pulled-back forms in tangent coordinates, follows the proof pattern of
`TauCeti.inducedRiemannianMetric` in https://github.com/TauCetiProject/TauCeti/pull/11460, which
treats the case of a flat target. -/

/-- Pulling back parameter-dependent tangent bilinear forms preserves their smoothness
within the parameter set, read in the source tangent trivialization. -/
theorem contMDiffWithinAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {g : P → M} {f : P → N}
    {b : ∀ p : P, TangentSpace J (f p) →L[ℝ] TangentSpace J (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace J (f p)} {p₀ : P} {s : Set P}
    (hp₀ : p₀ ∈ s) (hg : ContinuousWithinAt g s p₀)
    (hb : ContMDiffWithinAt IP (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p) (b p)) s p₀)
    (hL : ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J g f L p₀) s p₀) :
    ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) s p₀ := by
  obtain ⟨hfn, hb'⟩ := contMDiffWithinAt_totalSpace.1 hb
  let A := inTangentCoordinates I J g f L p₀
  let B (p : P) := (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
    (fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p₀) ⟨f p, b p⟩).2
  let D (p : P) := (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
    ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2
  have hsmooth := ContinuousLinearMap.contDiff_precomp_comp.contMDiff.contMDiffAt
    |>.comp_contMDiffWithinAt p₀ (hb'.prodMk_space hL)
  have heq : D =ᶠ[𝓝[s] p₀]
      (fun p ↦ (ContinuousLinearMap.precomp ℝ (A p)).comp ((B p).comp (A p))) := by
    filter_upwards [hg
      ((trivializationAt E (TangentSpace I : M → Type _) (g p₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (g p₀))),
      hfn.continuousWithinAt
        ((trivializationAt F (TangentSpace J : N → Type _) (f p₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F (TangentSpace J : N → Type _) (f p₀)))] with y hy hfy
    dsimp only [D, A, B]
    have hyhom : g y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (g p₀)).baseSet := by
      simpa using hy
    have hfyhom : f y ∈ (trivializationAt (F →L[ℝ] ℝ)
        (fun z : N ↦ TangentSpace J z →L[ℝ] ℝ) (f p₀)).baseSet := by
      simpa using hfy
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
      Function.comp_apply, ContinuousLinearMap.coe_comp,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hyhom, hfyhom,
      ite_true, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Set.mem_univ,
      Trivial.trivialization_apply, Set.mem_preimage.1 hfy, ContinuousLinearMap.precomp_apply]
    simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (Set.mem_preimage.1 hfy),
      Trivialization.symmL_continuousLinearMapAt _ (Set.mem_preimage.1 hfy)]
  exact hsmooth.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hp₀)

/-- Pull back a family `b p` of bilinear forms on the tangent spaces `T_{f p} N`, depending on a
parameter `p` and `C^n` along `f` at `p₀`, along a family of linear maps
`L p : T_{g p} M → T_{f p} N` that is `C^n` at `p₀` in tangent coordinates. Read in the
trivialization of the bundle of bilinear forms on `T M` at `g p₀`, the resulting family of
bilinear forms `(v, w) ↦ b p (L p v, L p w)` on `T_{g p} M` is `C^n` at `p₀`.

For `g = id` this says that the pulled-back forms are a `C^n` section
(`Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates`). Other choices of `g`, such
as a projection `M × P → M`, give the joint regularity of pullbacks along families of maps. -/
theorem contMDiffAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {g : P → M} {f : P → N}
    {b : ∀ p : P, TangentSpace J (f p) →L[ℝ] TangentSpace J (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace J (f p)} {p₀ : P}
    (hg : ContinuousAt g p₀)
    (hb : ContMDiffAt IP (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p) (b p)) p₀)
    (hL : ContMDiffAt IP 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J g f L p₀) p₀) :
    ContMDiffAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) p₀ :=
  contMDiffWithinAt_univ.mp <|
    contMDiffWithinAt_trivializationAt_bilinearForm_pullback (Set.mem_univ p₀)
      hg.continuousWithinAt hb.contMDiffWithinAt hL.contMDiffWithinAt

/-- Pull back a family `b x` of bilinear forms on the tangent spaces `T_{f x} N`, a `C^n` section
along `f` at `x₀`, along a family of linear maps `L x : T_x M → T_{f x} N` that is `C^n` at `x₀` in
tangent coordinates. The result, the family of bilinear forms `(v, w) ↦ b x (L x v, L x w)`, is a
`C^n` section at `x₀`. -/
theorem contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates {f : M → N}
    {b : ∀ x : M, TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) →L[ℝ] ℝ}
    {L : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)} {x₀ : M}
    (hb : ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f x) (b x)) x₀)
    (hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J id f L x₀) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (L x)).comp ((b x).comp (L x)))) x₀ :=
  (contMDiffAt_section x₀).2 <|
    contMDiffAt_trivializationAt_bilinearForm_pullback (g := id) continuousAt_id hb hL

/-- The pullback of a family `b` of bilinear forms on the tangent spaces of `N` that is a `C^n`
section at `f x₀`, along a map `f` that is `C^(n+1)` at `x₀`, is a `C^n` section at `x₀`: the family
of bilinear forms `(v, w) ↦ b_{f x}(df_x v, df_x w)`. -/
theorem contMDiffAt_bilinearForm_pullback
    {b : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} {f : M → N} {x₀ : M}
    (hb : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) y (b y)) (f x₀))
    (hf : ContMDiffAt I J (n + 1) f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((b (f x)).comp (mfderiv I J f x)))) x₀ :=
  contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    (hb.comp x₀ (hf.of_le le_self_add)) (hf.mfderiv_const le_rfl)

namespace RiemannianMetric

variable [FiniteDimensional ℝ E]

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- Pull back a bare Riemannian metric along a map whose manifold derivative is injective at every
point. At `x`, the inner product is the target metric at `f x` evaluated on the two images under the
manifold derivative of `f`. -/
noncomputable def pullback (g : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    RiemannianMetric (fun x : M ↦ TangentSpace I x) where
  inner x :=
    (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((g.inner (f x)).comp (mfderiv I J f x))
  symm x v w := by
    simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] using
      g.symm (f x) (mfderiv I J f x v) (mfderiv I J f x w)
  pos x _ hv := g.pos (f x) _ ((map_ne_zero_iff (mfderiv I J f x) (hinj x)).2 hv)
  continuousAt x :=
    (g.continuousAt (f x)).comp_of_eq (mfderiv I J f x).continuous.continuousAt (map_zero _)
  isVonNBounded x := by
    -- TangentSpace deliberately has only its bundle topology; use the model norms while proving
    -- boundedness of the positive unit ball.
    let _ : NormedAddCommGroup (TangentSpace I x) := inferInstanceAs (NormedAddCommGroup E)
    let _ : NormedSpace ℝ (TangentSpace I x) := inferInstanceAs (NormedSpace ℝ E)
    let _ : NormedAddCommGroup (TangentSpace J (f x)) := inferInstanceAs (NormedAddCommGroup F)
    let _ : NormedSpace ℝ (TangentSpace J (f x)) := inferInstanceAs (NormedSpace ℝ F)
    let A : TangentSpace I x →L[ℝ] TangentSpace J (f x) := mfderiv I J f x
    obtain ⟨_, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (hinj x))
    -- The defining inequality is definitionally membership in the preimage above.
    exact NormedSpace.isVonNBounded_of_isBounded ℝ ((hK.isBounded_preimage
      ((NormedSpace.isVonNBounded_iff ℝ).mp (g.isVonNBounded (f x)))).subset fun _ hv ↦ hv)

end RiemannianMetric

namespace ContMDiffRiemannianMetric

/-- The pullback of a `C^n` Riemannian metric `g` along a map `f` that is `C^(n+1)` at `x₀`, the
family of bilinear forms `(v, w) ↦ g_{f x}(df_x v, df_x w)`, is a `C^n` section at `x₀`. -/
theorem contMDiffAt_pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f : M → N} {x₀ : M}
    (hf : ContMDiffAt I J (n + 1) f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((g.inner (f x)).comp (mfderiv I J f x)))) x₀ :=
  contMDiffAt_bilinearForm_pullback (g.contMDiff (f x₀)) hf

variable [FiniteDimensional ℝ E]

/-- Pull back a smooth Riemannian metric along a smooth immersion. At `x`, the inner product is
the target metric at `f x` evaluated on the two images under the manifold derivative of `f`.
Injectivity of the derivative makes this form positive definite. -/
noncomputable def pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  let p := g.toRiemannianMetric.pullback f hinj
  ⟨p.inner, p.symm, p.pos, p.isVonNBounded, fun x ↦ g.contMDiffAt_pullback (hf x)⟩

/-- The pullback metric is obtained by applying the target metric to the two differentials. -/
@[simp]
theorem pullback_inner
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (x : M)
    (v w : TangentSpace I x) :
    (g.pullback f hf hinj).inner x v w =
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  (rfl)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]

variable {g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)} {f : M → N}
  {hf : ContMDiff I J (n + 1) f} {hinj : ∀ x, Function.Injective (mfderiv I J f x)}

end ContMDiffRiemannianMetric

end Bundle
