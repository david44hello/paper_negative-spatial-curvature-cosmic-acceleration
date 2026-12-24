/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Calculus.ParametricFDeriv. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.SecondDerivative
import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.Gradient

/-!
# Mixed derivatives of a parametric map

For a map `F : P × E → F'` with the minimum smoothness needed for symmetric second derivatives,
differentiating its spatial Jacobian in a parameter direction at `p₀` is the spatial derivative
of its velocity in that direction at `p₀`. This is the mixed-partial identity needed to identify the
derivative of a parametric-family pullback with a Lie bracket. Over `ℝ` or `ℂ`, the required
smoothness is `C²`;
over a general nontrivially normed field, it is analyticity.

## Main definitions

* `spatialFDeriv`: the spatial Jacobian of a parametric map.
* `timeFDeriv`: the parameter velocity at a specified parameter value.

## Main results

* `hasDerivAt_parameterCurve`: the parameter velocity differentiates the corresponding parameter
  curve.
* `hasFDerivAt_timeSlice`: the spatial Jacobian differentiates the corresponding fixed-parameter
  slice.
* `hasFDerivAt_timeSlice_of_differentiableWithinAt`: on a product with open spatial factor, the
  spatial part of the within derivative differentiates the fixed-parameter slice.
* `fderiv_timeSlice`: the derivative of a fixed-parameter slice is its spatial Jacobian.
* `ContDiffOn.spatialFDeriv_of_isOpen`: the spatial derivative of a jointly `C^(n+1)` map is `C^n`.
* `ContDiffOn.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen`: the derivative of the fixed-parameter
  slice is `C^m` when the joint map is `C^n` with `m + 1 ≤ n`, including parameter boundaries.
* `TauCeti.norm_iteratedFDeriv_spatialFDeriv`: spatial derivative jets have the norms of
  the next jets of the fixed-parameter slice.
* `TauCeti.norm_iteratedFDeriv_prodMk_spatialFDeriv`: pairing a slice with its spatial derivative
  gives the maximum norm of two adjacent jets.
* `TauCeti.hasDerivAt_parameterCurve_uncurry`, `TauCeti.hasDerivAt_timeSlice_uncurry`: the same
  for a curried function `u`, as directional derivatives of `uncurry u`.
* `TauCeti.hasDerivAt_comp_prodMk`: the chain rule along a curve `s ↦ F (s, γ s)`.
* `TauCeti.hasFDerivAt_apply_snd_fst`: the derivative of `(x, (t, e)) ↦ F t x`, in terms of the
  parameter velocity and the derivative of the slice `F t`.
* `ContDiffAt.deriv_parameterCurve_eventuallyEq_timeFDeriv`: near a point, the derivatives of the
  parameter curves are the parameter-velocity field.
* `ContDiffAt.differentiableAt_timeFDeriv`: the parameter-velocity field of a jointly `C²` map is
  differentiable, and `ContDiffAt.differentiableAt_deriv_snd` is the same statement for the
  partial derivative in a scalar second variable, differentiated in a normed first variable.
* `ContDiffAt.eventually_fderiv_comp`, `ContDiffAt.deriv_fderiv_comp`: for a family `g s`
  composed with a fixed map `h`, the differentials `d(g s ∘ h)_x` near the parameter `t`, and their
  parameter derivative at `t`, are those of `g s` at `h x`, composed with `Dh(x)`.
* `TauCeti.hasFDerivWithinAt_fderivWithin_slice`: mixed derivatives within a product of sets
  accumulated by their interiors, such as the ranges of models with corners.
* `TauCeti.hasFDerivAt_fderivWithin_slice`: the special case with an unrestricted normed parameter.
* `TauCeti.hasFDerivAt_spatialFDeriv`: mixed derivatives for a normed parameter space.
* `hasDerivAt_spatialFDeriv`: the spatial Jacobian differentiates to the spatial derivative of the
  parameter velocity.
* `TauCeti.fderiv_fderiv_slice_piLp_apply_comm`: the same for a coordinate of a map into a finite
  `L^p` product, differentiated before the parameter derivative is taken.
* `TauCeti.hasDerivAt_fderivWithin_slice`: the case of a scalar parameter of mixed derivatives
  within a set.
* `deriv_spatialFDeriv_apply`: the parameter derivative of the spatial Jacobian equals the
  derivative of the parameter-velocity field.
* `deriv_deriv_comm`: for a map of two scalar variables, the two iterated partial derivatives
  agree.
* `TauCeti.contDiffAt_deriv_slice_left`, `TauCeti.contDiff_deriv_slice_left`: the partial
  derivative in the first variable of a `C^(n+1)` map is `C^n`.
* `TauCeti.contDiffWithinAt_deriv_slice_left`: the same within a set.
* `TauCeti.deriv_deriv_slice_left`: **symmetry of the mixed partial derivatives**, the derivative
  in the second variable of the partial derivative in the first variable is the mixed second
  derivative in the directions `(1, 0)` and `(0, 1)`.

## References

* Sébastien Gouëzel, `Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean`, theorem
  `ContDiffAt.isSymmSndFDerivAt`.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {𝕜 E F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Applying a differentiable family of continuous linear maps to a constant vector. -/
private theorem HasDerivAt.clm_apply_const {t : 𝕜} {c : 𝕜 → E →L[𝕜] F'}
    {c' : E →L[𝕜] F'} (hc : HasDerivAt c c' t) (u : E) :
    HasDerivAt (fun s => c s u) (c' u) t := by
  simpa only [map_zero, add_zero] using hc.clm_apply (hasDerivAt_const t u)

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Applying a differentiable family of continuous linear maps to a constant vector. -/
private theorem HasFDerivAt.clm_apply_const {c : E → F' →L[𝕜] G}
    {c' : E →L[𝕜] F' →L[𝕜] G} {x : E} (hc : HasFDerivAt c c' x) (u : F') :
    HasFDerivAt (fun y => c y u) (c'.flip u) x := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    hc.clm_apply (hasFDerivAt_const (x := x) u)

end

section Spatial

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- The spatial Jacobian of a parametric map at `x`, as a function of a normed-space
parameter. If `F` is not differentiable at `(t, x)`, its value at `t` is the junk value `0`. -/
def spatialFDeriv (F : P × E → F') (x : E) (t : P) : E →L[𝕜] F' :=
  (fderiv 𝕜 F (t, x)).comp (ContinuousLinearMap.inr 𝕜 P E)

end Spatial

/-- The parameter velocity of a parametric map at `(t, x)`. If `F` is not differentiable there,
this is the junk value `0`. -/
def timeFDeriv (F : 𝕜 × E → F') (t : 𝕜) (x : E) : F' :=
  fderiv 𝕜 F (t, x) (1, 0)

@[simp]
theorem timeFDeriv_apply (F : 𝕜 × E → F') (t : 𝕜) (x : E) :
    timeFDeriv F t x = fderiv 𝕜 F (t, x) (1, 0) :=
  (rfl)

/-- The parameter velocity, as a function of the spatial variable. -/
theorem timeFDeriv_eq (F : 𝕜 × E → F') (t : 𝕜) :
    timeFDeriv F t = fun x => fderiv 𝕜 F (t, x) (1, 0) :=
  (rfl)

/-- The parameter velocity is the derivative of the parameter curve `fun s ↦ F (s, x)`. -/
theorem hasDerivAt_parameterCurve {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : DifferentiableAt 𝕜 F (t, x)) :
    HasDerivAt (fun s => F (s, x)) (timeFDeriv F t x) t := by
  simpa only [timeFDeriv_apply, Function.comp_def, ContinuousLinearMap.inl_apply] using
    hF.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left t x).hasDerivAt

/-- The derivative of the fixed-parameter slice `fun y ↦ F (t, y)` is its spatial Jacobian. -/
theorem fderiv_timeSlice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {t : P} {x : E}
    (hF : DifferentiableAt 𝕜 F (t, x)) :
    fderiv 𝕜 (fun y => F (t, y)) x = spatialFDeriv (𝕜 := 𝕜) F x t :=
  TauCeti.fderiv_slice_right hF

namespace TauCeti

private theorem exists_hasFDerivWithinAt_fderivWithin_nhds
    {F : E → F'} {s : Set E} {x : E} (hF : ContDiffWithinAt 𝕜 2 F s x) (hx : x ∈ s) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ∀ y ∈ s ∩ u,
      HasFDerivWithinAt F (fderivWithin 𝕜 F s y) s y := by
  obtain ⟨u, hu, hxu, hFu⟩ := hF.contDiffOn' (m := 1 + 1) (by norm_num) (by simp)
  rw [Set.insert_eq_of_mem hx] at hFu
  refine ⟨u, hu, hxu, fun y hy ↦ ?_⟩
  exact (((hFu.differentiableOn (by simp)) y hy).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s (hu.mem_nhds hy.2))).hasFDerivWithinAt

/-- **Mixed derivatives within a product set.** If `F` is sufficiently smooth within
`r ×ˢ s` at `(p, x)`, both sets have unique derivatives, and both points belong to their
sets and to the closures of the interiors, the two orders of slice differentiation agree.

Over `ℝ` or `ℂ` the required smoothness is `C²`. The ranges of models with corners satisfy
the set hypotheses. -/
theorem hasFDerivWithinAt_fderivWithin_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {r : Set P} {s : Set E} {p : P} {x : E}
    (hF : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) F (r ×ˢ s) (p, x))
    (hr : UniqueDiffOn 𝕜 r) (hp : p ∈ closure (interior r)) (h'p : p ∈ r)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    HasFDerivWithinAt (fun q ↦ fderivWithin 𝕜 (fun y ↦ F (q, y)) s x)
      (fderivWithin 𝕜 (fun y ↦ fderivWithin 𝕜 (fun q ↦ F (q, y)) r p) s x).flip r p := by
  set S : Set (P × E) := r ×ˢ s
  have hS : UniqueDiffOn 𝕜 S := hr.prod hs
  have hpx : (p, x) ∈ S := ⟨h'p, h'x⟩
  have hpx' : (p, x) ∈ closure (interior S) := by
    simp only [S, interior_prod_eq, closure_prod_eq]
    exact ⟨hp, hx⟩
  set D := fderivWithin 𝕜 F S
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ minSmoothness 𝕜 2 :=
    le_trans (by norm_num) le_minSmoothness
  obtain ⟨u, hu, hxu, hdiff⟩ := exists_hasFDerivWithinAt_fderivWithin_nhds
    (hF.of_le le_minSmoothness) hpx
  have hD : HasFDerivWithinAt D (fderivWithin 𝕜 D S (p, x)) S (p, x) :=
    ((hF.fderivWithin_right (m := 1) hS h2 hpx).differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt
  have hsymm := hF.isSymmSndFDerivWithinAt le_rfl hS hpx' hpx
  -- Near `p`, the spatial derivative of the slice through `(q, x)` is read off from `D (q, x)`.
  have hslice : (fun q ↦ fderivWithin 𝕜 (fun y ↦ F (q, y)) s x) =ᶠ[𝓝[r] p]
      fun q ↦ (D (q, x)).comp (inr 𝕜 P E) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hu.mem_nhds hxu))] with q hqr hq
    exact ((hdiff (q, x) ⟨⟨hqr, h'x⟩, hq⟩).comp x
      (hasFDerivAt_prodMk_right q x).hasFDerivWithinAt
      (fun y hy ↦ ⟨hqr, hy⟩)).fderivWithin (hs x h'x)
  have hleft : HasFDerivWithinAt (fun q ↦ (D (q, x)).comp (inr 𝕜 P E))
      (((compL 𝕜 E (P × E) F').flip (inr 𝕜 P E)).comp
        ((fderivWithin 𝕜 D S (p, x)).comp (inl 𝕜 P E))) r p :=
    ((compL 𝕜 E (P × E) F').flip (inr 𝕜 P E)).hasFDerivAt.comp_hasFDerivWithinAt p
      (hD.comp p (hasFDerivAt_prodMk_left p x).hasFDerivWithinAt fun _ hq ↦
        Set.mk_mem_prod hq h'x)
  -- Near `x` in `s`, the parameter derivative at `p` is read off from `D (p, y)`.
  have hvel : (fun y ↦ fderivWithin 𝕜 (fun q ↦ F (q, y)) r p) =ᶠ[𝓝[s] x]
      fun y ↦ (D (p, y)).comp (inl 𝕜 P E) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hu.mem_nhds hxu))] with y hy hyu
    exact ((hdiff (p, y) ⟨⟨h'p, hy⟩, hyu⟩).comp p
      (hasFDerivAt_prodMk_left p y).hasFDerivWithinAt
      (fun _ hq ↦ Set.mk_mem_prod hq hy)).fderivWithin (hr p h'p)
  have hright : HasFDerivWithinAt (fun y ↦ (D (p, y)).comp (inl 𝕜 P E))
      (((compL 𝕜 P (P × E) F').flip (inl 𝕜 P E)).comp
        ((fderivWithin 𝕜 D S (p, x)).comp (inr 𝕜 P E))) s x :=
    ((compL 𝕜 P (P × E) F').flip (inl 𝕜 P E)).hasFDerivAt.comp_hasFDerivWithinAt x
      (hD.comp x (hasFDerivAt_prodMk_right p x).hasFDerivWithinAt fun _ hy ↦
        Set.mk_mem_prod h'p hy)
  rw [hvel.fderivWithin_eq (hvel.self_of_nhdsWithin h'x), hright.fderivWithin (hs x h'x)]
  refine (hleft.congr_of_eventuallyEq hslice
    (hslice.self_of_nhdsWithin h'p)).congr_fderiv ?_
  ext h w
  simpa using hsymm (h, 0) (0, w)

/-- Differentiating a spatial slice in a normed-space parameter commutes with taking
the spatial derivative within its domain. -/
theorem hasFDerivAt_fderivWithin_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {s : Set E} {p : P} {x : E}
    (hF : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) F (Set.univ ×ˢ s) (p, x))
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    HasFDerivAt (fun q ↦ fderivWithin 𝕜 (fun y ↦ F (q, y)) s x)
      (fderivWithin 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p) s x).flip p := by
  simpa only [fderivWithin_univ, hasFDerivWithinAt_univ] using
    hasFDerivWithinAt_fderivWithin_slice hF uniqueDiffOn_univ (by simp) (Set.mem_univ p) hs hx h'x

/-- For a jointly sufficiently smooth map with a normed parameter space, differentiating the
spatial derivative in the parameter is the spatial derivative of the parameter derivative.
The derivative in each argument is taken with the other argument fixed. -/
theorem hasFDerivAt_spatialFDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {p : P} {x : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (p, x)) :
    HasFDerivAt (fun q ↦ fderiv 𝕜 (fun y ↦ F (q, y)) x)
      (fderiv 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p) x).flip p := by
  have h := hasFDerivAt_fderivWithin_slice (𝕜 := 𝕜) (F := F) (s := Set.univ) (p := p) (x := x)
    (by rwa [Set.univ_prod_univ, contDiffWithinAt_univ]) uniqueDiffOn_univ (by simp)
    (Set.mem_univ x)
  simpa only [fderivWithin_univ] using h

/-- The parameter derivative of a jointly `C²` map, applied to a fixed direction, is
spatially differentiable. Its derivative is evaluation of the spatial derivative of the
parameter-derivative family at that direction. -/
theorem hasFDerivAt_parameterFDeriv_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {p : P} {x : E} (hF : ContDiffAt 𝕜 2 F (p, x)) (h : P) :
    HasFDerivAt (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p h)
      ((fderiv 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p) x).flip h) x := by
  have hswap : ContDiffAt 𝕜 2 (Function.uncurry fun y q ↦ F (q, y)) (x, p) :=
    hF.comp (x, p) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact ((hswap.fderiv (m := 1) contDiffAt_const (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply_const h

end TauCeti

namespace ContDiffAt

/-- Near `x`, the derivative of each parameter curve is the parameter-velocity field. -/
theorem deriv_parameterCurve_eventuallyEq_timeFDeriv {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : ContDiffAt 𝕜 1 F (t, x)) :
    (fun y ↦ _root_.deriv (fun s ↦ F (s, y)) t) =ᶠ[nhds x] timeFDeriv F t := by
  obtain ⟨w, hw, hFw⟩ := hF.contDiffOn (m := 1) le_rfl (by simp)
  have hdiff : ∀ᶠ z in nhds ((t, x) : 𝕜 × E), DifferentiableAt 𝕜 F z :=
    (hFw.differentiableOn one_ne_zero).eventually_differentiableAt hw
  have hsnd : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 F (t, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hdiff
  filter_upwards [hsnd] with y hy
  exact (hasDerivAt_parameterCurve hy).deriv

end ContDiffAt

/-- At `t`, the spatial Jacobian has derivative the spatial derivative of the parameter velocity. -/
theorem hasDerivAt_spatialFDeriv {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (t, x)) :
    HasDerivAt (spatialFDeriv (𝕜 := 𝕜) F x) (fderiv 𝕜 (timeFDeriv F t) x) t := by
  have hSlice := (TauCeti.hasFDerivAt_spatialFDeriv hF).hasDerivAt
  have hcurve := (hF.of_le (le_trans (by norm_num) le_minSmoothness))
    |>.deriv_parameterCurve_eventuallyEq_timeFDeriv
  have hTime := (TauCeti.hasFDerivAt_parameterFDeriv_apply
    (hF.of_le le_minSmoothness) 1).congr_of_eventuallyEq
    (f₁ := timeFDeriv F t) (by
      simpa only [← fderiv_apply_one_eq_deriv] using
        hcurve.symm)
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt 𝕜 F z :=
    ((hF.of_le (le_trans (by norm_num) le_minSmoothness)).eventually (by simp)).mono fun _ hz ↦
        hz.differentiableAt one_ne_zero
  have hSpatial := hSlice.congr_of_eventuallyEq (f₁ := spatialFDeriv (𝕜 := 𝕜) F x) (by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with s hs
    exact (fderiv_timeSlice hs).symm)
  simpa only [flip_apply, hTime.fderiv] using hSpatial

/-- For a sufficiently smooth parametric map, the parameter derivative of its spatial Jacobian,
applied to `w`, is the spatial derivative of its parameter-velocity field applied to `w`. -/
theorem deriv_spatialFDeriv_apply {F : 𝕜 × E → F'} {t : 𝕜} {x w : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (t, x)) :
    _root_.deriv (fun s => spatialFDeriv (𝕜 := 𝕜) F x s w) t =
      fderiv 𝕜 (timeFDeriv F t) x w := by
  exact ((hasDerivAt_spatialFDeriv hF).clm_apply_const w).deriv

/-- **Iterated partial derivatives of a map of two scalar variables commute.** For a map
`g : 𝕜 × 𝕜 → F'` which is smooth enough at `(t, x)` for its second derivative to be symmetric,
differentiating the second partial derivative in the first variable gives the same value as
differentiating the first partial derivative in the second variable. -/
theorem deriv_deriv_comm {g : 𝕜 × 𝕜 → F'} {t x : 𝕜}
    (hg : ContDiffAt 𝕜 (minSmoothness 𝕜 2) g (t, x)) :
    _root_.deriv (fun s => _root_.deriv (fun r => g (s, r)) x) t =
      _root_.deriv (fun r => _root_.deriv (fun s => g (s, r)) t) x := by
  obtain ⟨w, hw, hgw⟩ :=
    hg.contDiffOn (m := 1) (le_trans (by norm_num) le_minSmoothness) (by simp)
  have hdiff : ∀ᶠ z in 𝓝 ((t, x) : 𝕜 × 𝕜), DifferentiableAt 𝕜 g z :=
    (hgw.differentiableOn one_ne_zero).eventually_differentiableAt hw
  have hfst : ∀ᶠ s in 𝓝 t, DifferentiableAt 𝕜 g (s, x) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hdiff
  have h₁ : (fun s => _root_.deriv (fun r => g (s, r)) x) =ᶠ[𝓝 t]
      fun s => spatialFDeriv (𝕜 := 𝕜) g x s 1 := by
    filter_upwards [hfst] with s hs
    rw [← fderiv_timeSlice hs, fderiv_apply_one_eq_deriv]
  have h₂ := (hg.of_le (le_trans (by norm_num) le_minSmoothness))
    |>.deriv_parameterCurve_eventuallyEq_timeFDeriv
  rw [h₁.deriv_eq, h₂.deriv_eq, deriv_spatialFDeriv_apply hg, fderiv_apply_one_eq_deriv]

