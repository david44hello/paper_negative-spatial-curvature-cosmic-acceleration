/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Distance
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Minimizing radial geodesics

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and suppose that the
exponential map at `p` is defined on the open tangent ball of radius `R`.  Then every point `q`
with `dist p q < R` is reached from `p` by a *minimizing* radial geodesic: there is a tangent
vector `v` with `exp_p v = q` and `‖v‖ = dist p q`. In particular `exp_p` maps the tangent ball
of radius `R` onto the metric ball of radius `R`, without any completeness of `M` or injectivity
of `exp_p`.

If the exponential map at `p` is defined on all of `T_p M`, this applies to every point `q`, so
that the geodesic `t ↦ exp_p (t • v)` on `[0, 1]` joins `p` to `q`, has length `dist p q`, and
each of its subsegments realizes the distance between its endpoints.

Combined with `properSpace_of_expDomain_eq_univ_of_exists_riemannianExp_eq_and_norm_le_dist`,
this shows that an everywhere-defined exponential map at a single point makes the manifold proper,
and, through `expDomain_eq_univ_of_completeSpace`, that a complete Riemannian manifold is proper.

## Main results

In the namespace `TauCeti.Manifold`:

* `exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div`: finite-distance points of a complete
  Riemannian extended metric space are joined by a `C²` constant-speed curve.
* `exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain`: **if `exp_p` is defined on
  the tangent ball of radius `R`, every point `q` with `dist p q < R` is `exp_p v` for a tangent
  vector `v` with `‖v‖ = dist p q`.**
* `exists_riemannianExp_eq_and_norm_eq_dist`: if `exp_p` is everywhere defined, every point is
  `exp_p v` for a tangent vector `v` with `‖v‖ = dist p q`.
* `image_riemannianExp_ball_of_ball_subset_expDomain`: if `exp_p` is defined on the tangent ball
  of radius `R`, it maps this ball onto the metric ball of radius `R`.
* `dist_riemannianExp_smul_riemannianExp_smul`: along such a minimizing initial velocity, the
  radial geodesic on `[0, 1]` travels at constant speed `dist p q` in the metric sense.
* `dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc`: the same constant metric speed for
  `s, t ∈ [0, a]` along a minimizing vector `a • v`.
* `dist_riemannianExp_smul_eq_norm` and `dist_riemannianExp_smul_eq_norm_of_le`: shorter
  radial segments in a minimizing direction are minimizing.
* `isClosed_setOf_dist_riemannianExp_eq_norm`: if `exp_p` is everywhere defined, the tangent
  vectors `v` at `p` with `dist p (exp_p v) = ‖v‖` form a closed set.
* `exists_isGeodesicCurveOn_Icc_pathELength_eq_edist`: **a minimizing geodesic segment joins `p`
  to every point**, and each of its subsegments realizes the distance between its endpoints.
* `properSpace_of_expDomain_eq_univ`: an everywhere-defined exponential map at one point makes
  the manifold proper.
* `properSpace_of_completeSpace`: a complete Riemannian manifold is proper.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §2, Thm. 2.8, the implication
  from assertion (a) to assertion (f), and the implications (a) ⇒ (b) and (c) ⇒ (b).
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 6, Lemma 6.18 and
  Thm. 6.19.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/- The argument is do Carmo's. Put `r = dist p q`. On a small geodesic sphere about `p`, choose a
point nearest to `q`, and follow its radial direction as `γ`. The closed set of times
`s ∈ [0, r]` with `dist (γ s) q ≤ r - s` has largest element `r`: otherwise the local sphere
lemma above produces a minimizing broken geodesic extension. The corner lemma makes that extension
a later point of `γ`, contradicting maximality. Only the times in `[0, r]` are used, so it suffices
that `exp_p` is defined on the tangent ball of a radius larger than `r`. -/

/-- **A minimizing broken geodesic does not break.**  Let `γ` be the maximal geodesic from `p`
with unit initial velocity, let `s > 0` be a time at which `γ` is defined, and let `w` be a tangent
vector at `γ s` in the domain of the exponential map such that `γ` is defined at time `s + ‖w‖`.
If `exp_{γ s} w` is at distance at least `s + ‖w‖` from `p`, it is `γ (s + ‖w‖)`. -/
private theorem riemannianExp_eq_maximalGeodesic_add {p : M} {u : TangentSpace I p}
    (hu1 : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) (hsJ : s ∈ geodesicInterval I M p u)
    {w : TangentSpace I (maximalGeodesic I M p u s)}
    (hw : w ∈ expDomain I M (maximalGeodesic I M p u s))
    (hend : s + ‖w‖ ∈ geodesicInterval I M p u)
    (hdist : s + ‖w‖ ≤ dist p (riemannianExp I M (maximalGeodesic I M p u s) w)) :
    riemannianExp I M (maximalGeodesic I M p u s) w = maximalGeodesic I M p u (s + ‖w‖) := by
  set V := curveVelocityWithin I (maximalGeodesic I M p u) (geodesicInterval I M p u) s
  -- The geodesic restarted at `γ s` with velocity `V` is `γ` translated by `s`.
  have hexp (τ : ℝ) (hτ : s + τ ∈ geodesicInterval I M p u) :
      riemannianExp I M (maximalGeodesic I M p u s) (τ • V) = maximalGeodesic I M p u (s + τ) := by
    rw [riemannianExp_smul, ← maximalGeodesic_add hsJ hτ]
  have h0 : s + -s ∈ geodesicInterval I M p u := by
    simpa only [add_neg_cancel] using zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := u)
  have hV : ‖V‖ = 1 := (norm_curveVelocityWithin_maximalGeodesic hsJ).trans hu1
  have hback : (-s) • V ∈ expDomain I M (maximalGeodesic I M p u s) := by
    rwa [← mem_geodesicInterval_iff_smul_mem_expDomain,
      mem_geodesicInterval_maximalGeodesic_iff hsJ]
  -- Otherwise the path from `p` back along `γ` to `γ s` and out to `exp_{γ s} w` has a corner at
  -- `γ s`, and it would be shorter than the distance between its endpoints.
  have hray : SameRay ℝ ((-s) • V) (-w) := by
    by_contra h
    have hlt := dist_riemannianExp_lt_norm_add_norm hback hw h
    rw [hexp (-s) h0, add_neg_cancel, maximalGeodesic_zero, norm_smul, hV, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hs] at hlt
    linarith
  have hVw : SameRay ℝ V w := by
    rw [neg_smul, sameRay_neg_iff] at hray
    simpa [inv_smul_smul₀ hs.ne'] using hray.pos_smul_left (inv_pos.2 hs)
  have hw' : w = ‖w‖ • V := by
    simpa [hV] using hVw.norm_smul_eq
  calc
    _ = riemannianExp I M (maximalGeodesic I M p u s) (‖w‖ • V) := congrArg _ hw'
    _ = _ := hexp ‖w‖ hend

/-- **The minimizing direction propagates.**  Let `γ` be the maximal geodesic from `p` with unit
initial velocity, defined at least on `[0, dist p q]`, and let `0 < s < dist p q` be a time at
which `γ s` lies on a minimizing path to `q`, in the sense that `dist (γ s) q ≤ dist p q - s`.
Then some later time `s' ≤ dist p q` has the same property. -/
private theorem exists_gt_dist_maximalGeodesic_le {p q : M} {u : TangentSpace I p}
    (hu : Icc (0 : ℝ) (dist p q) ⊆ geodesicInterval I M p u) (hu1 : ‖u‖ = 1) {s : ℝ}
    (hs : 0 < s) (hsr : s < dist p q) (hsq : dist (maximalGeodesic I M p u s) q ≤ dist p q - s) :
    ∃ s' > s, s' ≤ dist p q ∧ dist (maximalGeodesic I M p u s') q ≤ dist p q - s' := by
  set γ := maximalGeodesic I M p u
  have hpγ : dist p (γ s) ≤ s := by
    simpa [γ, ← riemannianExp_smul, norm_smul, hu1, abs_of_nonneg hs.le] using
      dist_riemannianExp_le p (s • u)
  have hxq : dist (γ s) q = dist p q - s :=
    le_antisymm hsq (by linarith [dist_triangle p (γ s) q])
  -- The point of a small geodesic sphere about `γ s` nearest to `q` lies on `γ`.
  obtain ⟨ε, hε, hstep⟩ := exists_dist_riemannianExp_eq_dist_sub (I := I) (γ s) q
  set δ := min (ε / 2) (dist p q - s)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.2 hsr)
  have hδr : δ ≤ dist p q - s := min_le_right _ _
  obtain ⟨w, hw, hwn, hwq⟩ := hstep δ hδ.le (min_lt_of_left_lt (half_lt_self hε)) (hxq ▸ hδr)
  have hfar : s + ‖w‖ ≤ dist p (riemannianExp I M (γ s) w) := by
    linarith [dist_triangle p (riemannianExp I M (γ s) w) q]
  have heq : riemannianExp I M (γ s) w = γ (s + ‖w‖) :=
    riemannianExp_eq_maximalGeodesic_add hu1 hs (hu ⟨hs.le, hsr.le⟩) hw
      (hu ⟨by positivity, by linarith⟩) hfar
  refine ⟨s + δ, by linarith, by linarith, ?_⟩
  rw [← hwn, ← heq, hwq, hxq, hwn]
  linarith

variable {p : M}

/-- **Radial minimizing geodesics inside a ball of the exponential domain.**  If the exponential
map at `p` is defined on the open tangent ball of radius `R`, then every point `q` with
`dist p q < R` is `exp_p v` for a tangent vector `v` with `‖v‖ = dist p q`. Neither completeness
of `M` nor injectivity of `exp_p` is assumed. -/
theorem exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain {R : ℝ}
    (ha : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) {q : M} (hq : dist p q < R) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = q ∧ ‖v‖ = dist p q := by
  set r := dist p q
  rcases (dist_nonneg : 0 ≤ r).eq_or_lt with hr | hr
  · exact ⟨0, by rw [riemannianExp_zero, dist_eq_zero.1 hr.symm], by rw [norm_zero]; exact hr⟩
  -- The first step: the point of a small geodesic sphere about `p` nearest to `q`.
  obtain ⟨ε, hε, hstep⟩ := exists_dist_riemannianExp_eq_dist_sub (I := I) p q
  set δ := min (ε / 2) r
  have hδ : 0 < δ := lt_min (half_pos hε) hr
  obtain ⟨w₀, -, hw₀, hw₀q⟩ :=
    hstep δ hδ.le (min_lt_of_left_lt (half_lt_self hε)) (min_le_right _ _)
  have hw₀0 : w₀ ≠ 0 := norm_ne_zero_iff.1 (hw₀ ▸ hδ.ne')
  set u := ‖w₀‖⁻¹ • w₀
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hw₀0
  have hJ : Icc (0 : ℝ) r ⊆ geodesicInterval I M p u := fun t ht ↦ by
    refine mem_geodesicInterval_iff_smul_mem_expDomain.2 (ha ?_)
    rw [mem_ball, dist_zero_right, norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hq
  set γ := maximalGeodesic I M p u
  have hγexp (t : ℝ) : riemannianExp I M p (t • u) = γ t := riemannianExp_smul p u t
  have hγδ : γ δ = riemannianExp I M p w₀ := by
    rw [← hγexp, ← hw₀, smul_inv_smul₀ (norm_ne_zero_iff.2 hw₀0)]
  have hγcont : ContinuousOn γ (Icc (0 : ℝ) r) :=
    lipschitzOnWith_maximalGeodesic.continuousOn.mono hJ
  -- The times `s ∈ [0, r]` at which `γ s` lies on a minimizing path to `q`; its largest element
  -- is `r`, since otherwise the minimizing path extends past it.
  set A := {s ∈ Icc 0 r | dist (γ s) q ≤ r - s}
  have hAclosed : IsClosed A :=
    isClosed_Icc.isClosed_le (fun x hx ↦ (hγcont x hx).dist continuousWithinAt_const)
      (continuousOn_const.sub continuousOn_id)
  have hAbdd : BddAbove A := ⟨r, fun s hs ↦ hs.1.2⟩
  have hδA : δ ∈ A := ⟨⟨hδ.le, min_le_right _ _⟩, by rw [hγδ, hw₀q]⟩
  have hsA : sSup A ∈ A := hAclosed.csSup_mem ⟨δ, hδA⟩ hAbdd
  have hsr : sSup A = r := by
    refine hsA.1.2.eq_or_lt.resolve_right fun hlt ↦ ?_
    obtain ⟨s', hs', hs'r, hs'q⟩ := exists_gt_dist_maximalGeodesic_le hJ hu1
      (hδ.trans_le (le_csSup hAbdd hδA)) hlt hsA.2
    exact (le_csSup hAbdd ⟨⟨by linarith [hsA.1.1], hs'r⟩, hs'q⟩).not_gt hs'
  refine ⟨r • u, ?_, by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr.le]⟩
  have hγr := hsA.2
  rw [hsr, sub_self] at hγr
  rw [hγexp]
  exact dist_le_zero.1 hγr

/-- **An everywhere-defined exponential map reaches every point minimally.**  If the exponential
map at `p` is defined on all of `T_p M`, then every point `q` is `exp_p v` for a tangent vector `v`
with `‖v‖ = dist p q`. -/
theorem exists_riemannianExp_eq_and_norm_eq_dist (ha : expDomain I M p = univ) (q : M) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = q ∧ ‖v‖ = dist p q :=
  exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain (ha ▸ subset_univ _)
    (lt_add_one (dist p q))

end TauCeti.Manifold

end
