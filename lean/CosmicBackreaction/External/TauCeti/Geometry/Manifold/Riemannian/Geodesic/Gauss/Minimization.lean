/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Minimization. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.RadialLength

/-!
# Radial minimization inside a normal neighbourhood

The radial geodesic from the centre of a normal neighbourhood to one of its points minimizes
Riemannian length among the `C¹` curves that stay in that neighbourhood. The Gauss lemma gives a
lower bound by the change in the norm of the logarithm; the radial geodesic attains that bound.
Corner smoothing extends the comparison to piecewise `C¹` competitors without changing their
endpoints or length while keeping them inside the normal neighbourhood.

This local comparison is the input for the escape argument that turns radial length into the
Riemannian distance, whose infimum ranges over paths that may leave the normal neighbourhood.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 6.
-/

public section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **A radial geodesic minimizes length inside a normal neighbourhood.** Any `C¹` curve from
`p` to `exp_p v` that remains in the image of a normal domain containing `v` has length at least
that of the radial geodesic. -/
theorem IsNormalDomain.pathELength_riemannianExp_smul_le
    {p : M} {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U)
    {v : TangentSpace I p} (hv : v ∈ U)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) (riemannianExp I M p '' U))
    (hγa : γ a = p) (hγb : γ b = riemannianExp I M p v) :
    pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 1 ≤
      pathELength I γ a b := by
  rw [pathELength_riemannianExp_smul_zero_one h hv]
  have hbound := h.ofReal_norm_riemannianLog_le_pathELength
    hab hγ hγU hγa
  simpa only [hγb, h.riemannianLog_riemannianExp hv, ofReal_norm] using hbound

end TauCeti.Manifold

end
