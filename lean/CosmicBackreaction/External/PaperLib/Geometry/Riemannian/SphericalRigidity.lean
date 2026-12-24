/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
-- Taken from https://github.com/google-deepmind/formal-papers at bad099820035, module PaperLib.Geometry.Riemannian.SphericalRigidity. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Sphere.Connected
import CosmicBackreaction.External.PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import CosmicBackreaction.External.PaperLib.Geometry.Riemannian.ParallelTransport
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ContDiff.Cutoff
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.FDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.ParametricFDeriv
public import CosmicBackreaction.External.TauCeti.Analysis.Calculus.SecondDerivative
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Instances.Sphere
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.IsManifold.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.PullbackGroupoid
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Distance
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Scaling
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.VariationField
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.LieBracket
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Sphere.LinearIsometry
public import CosmicBackreaction.External.TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import CosmicBackreaction.External.TauCeti.Topology.Covering.Clopen
public import CosmicBackreaction.External.TauCeti.Topology.IsLocalHomeomorph.Basic
public import CosmicBackreaction.External.TauCeti.Topology.Order.Interval.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Topology.VectorBundle.Trivialization

/-!
# Spherical Space-Form Rigidity (Volume and Diameter)

Proves curvature-`k` (`k > 0`) spherical space-form covering, total-volume rigidity, diameter
rigidity, and the isometry converse for compact connected boundaryless smooth Riemannian
`n`-manifolds (`n ≥ 2`) of constant positive sectional curvature `k`, building on the Killing–Hopf
covering theorem (`PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm`) and the
Bonnet–Myers sharpness estimates (`PaperLib.Geometry.Riemannian.BonnetMyers`).

## Main declarations

* `TauCeti.Manifold.riemannianTotalVolume_eq_card_mul_of_isCoveringMap`: a finite-sheeted local
  Riemannian isometry covering between compact boundaryless manifolds multiplies total Riemannian
  volume by the fiber cardinality.
* `TauCeti.Manifold.riemannianTotalVolume_eq_of_riemannianIsometry`: global Riemannian isometries
  between compact manifolds (with boundaryless codomain) preserve total Riemannian volume across
  arbitrary model spaces.
* `TauCeti.Manifold.exists_spherical_covering_of_hasSectionalCurvatureAt`: every compact,
  connected, boundaryless, Hausdorff smooth `n`-manifold (`2 ≤ n`) of constant sectional curvature
  `k > 0` admits a surjective local Riemannian isometry covering from the round `n`-sphere of
  radius `1 / √k` whose fibers are the orbits of a finite freely acting isometry subgroup `Γ`, with
  `Vol(Sⁿ(1 / √k)) = |Γ| * Vol(M)`.
* `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_totalVolume_ge`:
  **volume rigidity** — if `Vol(Sⁿ(1 / √k)) ≤ Vol(M)`, then `M` is globally smoothly isometric to
  the round `n`-sphere of radius `1 / √k`.
* `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge`,
  `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_diam_ge`:
  **diameter rigidity** — if two points lie at distance at least `π / √k`, or if
  `π / √k ≤ Metric.diam Set.univ`, then `M` is globally smoothly isometric to the round `n`-sphere
  of radius `1 / √k`.
* `TauCeti.Manifold.hasConstantSectionalCurvature_withMetric_sphereRoundMetricOfRadius`,
  `TauCeti.Manifold.curvature_and_totalVolume_of_riemannianIsometry_sphereRoundMetricOfRadius`:
  **isometry converse** — any manifold globally isometric to `Sⁿ(1 / √k)` has constant sectional
  curvature `k` and total volume equal to `Vol(Sⁿ(1 / √k))`.
* `TauCeti.Manifold.unitTwoSphere_sphericalRigidity_witness`: concrete `[Nontrivial]` witness on
  the round unit `2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Volume scaling under finite-sheeted local Riemannian isometry coverings -/

/-! ### 2. Curvature-`k` spherical covering and deck-group volume formula -/

section CurvatureKCovering

/-- Core curvature-`k` spherical covering construction without measure-space hypotheses: rescales
the metric by `k` to constant curvature `1` and applies the Killing–Hopf covering theorem. -/
private theorem exists_spherical_covering_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank ℝ E = n)
    {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k) :
    let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
    ∃ (Γ₀ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
      (p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M),
      Finite Γ₀ ∧
      IsCancelSMul Γ₀ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsCoveringMap p₀ ∧ Surjective p₀ ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
        IsLocalRiemannianIsometry (𝓡 n) I p₀) ∧
      (∀ x y, p₀ x = p₀ y ↔
        MulAction.orbitRel Γ₀ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hgM_eq :
      RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = gM.toRiemannianMetric := by
    have hinner : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner =
        gM.toRiemannianMetric.inner := by
      ext x v w
      exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w).symm
    cases h1 : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)
    cases h2 : gM.toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  have ht : (leviCivitaConnection I M).torsion = 0 := torsion_leviCivitaConnection_eq_zero I
  have hgM_curv : gM.IsConstantCurvatureTensor k := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq hgM_eq]
    exact fun x w u v ↦ (hK x).curvatureTensor_eq_smul_inner_sub ht w u v
  let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
  have hg₁_curv : g₁.IsConstantCurvatureTensor 1 := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff gM hk 1, mul_one]
    exact hgM_curv
  exact exists_spherical_covering_of_isConstantCurvatureTensor hn hdim g₁ hg₁_curv

/-- Lift a local Riemannian isometry `p₀ : Sⁿ → (M, k • g)` to a local Riemannian isometry from the
radius-`1 / √k` round sphere `WithMetric (sphereRoundMetricOfRadius (1 / √k) _)` to `(M, g)`. -/
private theorem isLocalRiemannianIsometry_of_rescale_covering
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {k : ℝ} (hk : 0 < k)
    {p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hp₀_isom :
      let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
      let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsLocalRiemannianIsometry (𝓡 n) I p₀) :
    IsLocalRiemannianIsometry (𝓡 n) I
      (p₀ ∘ (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
          (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))) →
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
  set r : ℝ := 1 / Real.sqrt k
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hk)
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
  have hp₀_sm : ContMDiff (𝓡 n) I ∞ p₀ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp₀_isom.contMDiff
  have hp₀_inv : ∀ y, (mfderiv (𝓡 n) I p₀ y).IsInvertible := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp₀_isom.isInvertible_mfderiv
  refine ⟨hp₀_sm.comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := gS) (k := ∞)), fun z ↦ ?_,
    fun z v w ↦ ?_⟩
  · rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric p₀ z]
    have hof_inv : (mfderiv (𝓡 n) (𝓡 n)
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _) z).IsInvertible := by
      have h := (TauCeti.WithMetric.diffeomorph gS ∞).isInvertible_mfderiv (by simp) (x := z)
      rwa [TauCeti.WithMetric.coe_diffeomorph] at h
    exact (hp₀_inv z.ofWithMetric).comp hof_inv
  · let v' : TangentSpace (𝓡 n) z.ofWithMetric :=
      mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric z v
    let w' : TangentSpace (𝓡 n) z.ofWithMetric :=
      mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric z w
    have hp_inner : k * inner ℝ (mfderiv (𝓡 n) I p₀ z.ofWithMetric v')
        (mfderiv (𝓡 n) I p₀ z.ofWithMetric w') = inner ℝ v' w' := by
      have h1 : g₁.inner (p₀ z.ofWithMetric) (mfderiv (𝓡 n) I p₀ z.ofWithMetric v')
          (mfderiv (𝓡 n) I p₀ z.ofWithMetric w') = inner ℝ v' w' := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
        exact (ContMDiffRiemannianMetric.inner_riemannianBundle g₁ _ _ _).symm.trans
          (hp₀_isom.inner_mfderiv z.ofWithMetric v' w')
      rwa [ContMDiffRiemannianMetric.rescale_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h1
    have hr_sq : r ^ 2 = k⁻¹ := by
      dsimp only [r]
      rw [div_pow, one_pow, Real.sq_sqrt hk.le, one_div]
    rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric p₀ z,
      TauCeti.WithMetric.inner_def, TauCeti.sphereRoundMetricOfRadius_inner]
    dsimp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    change inner ℝ (mfderiv (𝓡 n) I p₀ z.ofWithMetric v')
        (mfderiv (𝓡 n) I p₀ z.ofWithMetric w') = r ^ 2 * inner ℝ v' w'
    rw [hr_sq, ← hp_inner, inv_mul_cancel_left₀ hk.ne']

/-- Promote a bijective local Riemannian isometry to a global `RiemannianIsometry`. -/
private def riemannianIsometryOfBijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {p : N → M} (hp_isom : IsLocalRiemannianIsometry J I p) (hbij : Bijective p) :
    RiemannianIsometry J I N M :=
  let hp_loc : IsLocalDiffeomorph J I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hp_isom.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hp_isom.isInvertible_mfderiv
  { toDiffeomorph := hp_loc.diffeomorphOfBijective hbij
    inner_mfderiv' := fun x v w ↦ by
      have hcoe : ⇑(hp_loc.diffeomorphOfBijective hbij) = p :=
        IsLocalDiffeomorph.coe_diffeomorphOfBijective hp_loc hbij
      change inner ℝ (mfderiv J I (⇑(hp_loc.diffeomorphOfBijective hbij)) x v)
          (mfderiv J I (⇑(hp_loc.diffeomorphOfBijective hbij)) x w) = inner ℝ v w
      rw [hcoe]
      exact hp_isom.inner_mfderiv x v w }

end CurvatureKCovering

/-! ### 3. Volume rigidity for compact spherical space forms -/

/-! ### 4. Diameter rigidity for compact spherical space forms -/

section DiameterRigidity

/-- On the round unit `n`-sphere (`n ≥ 1`), the only point at intrinsic Riemannian distance at
least `π` from `u` is its antipode `-u`. -/
private theorem eq_neg_of_pi_le_riemannianEDist_sphere
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] {n : ℕ}
    [Fact (Module.finrank ℝ E₀ = n + 1)] (u v : sphere (0 : E₀) 1)
    (hdist : ENNReal.ofReal Real.pi ≤ riemannianEDist (𝓡 n) u v) :
    v = -u := by
  by_contra hne_neg
  by_cases heq : v = u
  · subst heq
    rw [riemannianEDist_self] at hdist
    have h0 : Real.pi ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hdist bot_le)
    linarith [Real.pi_pos]
  · set c : ℝ := ⟪(u : E₀), (v : E₀)⟫_ℝ with hc_def
    have hu1 : ‖(u : E₀)‖ = 1 := norm_eq_of_mem_sphere u
    have hv1 : ‖(v : E₀)‖ = 1 := norm_eq_of_mem_sphere v
    have hc_abs : |c| ≤ 1 := by
      have := abs_real_inner_le_norm (u : E₀) (v : E₀)
      rwa [hu1, hv1, mul_one] at this
    have hc_ge : -1 ≤ c := (abs_le.mp hc_abs).1
    have hc_le : c ≤ 1 := (abs_le.mp hc_abs).2
    have hc_gt : -1 < c := by
      refine lt_of_le_of_ne hc_ge fun hneg ↦ hne_neg ?_
      have hnsq : ‖(v : E₀) + (u : E₀)‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hv1, hu1, real_inner_comm, ← hc_def, ← hneg]; ring
      exact Subtype.ext (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
    have hc_lt : c < 1 := by
      refine lt_of_le_of_ne hc_le fun hpos ↦ heq ?_
      have hnsq : ‖(v : E₀) - (u : E₀)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv1, hu1, real_inner_comm, ← hc_def, hpos]; ring
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
    let θ : ℝ := Real.arccos c
    have hθ_pos : 0 < θ := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos hc_ge hc_lt le_rfl
    have hθ_lt : θ < Real.pi := by
      rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (by linarith) hc_gt hc_le
    have hcosθ : Real.cos θ = c := Real.cos_arccos hc_ge hc_le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    let w : E₀ := (v : E₀) - c • (u : E₀)
    have hw_orth : ⟪(u : E₀), w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1,
        one_pow, mul_one, c, sub_self]
    have hw_norm_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
      simp only [w, norm_sub_sq_real, hv1, norm_smul, Real.norm_eq_abs, hu1, mul_one,
        real_inner_smul_right, sq_abs, one_pow]
      rw [real_inner_comm (u : E₀) (v : E₀), ← hc_def]
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at hsc
      nlinarith
    have hw_norm : ‖w‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg w) hsin_pos.le).mp hw_norm_sq
    let q : sphere (0 : E₀) 1 := ⟨(Real.sin θ)⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hw_norm,
        inv_mul_cancel₀ hsin_pos.ne'])⟩
    have huq : ⟪(u : E₀), (q : E₀)⟫_ℝ = 0 := by
      change ⟪(u : E₀), (Real.sin θ)⁻¹ • w⟫_ℝ = 0
      rw [real_inner_smul_right, hw_orth, mul_zero]
    have hγ_end : sphereGreatCircle u q huq θ = v := by
      apply Subtype.ext
      rw [coe_sphereGreatCircle, hcosθ]
      change c • (u : E₀) + Real.sin θ • ((Real.sin θ)⁻¹ • ((v : E₀) - c • (u : E₀))) = (v : E₀)
      rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
    have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (sphereGreatCircle u q huq) (Icc 0 θ) :=
      ((isGeodesicCurveOn_univ.mpr (isGeodesicCurve_sphereGreatCircle u q huq)).mono
        (uniqueDiffOn_Icc hθ_pos) (subset_univ _)).contMDiffOn.of_le (by norm_num)
    have hle : riemannianEDist (𝓡 n) u v ≤ ENNReal.ofReal θ := by
      calc riemannianEDist (𝓡 n) u v
          = riemannianEDist (𝓡 n) (sphereGreatCircle u q huq 0)
              (sphereGreatCircle u q huq θ) := by rw [sphereGreatCircle_zero, hγ_end]
        _ ≤ pathELength (𝓡 n) (sphereGreatCircle u q huq) 0 θ :=
            riemannianEDist_le_pathELength hγ_sm rfl rfl hθ_pos.le
        _ = ENNReal.ofReal θ := by
            simpa only [sub_zero] using pathELength_eq_of_norm_curveVelocity_eq_one (I := 𝓡 n)
              (a := 0) (b := θ) (fun t _ ↦ norm_curveVelocity_sphereGreatCircle u q huq t)
    have hpi_le : Real.pi ≤ θ :=
      (ENNReal.ofReal_le_ofReal_iff hθ_pos.le).mp (hdist.trans hle)
    linarith

/-- A local Riemannian isometry `p₀ : Sⁿ → (M, k • g)` contracts Riemannian extended distance by a
factor `1 / √k`: `√k * riemannianEDist_M (p₀ u) (p₀ v) ≤ riemannianEDist_{Sⁿ} u v`. -/
private theorem sqrt_mul_riemannianEDist_le_of_rescale_localIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {k : ℝ} (hk : 0 < k)
    {p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hp₀_isom :
      let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
      let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      IsLocalRiemannianIsometry (𝓡 n) I p₀)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ENNReal.ofReal (Real.sqrt k) * riemannianEDist I (p₀ u) (p₀ v) ≤
      riemannianEDist (𝓡 n) u v := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g₁ := gM.rescale (fun _ ↦ k) contMDiff_const (fun _ ↦ hk)
  have hp₀_sm : ContMDiff (𝓡 n) I ∞ p₀ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    exact hp₀_isom.contMDiff
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  have hcomp_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (p₀ ∘ γ) (Icc 0 1) :=
    (hp₀_sm.of_le (by simp)).comp_contMDiffOn hγ
  have hlen : ENNReal.ofReal (Real.sqrt k) * pathELength I (p₀ ∘ γ) 0 1 =
      pathELength (𝓡 n) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
      (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hp₀t : MDifferentiableAt (𝓡 n) I p₀ (γ t) :=
      hp₀_sm.mdifferentiableAt (by simp)
    set w : TangentSpace (𝓡 n) (γ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)
    have hmf : mfderiv 𝓘(ℝ, ℝ) I (p₀ ∘ γ) t (1 : ℝ) = mfderiv (𝓡 n) I p₀ (γ t) w :=
      mfderiv_comp_apply t hp₀t hγt (1 : ℝ)
    have hinner : k * inner ℝ (mfderiv (𝓡 n) I p₀ (γ t) w) (mfderiv (𝓡 n) I p₀ (γ t) w) =
        inner ℝ w w := by
      have h1 : g₁.inner (p₀ (γ t)) (mfderiv (𝓡 n) I p₀ (γ t) w)
          (mfderiv (𝓡 n) I p₀ (γ t) w) = inner ℝ w w := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
        exact (ContMDiffRiemannianMetric.inner_riemannianBundle g₁ _ _ _).symm.trans
          (hp₀_isom.inner_mfderiv (γ t) w w)
      rwa [ContMDiffRiemannianMetric.rescale_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h1
    have hnorm : Real.sqrt k * ‖mfderiv (𝓡 n) I p₀ (γ t) w‖ = ‖w‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← Real.sqrt_mul hk.le, hinner]
    change ENNReal.ofReal (Real.sqrt k) * ‖mfderiv 𝓘(ℝ, ℝ) I (p₀ ∘ γ) t (1 : ℝ)‖ₑ = ‖w‖ₑ
    rw [hmf, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg k), hnorm]
  calc ENNReal.ofReal (Real.sqrt k) * riemannianEDist I (p₀ u) (p₀ v)
      ≤ ENNReal.ofReal (Real.sqrt k) * pathELength I (p₀ ∘ γ) 0 1 := by
        refine mul_le_mul_right ?_ _
        exact riemannianEDist_le_pathELength hcomp_sm (by simp [hγ0]) (by simp [hγ1]) zero_le_one
    _ = pathELength (𝓡 n) γ 0 1 := hlen

/-- **Spherical diameter rigidity (pointwise distance form)**: if `(M, g)` is a compact, connected,
boundaryless smooth Riemannian `n`-manifold (`2 ≤ n = Module.finrank ℝ E`) of constant sectional
curvature `k > 0` admitting two points at distance at least `π / √k`, then `(M, g)` is globally
smoothly isometric to the round `n`-sphere of radius `1 / √k`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hK : ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k)
    (hdist : ∃ x y : M, Real.pi / Real.sqrt k ≤ dist x y) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) := by
  obtain ⟨x, y, hxy⟩ := hdist
  obtain ⟨Γ₀, p₀, -, hcancel₀, -, hsurj₀, hp₀_isom, hfib₀⟩ :=
    exists_spherical_covering_core hn rfl hk hK
  obtain ⟨x0, hx0⟩ := hsurj₀ x
  obtain ⟨y0, hy0⟩ := hsurj₀ y
  have hpi_le_of_mem : ∀ z, p₀ z = y → ENNReal.ofReal Real.pi ≤
      riemannianEDist (𝓡 (Module.finrank ℝ E)) x0 z := fun z hz ↦ by
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hed : ENNReal.ofReal (Real.pi / Real.sqrt k) ≤ riemannianEDist I (p₀ x0) (p₀ z) := by
      rw [hx0, hz, ← IsRiemannianManifold.out (I := I) x y, edist_dist]
      exact ENNReal.ofReal_le_ofReal hxy
    calc ENNReal.ofReal Real.pi
        = ENNReal.ofReal (Real.sqrt k) * ENNReal.ofReal (Real.pi / Real.sqrt k) := by
          rw [← ENNReal.ofReal_mul hsqrt_pos.le, mul_div_cancel₀ _ hsqrt_pos.ne']
      _ ≤ ENNReal.ofReal (Real.sqrt k) * riemannianEDist I (p₀ x0) (p₀ z) :=
          mul_le_mul_right hed _
      _ ≤ riemannianEDist (𝓡 (Module.finrank ℝ E)) x0 z :=
          sqrt_mul_riemannianEDist_le_of_rescale_localIsometry hk hp₀_isom x0 z
  have hsub : Subsingleton Γ₀ := by
    refine ⟨fun γ₁ γ₂ ↦ ?_⟩
    have h1 : γ₁ • y0 = -x0 := eq_neg_of_pi_le_riemannianEDist_sphere x0 (γ₁ • y0)
      (hpi_le_of_mem (γ₁ • y0) (((hfib₀ (γ₁ • y0) y0).mpr ⟨γ₁, rfl⟩).trans hy0))
    have h2 : γ₂ • y0 = -x0 := eq_neg_of_pi_le_riemannianEDist_sphere x0 (γ₂ • y0)
      (hpi_le_of_mem (γ₂ • y0) (((hfib₀ (γ₂ • y0) y0).mpr ⟨γ₂, rfl⟩).trans hy0))
    exact IsCancelSMul.right_cancel γ₁ γ₂ y0 (h1.trans h2.symm)
  have hinj₀ : Injective p₀ := by
    intro u v hpuv
    obtain ⟨γ, hγ⟩ := (hfib₀ u v).mp hpuv
    dsimp only at hγ
    rw [Subsingleton.elim γ 1, one_smul] at hγ
    exact hγ.symm
  let gS := TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
    (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))
  let p : TauCeti.WithMetric gS → M := p₀ ∘ TauCeti.WithMetric.ofWithMetric
  have hp_isom : IsLocalRiemannianIsometry (𝓡 (Module.finrank ℝ E)) I p :=
    isLocalRiemannianIsometry_of_rescale_covering hk hp₀_isom
  have hof_surj : Surjective (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gS → _) := by
    rw [← TauCeti.WithMetric.coe_homeomorph gS]
    exact (TauCeti.WithMetric.homeomorph gS).surjective
  have hp_bij : Bijective p :=
    ⟨hinj₀.comp TauCeti.WithMetric.ofWithMetric_injective, hsurj₀.comp hof_surj⟩
  exact ⟨(riemannianIsometryOfBijective hp_isom hp_bij).symm⟩

end DiameterRigidity

/-! ### 5. Isometry converse and concrete round-sphere witness -/

end TauCeti.Manifold

end
