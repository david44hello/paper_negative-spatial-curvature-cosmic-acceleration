/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic. Shortened: declarations that are not needed here are left out.
module

public import CosmicBackreaction.External.TauCeti.Analysis.InnerProductSpace.Gram.Pair
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# Sectional curvature

For a metric-compatible connection, the sectional curvature of the tangent plane spanned by
linearly independent vectors `u, v` is

`<R(u, v)v, u> / det(Gram(u, v))`.

This file defines that quotient for a smooth metric-compatible connection on a Riemannian tangent
bundle and packages the pointwise and global constant-sectional-curvature predicates.  The
quotient is defined for all pairs, as is conventional for an algebraic API; the geometric
predicates quantify only over linearly independent pairs, where the Gram determinant is strictly
positive.  Metric compatibility supplies the curvature symmetries that make the quotient
independent of the chosen basis of the tangent plane; no torsion-free hypothesis is needed.

The constant-curvature tensor `R(w, u)v = κ * (<u, v> * w - <w, v> * u)` has sectional
curvature `κ`, fixing the sign convention and providing the form used to state constant negative
curvature.

The definition and convention follow J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
Springer GTM 176 (2018), Chapter 8, pp. 250–254 (Proposition 8.36).  The curvature convention is
`R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`.

## Main definitions

* `CovariantDerivative.sectionalCurvature`: sectional curvature evaluated on two spanning vectors.
* `CovariantDerivative.HasSectionalCurvatureAt`: every tangent two-plane at a point has a given
  sectional curvature.
* `CovariantDerivative.HasConstantSectionalCurvature`: every tangent two-plane at every point has
  the same sectional curvature.

## Main results

* `CovariantDerivative.hasSectionalCurvatureAt_of_finrank_le_one` and
  `CovariantDerivative.HasSectionalCurvatureAt.eq_of_one_lt_finrank`: in dimension at most one
  every `k` is a sectional curvature, since there are no tangent two-planes; from dimension two on
  the sectional curvature at a point is unique.
* `CovariantDerivative.forall_sectionalCurvature_le_fixed_iff` and
  `CovariantDerivative.forall_le_sectionalCurvature_fixed_iff`: an upper or lower sectional bound
  on the two-planes containing a fixed vector is equivalent to the corresponding bound on all
  curvature numerators with that vector in the second slot, the interface for radial curvature
  bounds.
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Manifold Matrix

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E)

/-- The sectional curvature evaluated on the tangent vectors `u` and `v`:
`<R(u,v)v,u> / det(Gram(u,v))`.

Its geometric use is on linearly independent vectors.  Defining the quotient on all pairs makes
it an ordinary real-valued function; the constant-curvature predicates below impose linear
independence explicitly. -/
def sectionalCurvature (_hcov : CovariantDerivative.IsMetricCompatible
    (V := fun x : M ↦ TangentSpace I x) cov) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  inner ℝ (curvature x u v v) u / (Matrix.gram ℝ ![u, v]).det

/-- The defining quotient for sectional curvature. -/
@[simp]
theorem sectionalCurvature_apply (hcov : CovariantDerivative.IsMetricCompatible
    (V := fun x : M ↦ TangentSpace I x) cov) (x : M)
    (u v : TangentSpace I x) :
    cov.sectionalCurvature hcov x u v =
      inner ℝ (curvature x u v v) u / (Matrix.gram ℝ ![u, v]).det :=
  (rfl)

/-- A connection has sectional curvature `k` at `x` when every tangent two-plane at `x` has
sectional curvature `k`. -/
def HasSectionalCurvatureAt (hcov : CovariantDerivative.IsMetricCompatible
    (V := fun x : M ↦ TangentSpace I x) cov) (x : M) (k : ℝ) : Prop :=
  ∀ (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    cov.sectionalCurvature hcov x u v = k

/-- The pointwise characterization of having prescribed sectional curvature. -/
theorem hasSectionalCurvatureAt_iff (hcov : CovariantDerivative.IsMetricCompatible
    (V := fun x : M ↦ TangentSpace I x) cov) (x : M) (k : ℝ) :
    cov.HasSectionalCurvatureAt hcov x k ↔
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        cov.sectionalCurvature hcov x u v = k :=
  Iff.rfl

variable {cov} in
/-- Evaluate the prescribed sectional curvature of a linearly independent tangent pair. -/
theorem HasSectionalCurvatureAt.sectionalCurvature_eq
    {hcov : CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) cov} {x : M} {k : ℝ}
    (h : cov.HasSectionalCurvatureAt hcov x k) (u v : TangentSpace I x)
    (huv : LinearIndependent ℝ ![u, v]) : cov.sectionalCurvature hcov x u v = k :=
  h u v huv

/-- A connection has constant sectional curvature `k` when it has sectional curvature `k` at
every point. -/
def HasConstantSectionalCurvature (hcov : CovariantDerivative.IsMetricCompatible
    (V := fun x : M ↦ TangentSpace I x) cov) (k : ℝ) : Prop :=
  ∀ x : M, cov.HasSectionalCurvatureAt hcov x k

variable {cov} in
/-- Constant sectional curvature specializes to the prescribed curvature at each point. -/
theorem HasConstantSectionalCurvature.hasSectionalCurvatureAt
    {hcov : CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) cov} {k : ℝ}
    (h : cov.HasConstantSectionalCurvature hcov k) (x : M) :
    cov.HasSectionalCurvatureAt hcov x k :=
  h x

/-- The algebraic constant-curvature tensor with parameter `k` has sectional curvature `k` on
every tangent two-plane at the point. -/
theorem hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_inner_sub
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) cov) (x : M) (k : ℝ)
    (h : ∀ w u v : TangentSpace I x, curvature x w u v =
      k • (inner ℝ u v • w - inner ℝ w v • u)) :
    cov.HasSectionalCurvatureAt hcov x k := by
  intro u v huv
  rw [sectionalCurvature_apply, h u v v,
    div_eq_iff (Matrix.det_gram_ne_zero_iff_linearIndependent.2 huv),
    Matrix.real_det_gram_fin_two]
  simp only [inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm v u]
  ring

/-- If the curvature tensor has the constant-curvature form with the same parameter at every
point, then the connection has constant sectional curvature with that parameter. -/
theorem hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) cov) (k : ℝ)
    (h : ∀ (x : M) (w u v : TangentSpace I x), curvature x w u v =
      k • (inner ℝ u v • w - inner ℝ w v • u)) :
    cov.HasConstantSectionalCurvature hcov k := fun x =>
  cov.hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_inner_sub hcov x k (h x)

end CovariantDerivative
