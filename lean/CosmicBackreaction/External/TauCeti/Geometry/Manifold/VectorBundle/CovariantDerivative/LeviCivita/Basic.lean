/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.Riemannian.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.MFDeriv.Prod
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import CosmicBackreaction.External.TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Koszul formula for Levi-Civita connections

A covariant derivative `∇` on the tangent bundle of a Riemannian manifold is a *Levi-Civita
connection*, or *Riemannian connection*, if it is torsion free and compatible with the metric.
Mathlib states this as `CovariantDerivative.IsLeviCivitaConnection`, constructs such a connection,
`CovariantDerivative.leviCivitaConnection`, and proves that it is unique on differentiable sections,
`CovariantDerivative.IsLeviCivitaConnection.uniqueness`. This file develops the right-hand side of
the Koszul formula

`2 ⟪∇_X Y, Z⟫ = X ⟪Y, Z⟫ + Y ⟪Z, X⟫ - Z ⟪X, Y⟫ + ⟪[X, Y], Z⟫ - ⟪[X, Z], Y⟫ - ⟪[Y, Z], X⟫`

as an object in its own right. It involves the metric only, so it is packaged as a standalone
function `TauCeti.Manifold.koszul`. The Koszul formula in that form is
`IsLeviCivitaConnection.two_inner_eq_koszul`, and for Mathlib's connection
`two_inner_leviCivitaConnection_eq_koszul`; this is the shape in which
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity` reads the
connection in a local frame. The converse direction `isLeviCivitaConnection_iff` shows nothing is
lost in the passage to `koszul`: a connection satisfying the Koszul formula is automatically torsion
free and metric.

Two covariant derivatives can only be compared through sections that are differentiable at the
point under consideration, because `CovariantDerivative` puts no constraint whatsoever on the
value of `∇ σ` for a nowhere differentiable section `σ`. Mathlib's uniqueness is accordingly
stated for `Y` differentiable at `x`; `IsLeviCivitaConnection.difference_eq_zero` repackages it as
the vanishing of the endomorphism-valued one-form `CovariantDerivative.difference ∇ ∇'`.

## Main definitions and results

* `Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_ofIsContMDiffRiemannianBundle`:
  reinstalling the packaged tangent-bundle metric preserves its Levi-Civita connection.
* `TauCeti.Manifold.koszul` and `TauCeti.Manifold.koszul_apply`: the right-hand side of the Koszul
  formula, a function of the Riemannian metric alone, and its defining formula.
* `CovariantDerivative.IsLeviCivitaConnection.two_inner_eq_koszul`: the Koszul formula, and
  `CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul` for Mathlib's connection.
* `CovariantDerivative.isLeviCivitaConnection_iff`: the Koszul formula characterises the
  Levi-Civita connections.
* `CovariantDerivative.IsLeviCivitaConnection.difference_eq_zero`: uniqueness of the Levi-Civita
  connection, as the vanishing of the difference of two of them.
* `TauCeti.Manifold.koszul_sub_koszul_swap_first_two` and
  `TauCeti.Manifold.koszul_add_koszul_swap_last_two`: the two symmetries of the Koszul expression
  from which the converse direction is read off.
* `TauCeti.Manifold.tensorialAt_koszul_third` and `TauCeti.Manifold.tensorialAt_koszul_first`: the
  Koszul expression is tensorial in its last argument and in its first.
* `TauCeti.Manifold.koszul_add_second` and `TauCeti.Manifold.koszul_smul_second`: additivity and
  the Leibniz rule in the middle argument, the slot which the connection differentiates.
* `TauCeti.Manifold.two_apply_eq_koszulBilinear_of_apply_sub_apply_eq_mlieBracket`: the Koszul
  formula at a single point, for an operator that is torsion free and obeys the product rule of `b`
  there.
* `TauCeti.Manifold.two_apply_eq_koszulBilinear_of_isTorsionFree` and
  `TauCeti.Manifold.isTorsionFree_of_two_apply_eq_koszulBilinear`: the Koszul formula for a
  symmetric pairing `b` and a torsion-free connection obeying the product rule of `b`, and the
  torsion-freeness of a connection satisfying it when `b` is nondegenerate along differentiable
  vector fields. Neither needs a finite-dimensional model, completeness, or positivity.
* `TauCeti.Manifold.koszulBilinear_mpullback`: the Koszul expression of a pairing is natural under
  maps with invertible differentials pulling one pairing back to the other.
* `TauCeti.Manifold.koszulBilinear_sub_two_mul_apply_eq_derivBilinearTensor`: along a torsion-free
  connection, the Koszul expression of a symmetric pairing `b` differs from `2 b(∇_X Y, Z)` by
  `(∇_X b)(Y, Z) + (∇_Y b)(X, Z) - (∇_Z b)(X, Y)`.

## References

* [mathlib4#36845](https://github.com/leanprover-community/mathlib4/pull/36845): the first-slot
  tensoriality and second-slot Leibniz identities follow its design.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 2, Thm. 3.6.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2018, Thm. 5.10.
* A. L. Besse, *Einstein Manifolds*, Springer (1987), Section 1.K, Theorem 1.174: the first
  variation of the Levi-Civita connection, obtained by differentiating the Koszul formula.
-/

public section

open Bundle FiberBundle NormedSpace VectorField
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Nondegeneracy of the metric along differentiable sections -/

/-! ### The Koszul expression -/

namespace Manifold

variable (I) in
/-- The right-hand side of the Koszul formula for a pointwise bilinear pairing `b`. -/
def koszulBilinear
    (b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ b y (Y y) (Z y)) x (X x)
    + mvfderiv I (fun y ↦ b y (Z y) (X y)) x (Y x)
    - mvfderiv I (fun y ↦ b y (X y) (Y y)) x (Z x)
    + b x (mlieBracket I X Y x) (Z x)
    - b x (mlieBracket I X Z x) (Y x)
    - b x (mlieBracket I Y Z x) (X x)

/-- The defining formula for the Koszul expression of a pointwise bilinear pairing. -/
theorem koszulBilinear_apply
    (b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    koszulBilinear I b X Y Z x =
      mvfderiv I (fun y ↦ b y (Y y) (Z y)) x (X x)
        + mvfderiv I (fun y ↦ b y (Z y) (X y)) x (Y x)
        - mvfderiv I (fun y ↦ b y (X y) (Y y)) x (Z x)
        + b x (mlieBracket I X Y x) (Z x)
        - b x (mlieBracket I X Z x) (Y x)
        - b x (mlieBracket I Y Z x) (X x) := (rfl)

variable
  {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

section Naturality

variable [CompleteSpace E] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {b' : (y : N) → TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} {f : M → N}

/-- **Naturality of the bilinear Koszul expression.** Let `f : M → N` be a map with invertible
differentials, `C²` at `x`, which pulls the pairing `b'` on `N` back to the pairing `b` on `M`,
`b_y(v, w) = b'_{f y}(df_y v, df_y w)`. Suppose that `b'` pairs vector fields differentiable at
`f x` to a function differentiable at `f x`. Then the Koszul expression of `b` on the pullbacks of
three vector fields differentiable at `f x` is the Koszul expression of `b'` on the fields
themselves, evaluated at `f x`. -/
theorem koszulBilinear_mpullback (hf : ContMDiffAt I J 2 f x)
    (hinv : ∀ y, (mfderiv I J f y).IsInvertible)
    (hb : ∀ y (v w : TangentSpace I y),
      b y v w = b' (f y) (mfderiv I J f y v) (mfderiv I J f y w))
    (hb' : ∀ ⦃V W : Π y : N, TangentSpace J y⦄, MDiffAt (T% V) (f x) → MDiffAt (T% W) (f x) →
      MDiffAt (fun y ↦ b' y (V y) (W y)) (f x))
    {X Y Z : Π y : N, TangentSpace J y} (hX : MDiffAt (T% X) (f x))
    (hY : MDiffAt (T% Y) (f x)) (hZ : MDiffAt (T% Z) (f x)) :
    koszulBilinear I b (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x =
      koszulBilinear J b' X Y Z (f x) := by
  -- Pairing two pulled-back fields with `b` is pairing the fields with `b'`, composed with `f`.
  have hpair (V W : Π y : N, TangentSpace J y) :
      (fun y ↦ b y (mpullback I J f V y) (mpullback I J f W y)) =
        (fun y ↦ b' y (V y) (W y)) ∘ f := by
    funext y
    simp only [hb, mpullback_apply, (hinv y).self_apply_inverse, Function.comp_apply]
  -- Directional derivatives of the pairings: the chain rule through `f`.
  have hd {V W : Π y : N, TangentSpace J y} (U : Π y : N, TangentSpace J y)
      (hV : MDiffAt (T% V) (f x)) (hW : MDiffAt (T% W) (f x)) :
      mvfderiv I (fun y ↦ b y (mpullback I J f V y) (mpullback I J f W y)) x
          (mpullback I J f U x) =
        mvfderiv J (fun y ↦ b' y (V y) (W y)) (f x) (U (f x)) := by
    rw [hpair, mvfderiv_comp_apply x (hb' hV hW) (hf.mdifferentiableAt (by simp)),
      mpullback_apply, (hinv x).self_apply_inverse]
  -- Lie brackets: Mathlib's naturality of the Lie bracket under pullback.
  have hbr {V W : Π y : N, TangentSpace J y} (hV : MDiffAt (T% V) (f x))
      (hW : MDiffAt (T% W) (f x)) :
      mlieBracket I (mpullback I J f V) (mpullback I J f W) x =
        mpullback I J f (mlieBracket J V W) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (mpullback_mlieBracket hV hW hf (by simp)).symm
  have hval (V W : Π y : N, TangentSpace J y) :
      b x (mpullback I J f V x) (mpullback I J f W x) = b' (f x) (V (f x)) (W (f x)) :=
    congr_fun (hpair V W) x
  rw [koszulBilinear_apply, koszulBilinear_apply, hd X hY hZ, hd Y hZ hX, hd Z hX hY, hbr hX hY,
    hbr hX hZ, hbr hY hZ, hval, hval, hval]

end Naturality

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The right-hand side of the Koszul formula,

`X ⟪Y, Z⟫ + Y ⟪Z, X⟫ - Z ⟪X, Y⟫ + ⟪[X, Y], Z⟫ - ⟪[X, Z], Y⟫ - ⟪[Y, Z], X⟫`,

evaluated at `x`. It depends on the Riemannian metric alone; for the Levi-Civita connection `∇` of
that metric it computes `2 ⟪∇_X Y, Z⟫`, by
`CovariantDerivative.IsLeviCivitaConnection.two_inner_eq_koszul`. -/
def koszul (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  koszulBilinear I (fun _ ↦ innerSL ℝ) X Y Z x

/-- The defining formula for the Koszul expression, available outside the module where
`TauCeti.Manifold.koszul` is defined. -/
theorem koszul_apply (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    koszul I X Y Z x =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x)
        + mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (Y x)
        - mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (Z x)
        + inner ℝ (mlieBracket I X Y x) (Z x)
        - inner ℝ (mlieBracket I X Z x) (Y x)
        - inner ℝ (mlieBracket I Y Z x) (X x) := (rfl)

section InnerDifferentiability

variable [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The pointwise inner product of two sections of the tangent bundle that are differentiable at
`x` is differentiable at `x`. This is the tangent-bundle specialisation of
`MDifferentiableAt.inner_bundle`. Unlike Mathlib's `MDifferentiableAt.inner_bundle'`, it needs
only `IsManifold I 1 M`. -/
theorem mdifferentiableAt_inner (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ inner ℝ (Y y) (Z y)) x :=
  MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
    (b := id) hY hZ

end InnerDifferentiability

end Manifold

end TauCeti

/-! ### Levi-Civita connections and the Koszul expression -/

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

/-- **The Koszul formula**: for a Levi-Civita connection, `2 ⟪∇_X Y, Z⟫` is the Koszul expression
of the metric. Mathlib's `CovariantDerivative.IsLeviCivitaConnection.apply_eq` is the same identity
with the expression written out; this form is the one `TauCeti.Manifold.koszul` controls. -/
theorem IsLeviCivitaConnection.two_inner_eq_koszul (h : cov.IsLeviCivitaConnection)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * inner ℝ (cov Y x (X x)) (Z x) = TauCeti.Manifold.koszul I X Y Z x := by
  have hk := h.apply_eq I hX hY hZ
  -- Reduce the beta-redexes introduced by the local notations in `apply_eq`.
  simp only at hk
  rw [hk, TauCeti.Manifold.koszul_apply, mlieBracket_swap_apply (V := Y),
    mlieBracket_swap_apply (V := Z) (W := Y), real_inner_comm (Y x) (mlieBracket I X Z x),
    real_inner_comm (Z x) (mlieBracket I X Y x), real_inner_comm (X x) (mlieBracket I Y Z x)]
  simp only [inner_neg_right]
  ring

/-- **The Koszul formula** for Mathlib's Levi-Civita connection
`CovariantDerivative.leviCivitaConnection`, in terms of `TauCeti.Manifold.koszul`. -/
theorem two_inner_leviCivitaConnection_eq_koszul (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * inner ℝ (leviCivitaConnection I M Y x (X x)) (Z x) =
      TauCeti.Manifold.koszul I X Y Z x :=
  (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).two_inner_eq_koszul hX hY hZ

end CovariantDerivative
