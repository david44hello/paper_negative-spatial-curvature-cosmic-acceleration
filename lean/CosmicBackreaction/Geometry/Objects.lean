-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.ChartBridge

@[expose] public section

/-!
# Intrinsic tensors, and when chart components belong to them

`τ : X → Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ` is a field of bilinear forms on the tangent spaces in the sense of the
library, `w : X → Coord3` a vector field. `Agrees T τ` says that the chart components `T` of `Defs.lean` are the
components of `τ`.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

section Agreement

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [ChartedSpace Coord3 X]
  [IsManifold (𝓡 3) ∞ X]

/-- The chart components `T` are the components of the intrinsic field `τ`, in every chart. -/
def Agrees (T : Components X) (τ : X → Gram Coord3) : Prop :=
  ∀ (x : X) (y : Coord3), y ∈ (chartAt Coord3 x).target →
    T x y = matrix3 ((τ ((chartAt Coord3 x).symm y)).pull (diff (chartAt Coord3 x).symm y))

/-- The chart components of the vector field `W` are those of the intrinsic field `w`. -/
def VecAgrees (W : VecField X) (w : X → Coord3) : Prop :=
  ∀ (x : X) (y : Coord3), y ∈ (chartAt Coord3 x).target →
    diff (chartAt Coord3 x).symm y (∑ k, W.comp x k y • e k) = w ((chartAt Coord3 x).symm y)

end Agreement

section Intrinsic

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] (G : Riemannian X)

/-- The covariant derivative `u ↦ ∇ᵤ w` of a vector field. -/
abbrev covField (w : X → Coord3) : X → Coord3 →L[ℝ] Coord3 :=
  (tangentBundle X).covariantDerivative G.leviCivita w

/-- The divergence of a field of bilinear forms, `(div τ)(z) = ∑ᵢ (∇_{bᵢ} τ)(bᵢ, z)`. -/
abbrev divTensor (τ : X → Gram Coord3) : X → Coord3 →L[ℝ] ℝ :=
  (tangentBundle X).dual.covariantDivergence G (G.leviCivita.hom 0) τ

/-- The conformal Killing operator `(Lw)(u, v) = ⟨∇ᵤw, v⟩ + ⟨∇ᵥw, u⟩ - ⅔ (div w) ⟨u, v⟩`. -/
def killingField (w : X → Coord3) (x : X) : Gram Coord3 :=
  G x ∘L covField G w x + (G x ∘L covField G w x).flip -
    (2 / 3 * LinearMap.trace ℝ Coord3 (covField G w x).toLinearMap) • G x

/-- The tensor `S = 2 (D²φ - ⅓ (Δφ) g)`. -/
def shearField (φ : X → ℝ) (x : X) : Gram Coord3 :=
  (2 : ℝ) • (hessian G φ x - (1 / 3 * laplacian G φ x) • G x)

/-- The inner product `⟨τ, τ'⟩` of two bilinear forms on the tangent space at `x`. -/
abbrev formInner (τ τ' : X → Gram Coord3) (x : X) : ℝ := (G x).hom (G x).dual (τ x) (τ' x)

/-- A smooth symmetric field of bilinear forms. -/
structure SmoothSym (τ : X → Gram Coord3) : Prop where
  smooth : (tangentBundle X).gram.SmoothSection ⊤ τ
  symm (x : X) (u v : Coord3) : τ x u v = τ x v u

/-- The trace with respect to the metric vanishes. -/
def TraceZero (τ : X → Gram Coord3) : Prop := ∀ x, Gram.trace (G x) (τ x) = 0

end Intrinsic

end CosmicBackreaction

end
