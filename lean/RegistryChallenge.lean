-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Only negative spatial curvature unlocks cosmic acceleration without dark energy: the compared theorems

This file imports Mathlib only. It repeats the definitions of `CosmicBackreaction/Defs.lean` and states the theorems
with open proofs. The library proves all of them.
-/

open scoped Manifold ContDiff
open MeasureTheory Set Filter Topology

noncomputable section

namespace CosmicBackreaction

/-! ## The objects of the paper, in the words of Mathlib

A closed Riemannian 3-manifold is a compact connected smooth manifold modelled on `ℝ³` with a smooth
Riemannian metric of Mathlib. Curvature, Hessian, divergence and the conformal Killing operator are
the usual coordinate formulas in the charts of the manifold. The value of a tensor at the point `x` is
read in the chart at `x`.

Where mathematics has no value, Lean gives one: a derivative that does not exist, a quotient by zero, and the integral
or average of a function that is not integrable are 0. The comments describe the intended case: differentiable functions,
points `y` in the target of the chart, averages over a finite volume, `Var(θ) > 0`, `d ≠ 0`, `H ≠ 0` and `Df ≠ 0` where
one divides by them.
-/

/-! ## Tensor calculus in coordinates -/

/-- The coordinate space `ℝ³`. -/
abbrev Coord3 := EuclideanSpace ℝ (Fin 3)

/-- Real 3 × 3 matrices, the components of a tensor with two lower indices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The standard coordinate vector `eᵢ`. -/
def e (i : Fin 3) : Coord3 := EuclideanSpace.single i 1

/-- The coordinate derivative `∂ᵢ f`. -/
def partialCoord (i : Fin 3) (f : Coord3 → ℝ) (y : Coord3) : ℝ := fderiv ℝ f y (e i)

/-- The Christoffel symbol `Γᵏᵢⱼ = ½ hᵏˡ (∂ᵢ hₗⱼ + ∂ⱼ hᵢₗ - ∂ₗ hᵢⱼ)` of a metric with components `h`. -/
def christoffel (h : Coord3 → Mat3) (k i j : Fin 3) (y : Coord3) : ℝ :=
  ∑ l, (h y)⁻¹ k l *
    (partialCoord i (fun z ↦ h z l j) y + partialCoord j (fun z ↦ h z i l) y -
      partialCoord l (fun z ↦ h z i j) y) / 2

/-- The Ricci tensor `Rᵢⱼ = ∂ₖ Γᵏᵢⱼ - ∂ᵢ Γᵏₖⱼ + Γᵏₖₗ Γˡᵢⱼ - Γᵏᵢₗ Γˡₖⱼ` (positive on round spheres). -/
def ricci (h : Coord3 → Mat3) (i j : Fin 3) (y : Coord3) : ℝ :=
  let Γ := christoffel h
  ∑ k, (partialCoord k (Γ k i j) y - partialCoord i (Γ k k j) y +
    ∑ l, (Γ k k l y * Γ l i j y - Γ k i l y * Γ l k j y))

/-- The covariant derivative `∇ᵢ Wᵏ = ∂ᵢ Wᵏ + Γᵏᵢₗ Wˡ` of a vector field with components `w`. -/
def covVector (h : Coord3 → Mat3) (w : Fin 3 → Coord3 → ℝ) (i k : Fin 3) (y : Coord3) : ℝ :=
  partialCoord i (w k) y + ∑ l, christoffel h k i l y * w l y

/-- The covariant derivative `∇ₖ Tᵢⱼ = ∂ₖ Tᵢⱼ - Γˡₖᵢ Tₗⱼ - Γˡₖⱼ Tᵢₗ`. -/
def covTensor (h T : Coord3 → Mat3) (k i j : Fin 3) (y : Coord3) : ℝ :=
  partialCoord k (fun z ↦ T z i j) y -
    ∑ l, (christoffel h l k i y * T y l j + christoffel h l k j y * T y i l)

/-! ## Metrics, tensors and vector fields on a 3-manifold -/

section Manifold

variable (X : Type) [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]

/-- A smooth Riemannian metric on a 3-manifold (Mathlib's structure). -/
abbrev Metric3 :=
  Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ Coord3 (TangentSpace (𝓡 3) (M := X))

/-- A smooth symmetric tensor field with two lower indices. Smooth means: a smooth section of the vector bundle
of bilinear forms on the tangent spaces, with the manifold structure that Mathlib gives to the total space of
this bundle. It is the same condition as in Mathlib's structure `ContMDiffRiemannianMetric`. -/
structure SymTensor where
  /-- the bilinear form on each tangent space -/
  form (x : X) : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ
  symm (x : X) (v w : TangentSpace (𝓡 3) x) : form x v w = form x w v
  smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ)) ∞
    (fun x ↦ Bundle.TotalSpace.mk' (Coord3 →L[ℝ] Coord3 →L[ℝ] ℝ) x (form x))

/-- A smooth vector field. -/
structure VecField where
  /-- the vector at each point -/
  vec (x : X) : TangentSpace (𝓡 3) x
  smooth : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x ↦ (⟨x, vec x⟩ : TangentBundle (𝓡 3) X))

/-- The components of a tensor field with two lower indices: `T x y` is the matrix of components in
the chart at `x`, at the point with the coordinates `y`. -/
abbrev Components := X → Coord3 → Mat3

variable {X}

/-- The coordinates of the point `x` in the chart at `x`. -/
def here (x : X) : Coord3 := chartAt Coord3 x x

/-- A function in the coordinates of the chart at `x`. -/
def inChart (f : X → ℝ) (x : X) : Coord3 → ℝ := f ∘ (chartAt Coord3 x).symm

/-- The components `b(∂ᵢ, ∂ⱼ)` of a field of bilinear forms. -/
def components (b : ∀ x : X, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) :
    Components X := fun x y ↦
  let ψ := (chartAt Coord3 x).symm
  let dψ := mfderiv (𝓡 3) (𝓡 3) ψ y
  Matrix.of fun i j ↦ b (ψ y) (dψ (e i)) (dψ (e j))

/-- The components of a symmetric tensor field. -/
def SymTensor.comp (σ : SymTensor X) : Components X := components σ.form

/-- The components `Wᵏ` of a vector field in the chart at `x`. -/
def VecField.comp (W : VecField X) (x : X) (k : Fin 3) (y : Coord3) : ℝ :=
  let z := (chartAt Coord3 x).symm y
  (show Coord3 from mfderiv (𝓡 3) (𝓡 3) (chartAt Coord3 x) z (W.vec z)) k

namespace Metric3

variable (g : Metric3 X)

/-- The components `gᵢⱼ` of the metric. -/
def coeff : Components X := components g.inner

/-- The inverse metric `gⁱʲ` at the point `x`. -/
def inv (x : X) : Mat3 := (g.coeff x (here x))⁻¹

/-- The Hessian `DᵢDⱼ f = ∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f`. -/
def hessian (f : X → ℝ) : Components X := fun x y ↦
  Matrix.of fun i j ↦ partialCoord i (partialCoord j (inChart f x)) y -
    (∑ k, christoffel (g.coeff x) k i j y * partialCoord k (inChart f x) y)

/-- The trace `gⁱʲ Tᵢⱼ`, at the point with coordinates `y` in the chart at `x`. -/
def trace (T : Components X) (x : X) (y : Coord3) : ℝ :=
  ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * T x y i j

/-- The Laplace–Beltrami operator `Δ f = gⁱʲ DᵢDⱼ f`. -/
def laplacian (f : X → ℝ) (x : X) : ℝ := g.trace (g.hessian f) x (here x)

/-- The scalar curvature `R = gⁱʲ Rᵢⱼ`. -/
def scalarCurvature (x : X) : ℝ := ∑ i, ∑ j, g.inv x i j * ricci (g.coeff x) i j (here x)

/-- The gradient `Dⁱ f = gⁱʲ ∂ⱼ f`. -/
def gradient (f : X → ℝ) (x : X) (i : Fin 3) : ℝ :=
  ∑ j, g.inv x i j * partialCoord j (inChart f x) (here x)

/-- `Rᵢⱼ Dⁱf Dʲf`. -/
def ricciGradient (f : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, ricci (g.coeff x) i j (here x) * g.gradient f x i * g.gradient f x j

/-- The pointwise inner product `Aᵢⱼ Bⁱʲ`. -/
def pairing (A B : Components X) (x : X) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, g.inv x i k * g.inv x j l * A x (here x) i j * B x (here x) k l

/-- The pointwise square `|A|² = Aᵢⱼ Aⁱʲ`. -/
def normSq (A : Components X) (x : X) : ℝ := g.pairing A A x

/-- The divergence `Dʲ Tᵢⱼ`. -/
def divergence (T : Components X) (x : X) (i : Fin 3) : ℝ :=
  ∑ j, ∑ k, g.inv x j k * covTensor (g.coeff x) (T x) k i j (here x)

/-- The conformal Killing operator `(LW)ᵢⱼ = DᵢWⱼ + DⱼWᵢ - ⅔ gᵢⱼ DₖWᵏ`. -/
def conformalKilling (W : VecField X) : Components X := fun x y ↦
  let D := covVector (g.coeff x) (W.comp x)
  Matrix.of fun i j ↦ (∑ k, (g.coeff x y j k * D i k y + g.coeff x y i k * D j k y)) -
    2 / 3 * g.coeff x y i j * (∑ k, D k k y)

/-- The tensor `S = 2 (D²φ - ⅓ g Δφ)` of the paper. -/
def shearPotential (φ : X → ℝ) : Components X := fun x y ↦
  (2 : ℝ) • (g.hessian φ x y - (1 / 3 * g.trace (g.hessian φ) x y) • g.coeff x y)

/-! ### Volume and averages -/

section Average

variable [MeasurableSpace X]

/-- `μ` is the Riemannian volume: in the chart at every point `x` it has the density `√(det g)`. -/
def IsVolume (μ : Measure X) : Prop :=
  ∀ (x : X) (s : Set Coord3), MeasurableSet s → s ⊆ (chartAt Coord3 x).target →
    μ ((chartAt Coord3 x).symm '' s) = ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (g.coeff x y).det)

/-- The Riemannian volume `dV`, see `volume_exists_unique'` for second countable Hausdorff manifolds. -/
def vol : Measure X := Classical.epsilon g.IsVolume

/-- The volume average `⟨f⟩`. -/
def mean (f : X → ℝ) : ℝ := ⨍ x, f x ∂g.vol

/-- The variance `Var(θ) = ⟨(θ - ⟨θ⟩)²⟩`. -/
def variance (θ : X → ℝ) : ℝ := g.mean fun x ↦ (θ x - g.mean θ) ^ 2

/-- Buchert's kinematic backreaction `Q = ⅔ Var(θ) - ⟨|σ|²⟩`. -/
def backreaction (θ : X → ℝ) (σ : SymTensor X) : ℝ :=
  2 / 3 * g.variance θ - g.mean (g.normSq σ.comp)

/-- `φ` is an expansion potential of `θ`: smooth with `Δφ = θ - ⟨θ⟩`. -/
def IsPotential (θ φ : X → ℝ) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧ ∀ x, g.laplacian φ x = θ x - g.mean θ

/-- The Ricci–gradient alignment ratio `K = ⟨Rᵢⱼ Dⁱφ Dʲφ⟩ / Var(θ)`. -/
def alignment (θ φ : X → ℝ) : ℝ := g.mean (g.ricciGradient φ) / g.variance θ

/-- `d = 1 - (3/2) K`. -/
def gap (θ φ : X → ℝ) : ℝ := 1 - 3 / 2 * g.alignment θ φ

/-- The Ricci–Bochner ceiling `B = (-K/d) Var(θ)`. -/
def ceiling (θ φ : X → ℝ) : ℝ := -g.alignment θ φ / g.gap θ φ * g.variance θ

end Average

/-! ### Constraint and York decomposition -/

/-- `σ` has trace zero. -/
def TraceFree (σ : SymTensor X) : Prop := ∀ x, g.trace σ.comp x (here x) = 0

/-- The momentum constraint of irrotational dust, `Dʲσᵢⱼ = ⅔ Dᵢθ`. -/
def MomentumConstraint (θ : X → ℝ) (σ : SymTensor X) : Prop :=
  ∀ x i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x)

/-- A York decomposition `σ = σL + σT`: `σL = LW` for a smooth vector field `W`, and `σT` is
trace-free and divergence-free. -/
structure IsYork (σ σL σT : SymTensor X) : Prop where
  sum (x : X) : σ.comp x (here x) = σL.comp x (here x) + σT.comp x (here x)
  longitudinal : ∃ W : VecField X, ∀ x, σL.comp x (here x) = g.conformalKilling W x (here x)
  transverse (x : X) (i : Fin 3) : g.divergence σT.comp x i = 0
  traceFree : g.TraceFree σT

end Metric3

end Manifold

/-! ## Round spheres -/

/-- The unit sphere `S³` in `ℝ⁴`. -/
abbrev Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The derivative of the inclusion of `S³` into `ℝ⁴`. -/
def sphereInclusion (p : Sphere3) : TangentSpace (𝓡 3) p →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun q : Sphere3 ↦ (q : EuclideanSpace ℝ (Fin 4))) p

/-- `(X, g)` is isometric to the round 3-sphere of radius `r`. -/
def Metric3.IsRoundSphere {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X]
    [IsManifold (𝓡 3) ∞ X] (g : Metric3 X) (r : ℝ) : Prop :=
  0 < r ∧ ∃ Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere3, ∀ (x : X) (v w : TangentSpace (𝓡 3) x),
    g.inner x v w = r ^ 2 * inner ℝ (sphereInclusion (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v))
      (sphereInclusion (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x w))

/-! ## Dust spacetimes, Einstein slices and sourced slices

An irrotational dust spacetime with `Λ = 0` in comoving synchronous slicing is given in its 3+1 form: a smooth
family of metrics `γ(t)` with expansion `θ`, shear `σ` and density `ρ`, for `t` in an open interval, with the
evolution of the metric, both constraints and Raychaudhuri's equation. No other part of Einstein's equations is used.
-/

section Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]

/-- `Rᵢⱼ vⁱ vʲ ≥ c γᵢⱼ vⁱ vʲ` for all tangent vectors `v`. -/
def Metric3.RicciGE (g : Metric3 X) (c : ℝ) : Prop :=
  ∀ (x : X) (v : Fin 3 → ℝ), c * (∑ i, ∑ j, g.coeff x (here x) i j * v i * v j) ≤
    ∑ i, ∑ j, ricci (g.coeff x) i j (here x) * v i * v j

/-- The metric is an Einstein metric, `Rᵢⱼ = 2k γᵢⱼ`. -/
def Metric3.IsEinstein (g : Metric3 X) (k : ℝ) : Prop :=
  ∀ (x : X) (i j : Fin 3), ricci (g.coeff x) i j (here x) = 2 * k * g.coeff x (here x) i j

/-- The momentum constraint with a momentum density `j`, `Dʲσᵢⱼ = ⅔ Dᵢθ - 8πG jᵢ`. The number `j x i` is the
component `jᵢ` at `x` in the chart at `x`. -/
def Metric3.SourcedConstraint (g : Metric3 X) (G : ℝ) (θ : X → ℝ) (σ : SymTensor X) (j : X → Fin 3 → ℝ) : Prop :=
  ∀ x i, g.divergence σ.comp x i =
    2 / 3 * partialCoord i (inChart θ x) (here x) - 8 * Real.pi * G * j x i

variable [MeasurableSpace X]

/-- `θ - ⟨θ⟩` is an eigenfunction of `-Δ` with the eigenvalue `l`, and it is not zero. -/
def Metric3.IsEigenmode (g : Metric3 X) (θ : X → ℝ) (l : ℝ) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ 0 < g.variance θ ∧
    ∀ x, -g.laplacian (fun y ↦ θ y - g.mean θ) x = l * (θ x - g.mean θ)

/-- The first eigenvalue `λ₁` of `-Δ` on a closed connected manifold, by its variational definition: the infimum of `⟨|Df|²⟩ / Var(f)` over
the smooth functions that are not constant. -/
def Metric3.firstEigenvalue (g : Metric3 X) : ℝ :=
  sInf {q | ∃ f : X → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ 0 < g.variance f ∧
    q = g.mean (fun x ↦ ∑ i, g.gradient f x i * partialCoord i (inChart f x) (here x)) / g.variance f}

variable (X) in
/-- The 3+1 form of an irrotational dust spacetime with `Λ = 0`, in comoving synchronous slicing, on an open time
interval `I`. The remaining equations, the trace-free evolution of the shear and `∂ₜρ = -θρ`, are not used and not
asked for. So every irrotational dust spacetime with `Λ = 0` is an instance, and the theorems hold for a larger class. -/
structure DustSpacetime where
  /-- Newton's constant -/
  G : ℝ
  /-- the time interval -/
  I : Set ℝ
  /-- the spatial metrics -/
  γ : ℝ → Metric3 X
  /-- the expansion -/
  θ : ℝ → X → ℝ
  /-- the shear -/
  σ : ℝ → SymTensor X
  /-- the density -/
  ρ : ℝ → X → ℝ
  G_pos : 0 < G
  isOpen : IsOpen I
  interval : I.OrdConnected
  smooth_metric (c : X) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord3 ↦ (γ p.1).coeff c p.2 i j) (I ×ˢ (chartAt Coord3 c).target)
  smooth_expansion :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × X ↦ θ p.1 p.2) (I ×ˢ univ)
  smooth_density :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × X ↦ ρ p.1 p.2) (I ×ˢ univ)
  /-- `∂ₜ γ = 2 (θ/3 γ + σ)` -/
  metric_evolution (t : ℝ) (ht : t ∈ I) (x : X) (v w : TangentSpace (𝓡 3) x) :
    HasDerivAt (fun s ↦ (γ s).inner x v w) (2 * (θ t x / 3 * (γ t).inner x v w + (σ t).form x v w)) t
  traceFree (t : ℝ) (ht : t ∈ I) : (γ t).TraceFree (σ t)
  /-- `R + ⅔ θ² - |σ|² = 16πG ρ` -/
  hamiltonian (t : ℝ) (ht : t ∈ I) (x : X) :
    (γ t).scalarCurvature x + 2 / 3 * θ t x ^ 2 - (γ t).normSq (σ t).comp x = 16 * Real.pi * G * ρ t x
  /-- `Dʲσᵢⱼ = ⅔ Dᵢθ` -/
  momentum (t : ℝ) (ht : t ∈ I) : (γ t).MomentumConstraint (θ t) (σ t)
  /-- `∂ₜθ = -θ²/3 - |σ|² - 4πG ρ` -/
  raychaudhuri (t : ℝ) (ht : t ∈ I) (x : X) :
    HasDerivAt (fun s ↦ θ s x)
      (-(θ t x ^ 2) / 3 - (γ t).normSq (σ t).comp x - 4 * Real.pi * G * ρ t x) t

namespace DustSpacetime

variable (D : DustSpacetime X)

/-- The volume scale factor `a(t) = V(t)^(1/3)` of closed slices. The paper divides `V(t)` by the constant `V(t₀)`, which cancels
in `ȧ/a`, `ä/a` and `q`. -/
def scale (t : ℝ) : ℝ := ((D.γ t).vol.real univ) ^ (1 / 3 : ℝ)

/-- `H = ȧ/a`. -/
def hubble (t : ℝ) : ℝ := deriv D.scale t / D.scale t

/-- The deceleration parameter `q = -ä a / ȧ²`. -/
def deceleration (t : ℝ) : ℝ := -(deriv (deriv D.scale) t * D.scale t) / deriv D.scale t ^ 2

/-- The mean density `⟨ρ⟩`. -/
def meanDensity (t : ℝ) : ℝ := (D.γ t).mean (D.ρ t)

/-- `Ω_m = 8πG ⟨ρ⟩ / (3 H²)`. -/
def omegaMatter (t : ℝ) : ℝ := 8 * Real.pi * D.G * D.meanDensity t / (3 * D.hubble t ^ 2)

/-- The kinematic backreaction of the slice at time `t`. -/
def backreaction (t : ℝ) : ℝ := (D.γ t).backreaction (D.θ t) (D.σ t)

end DustSpacetime

end Manifold

/-- **Buchert's averaged equations (2000).** For irrotational dust with `Λ = 0` on closed slices the volume scale
factor satisfies `ȧ/a = ⟨θ⟩/3` and `3 ä/a = -4πG ⟨ρ⟩ + Q`. This is proved, see `buchert_slice`. -/
def Buchert2000 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] (D : DustSpacetime Y) (t : ℝ), t ∈ D.I →
    D.hubble t = (D.γ t).mean (D.θ t) / 3 ∧
    3 * (deriv (deriv D.scale) t / D.scale t) =
      -(4 * Real.pi * D.G * D.meanDensity t) + D.backreaction t

/-- The positive eigenvalues of `-Δ` on the unit sphere `S³` are the numbers `ℓ(ℓ+2)`, `ℓ ≥ 1`. This is proved, see
`sphere_spectrum`. -/
def SphereSpectrum : Prop :=
  ∀ (g : Metric3 Sphere3), (∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w)) →
    ∀ l : ℝ, 0 < l → ((∃ θ, g.IsEigenmode θ l) ↔ ∃ n : ℕ, 1 ≤ n ∧ l = n * (n + 2))

/-! ## The objects on the 3-torus: Theorem 4, Corollary 1 and Theorem 5 (2)

A 3-torus is `ℝ³ / Λ` for the lattice `Λ` generated by three linearly independent vectors `L 0, L 1, L 2`. Its
smooth tensor fields are the smooth fields on `ℝ³` that are periodic with respect to `Λ`, and integrals over the
torus are integrals over one period cell. The paper gives all metrics of this part in these global coordinates.
The torus `[0, 2π)³` of the paper has the lattice `cube`.
-/

/-- The lattice `(2πℤ)³`, with the period `2π` in each coordinate. -/
def cube (i : Fin 3) : Coord3 := (2 * Real.pi) • e i

/-- `f` is periodic with respect to the lattice generated by `L`. -/
def Periodic3 (L : Fin 3 → Coord3) {α : Type} (f : Coord3 → α) : Prop :=
  ∀ (y : Coord3) (i : Fin 3), f (y + L i) = f y

/-- One period cell `{t₀ L₀ + t₁ L₁ + t₂ L₂ | 0 ≤ tᵢ < 1}`. -/
def cell (L : Fin 3 → Coord3) : Set Coord3 :=
  {y | ∃ t : Fin 3 → ℝ, (∀ i, t i ∈ Ico (0 : ℝ) 1) ∧ y = ∑ i, t i • L i}

/-- The trace `hⁱʲ Tᵢⱼ`. -/
def traceCoord (h T : Coord3 → Mat3) (y : Coord3) : ℝ := ∑ i, ∑ j, (h y)⁻¹ i j * T y i j

/-- The square `Tᵢⱼ Tⁱʲ`. -/
def normSqCoord (h T : Coord3 → Mat3) (y : Coord3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (h y)⁻¹ i k * (h y)⁻¹ j l * T y i j * T y k l

/-- The scalar curvature `hⁱʲ Rᵢⱼ`. -/
def scalarCoord (h : Coord3 → Mat3) (y : Coord3) : ℝ := ∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y

/-- The average `⟨f⟩` over the torus with the volume `√(det h)`. -/
def meanCell (L : Fin 3 → Coord3) (h : Coord3 → Mat3) (f : Coord3 → ℝ) : ℝ :=
  (∫ y in cell L, f y * Real.sqrt (h y).det) / ∫ y in cell L, Real.sqrt (h y).det

/-- Smooth irrotational-dust initial data on the torus `ℝ³ / Λ`: a metric `h`, an expansion `θ` and a symmetric
trace-free shear `s` (with lower indices) that satisfy the momentum constraint `Dʲsᵢⱼ = ⅔ ∂ᵢθ`. -/
structure TorusData (L : Fin 3 → Coord3) where
  /-- the metric -/
  h : Coord3 → Mat3
  /-- the expansion -/
  θ : Coord3 → ℝ
  /-- the shear -/
  s : Coord3 → Mat3
  independent : LinearIndependent ℝ L
  periodic : Periodic3 L h ∧ Periodic3 L θ ∧ Periodic3 L s
  smooth_metric (i j : Fin 3) : ContDiff ℝ ∞ fun y ↦ h y i j
  smooth_expansion : ContDiff ℝ ∞ θ
  smooth_shear (i j : Fin 3) : ContDiff ℝ ∞ fun y ↦ s y i j
  posDef (y : Coord3) : (h y).PosDef
  symm (y : Coord3) : (s y).IsSymm
  traceFree (y : Coord3) : traceCoord h s y = 0
  momentum (y : Coord3) (i : Fin 3) :
    ∑ j, ∑ k, (h y)⁻¹ j k * covTensor h s k i j y = 2 / 3 * partialCoord i θ y

namespace TorusData

variable {L : Fin 3 → Coord3} (T : TorusData L)

/-- The volume average. -/
def mean (f : Coord3 → ℝ) : ℝ := meanCell L T.h f

/-- `16πG ρ`, defined by the Hamiltonian constraint `R + ⅔ θ² - |σ|² = 16πG ρ`. -/
def density (y : Coord3) : ℝ := scalarCoord T.h y + 2 / 3 * T.θ y ^ 2 - normSqCoord T.h T.s y

/-- The variance of the expansion. -/
def variance : ℝ := T.mean fun y ↦ (T.θ y - T.mean T.θ) ^ 2

/-- Buchert's backreaction `Q = ⅔ Var(θ) - ⟨|σ|²⟩`. -/
def backreaction : ℝ := 2 / 3 * T.variance - T.mean (normSqCoord T.h T.s)

/-- The Hubble rate `H = ⟨θ⟩/3` of the data. -/
def hubble : ℝ := T.mean T.θ / 3

/-- The deceleration parameter of the data. It is defined by the averaged equations, `q = ½ Ω_m + 2 Ω_Q` with
`Ω_m = 8πG⟨ρ⟩/(3H²)` and `Ω_Q = -Q/(6H²)`, not by the second derivative of a scale factor. -/
def deceleration : ℝ :=
  1 / 2 * (T.mean T.density / 2 / (3 * T.hubble ^ 2)) + 2 * (-T.backreaction / (6 * T.hubble ^ 2))

/-- `Ω_R = -⟨R⟩/(6H²)`. -/
def omegaCurvature : ℝ := -T.mean (scalarCoord T.h) / (6 * T.hubble ^ 2)

/-- The metric is conformally flat, `h = ψ⁴ δ`. -/
def IsConformallyFlat : Prop :=
  ∃ ψ : Coord3 → ℝ, ContDiff ℝ ∞ ψ ∧ Periodic3 L ψ ∧ (∀ y, 0 < ψ y) ∧ ∀ y, T.h y = ψ y ^ 4 • (1 : Mat3)

/-- `φ` is an expansion potential: smooth, periodic, `Δφ = θ - ⟨θ⟩`. -/
def IsPotential (φ : Coord3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ Periodic3 L φ ∧ ∀ y, ∑ i, ∑ j, (T.h y)⁻¹ i j *
    (partialCoord i (partialCoord j φ) y - ∑ k, christoffel T.h k i j y * partialCoord k φ y) = T.θ y - T.mean T.θ

/-- The alignment ratio `K = ⟨Rᵢⱼ Dⁱφ Dʲφ⟩ / Var(θ)`. -/
def alignment (φ : Coord3 → ℝ) : ℝ :=
  T.mean (fun y ↦ ∑ i, ∑ j, ricci T.h i j y * (∑ k, (T.h y)⁻¹ i k * partialCoord k φ y) *
    (∑ k, (T.h y)⁻¹ j k * partialCoord k φ y)) / T.variance

/-- The Ricci–Bochner ceiling `B = (-K/d) Var(θ)` with `d = 1 - (3/2) K`. -/
def ceiling (φ : Coord3 → ℝ) : ℝ := -T.alignment φ / (1 - 3 / 2 * T.alignment φ) * T.variance

end TorusData

/-! ## Compact domains with smooth boundary: the objects of Theorem 6

A compact 3-manifold with smooth boundary is given as a domain `𝒟 = {f ≤ 0}` in a 3-manifold without boundary (for
instance in itself with a collar attached), where `f` is smooth and `df ≠ 0` on `∂𝒟 = {f = 0}`. The metric, `θ`, `φ`
and `σ` are smooth up to the boundary, that is, restrictions of smooth objects on the larger manifold. In Theorem 6
all equations are asked for on `𝒟` only. For regional acceleration the domain lies in a dust spacetime, whose
equations hold on the larger manifold, and that may be any open neighbourhood of `𝒟`.
-/

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X]

variable (X) in
/-- A compact domain `𝒟 = {f ≤ 0}` with the smooth boundary `∂𝒟 = {f = 0}`. -/
structure SmoothDomain where
  /-- the defining function: negative inside, zero on the boundary, positive outside -/
  f : X → ℝ
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  compact : IsCompact {x | f x ≤ 0}
  nonempty : ∃ x, f x < 0
  regular (x : X) : f x = 0 → ∃ i, partialCoord i (inChart f x) (here x) ≠ 0

namespace SmoothDomain

variable (U : SmoothDomain X)

/-- The points of `𝒟`. -/
def carrier : Set X := {x | U.f x ≤ 0}

/-- The interior of `𝒟`. -/
def interior : Set X := {x | U.f x < 0}

/-- The boundary `∂𝒟`. -/
def boundary : Set X := {x | U.f x = 0}

/-- The layer `{-ε < f < 0}` along the boundary. -/
def layer (ε : ℝ) : Set X := {x | -ε < U.f x ∧ U.f x < 0}

end SmoothDomain

namespace Metric3

variable (g : Metric3 X) (U : SmoothDomain X)

/-- The length `|Df|`. -/
def gradNorm (f : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (∑ i, g.gradient f x i * partialCoord i (inChart f x) (here x))

/-- The outward unit normal `νⁱ = Dⁱf / |Df|`. -/
def normal (x : X) (i : Fin 3) : ℝ := g.gradient U.f x i / g.gradNorm U.f x

/-- The normal derivative `∂_ν φ = νⁱ ∂ᵢφ`. -/
def normalDeriv (φ : X → ℝ) (x : X) : ℝ := ∑ i, g.normal U x i * partialCoord i (inChart φ x) (here x)

/-- The tangential gradient `(∇^∂ φ)ⁱ = Dⁱφ - (∂_ν φ) νⁱ`. -/
def tangentialGradient (φ : X → ℝ) (x : X) (i : Fin 3) : ℝ :=
  g.gradient φ x i - g.normalDeriv U φ x * g.normal U x i

/-- The second fundamental form `h(v, v) = ⟨D_v ν, v⟩` of the boundary, on a tangential vector `v`. For the level set
of `f` it is `D²f(v, v) / |Df|`, positive for convex spheres. -/
def secondForm (x : X) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i, ∑ j, g.hessian U.f x (here x) i j * v i * v j) / g.gradNorm U.f x

variable [MeasurableSpace X]

/-- The volume `V_𝒟` of the interior. -/
def volumeOn : ℝ := g.vol.real U.interior

/-- The volume average `⟨u⟩_𝒟`, taken over the interior. -/
def meanOn (u : X → ℝ) : ℝ := ⨍ x in U.interior, u x ∂g.vol

/-- The variance `Var_𝒟(θ)`. -/
def varianceOn (θ : X → ℝ) : ℝ := g.meanOn U fun x ↦ (θ x - g.meanOn U θ) ^ 2

/-- The regional backreaction `Q_𝒟 = ⅔ Var_𝒟(θ) - ⟨|σ|²⟩_𝒟`. -/
def backreactionOn (θ : X → ℝ) (σ : SymTensor X) : ℝ :=
  2 / 3 * g.varianceOn U θ - g.meanOn U (g.normSq σ.comp)

/-- The area integral `∫_{∂𝒟} u dA`, by the coarea formula: the limit of `(1/ε) ∫_{-ε < f < 0} u |Df| dV` for `ε → 0`.
The layer `{-ε < f < 0}` has the thickness `ε / |Df|` to first order in `ε`. For `u` that is continuous near `∂𝒟` the
limit exists, see `boundaryIntegral_tendsto`. -/
def boundaryIntegral (u : X → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ 1 / ε * ∫ x in U.layer ε, u x * g.gradNorm U.f x ∂g.vol

/-- `K_φ^𝒟 = ⟨Rᵢⱼ Dⁱφ Dʲφ⟩_𝒟 / Var_𝒟(θ)`. -/
def alignmentOn (θ φ : X → ℝ) : ℝ := g.meanOn U (g.ricciGradient φ) / g.varianceOn U θ

/-- `H_φ^∂𝒟 = ∫_{∂𝒟} h(∇^∂ φ, ∇^∂ φ) dA / (V_𝒟 Var_𝒟(θ))`. -/
def boundaryAlignment (θ φ : X → ℝ) : ℝ :=
  g.boundaryIntegral U (fun x ↦ g.secondForm U x (g.tangentialGradient U φ x)) / (g.volumeOn U * g.varianceOn U θ)

/-- The shear flux `B_σ = (1/V_𝒟) ∫_{∂𝒟} σᵢⱼ νʲ Dⁱφ dA`. -/
def shearFlux (σ : SymTensor X) (φ : X → ℝ) : ℝ :=
  1 / g.volumeOn U * g.boundaryIntegral U fun x ↦
    ∑ i, ∑ j, σ.comp x (here x) i j * g.normal U x j * g.gradient φ x i

/-- `φ` solves the Neumann problem `Δφ = θ - ⟨θ⟩_𝒟` in `𝒟`, `∂_ν φ = 0` on `∂𝒟`. -/
def IsNeumannPotential (θ φ : X → ℝ) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x ∈ U.carrier, g.laplacian φ x = θ x - g.meanOn U θ) ∧
    ∀ x ∈ U.boundary, g.normalDeriv U φ x = 0

end Metric3

/-- The scale factor `a_𝒟(t) = V_𝒟(t)^(1/3)` of a comoving domain. -/
def DustSpacetime.scaleOn [MeasurableSpace X] (D : DustSpacetime X) (U : SmoothDomain X) (t : ℝ) : ℝ :=
  (D.γ t).volumeOn U ^ (1 / 3 : ℝ)

/-- **Buchert's equation (2000) for a comoving domain.** For irrotational dust with `Λ = 0` one has
`3 ä_𝒟/a_𝒟 = -4πG ⟨ρ⟩_𝒟 + Q_𝒟`. This is proved, see `buchert_domain`. -/
def Buchert2000Domain : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (D : DustSpacetime Y) (U : SmoothDomain Y)
    (t : ℝ), t ∈ D.I →
    3 * (deriv (deriv (D.scaleOn U)) t / D.scaleOn U t) =
      -(4 * Real.pi * D.G * (D.γ t).meanOn U (D.ρ t)) + (D.γ t).backreactionOn U (D.θ t) (D.σ t)

end

/-- **Outside result (Obata 1962, Theorem A), for closed 3-manifolds.** A closed connected Riemannian
manifold with a non-constant function `f` with `D²f = -c² f g`, `c > 0`, is isometric to the round sphere
of radius `1/c`. -/
def Obata1962 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace Coord3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] (h : Metric3 Y) (f : Y → ℝ) (c : ℝ), 0 < c →
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → (∃ y z, f y ≠ f z) →
    (∀ y, h.hessian f y (here y) = (-(c ^ 2) * f y) • h.coeff y (here y)) →
    h.IsRoundSphere (1 / c)

/-! ## The compared theorems, with open proofs. In every theorem on a closed manifold with `θ` and `φ` the function `φ` is a smooth expansion potential of `θ`, `Δφ = θ - ⟨θ⟩`, and `S`, `K`, `d`, `B` are formed with it. Theorem 6 is about a compact domain, there `φ` solves the Neumann problem. -/

section Closed

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] (g : Metric3 X)

/-- On a closed connected 3-manifold the Riemannian volume exists, is unique, and is finite and positive. -/
theorem volume_exists_unique :
    g.IsVolume g.vol ∧ (∀ μ : Measure X, g.IsVolume μ → μ = g.vol) ∧
      0 < g.vol univ ∧ g.vol univ < ⊤ := by sorry

/-- `Var(θ) > 0` says that the smooth function `θ` is not constant. -/
theorem variance_pos_iff {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) :
    0 < g.variance θ ↔ ∃ x y, θ x ≠ θ y := by sorry

/-- **Theorem 1, the potential.** For smooth `θ` the equation `Δφ = θ - ⟨θ⟩` has a smooth solution, unique
up to an additive constant, and `S` is the conformal Killing operator applied to the gradient of `φ`. -/
theorem theorem_1_potential {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) :
    ∃ φ : X → ℝ, g.IsPotential θ φ ∧
      (∀ φ' : X → ℝ, g.IsPotential θ φ' → ∃ c : ℝ, ∀ x, φ' x = φ x + c) ∧
      ∃ V : VecField X, (∀ (x : X) (v : TangentSpace (𝓡 3) x),
          g.inner x (V.vec x) v = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x v) ∧
        ∀ x, g.shearPotential φ x (here x) = g.conformalKilling V x (here x) := by sorry

/-- **Theorem 1 (1).** For `Var(θ) > 0` one has `K ≤ 2/3`, that is `d ≥ 0`, with equality if and only if `S = 0`, that
is, `Dφ` is a non-trivial conformal gradient field, `D²φ = ⅓ (Δφ) g`. -/
theorem theorem_1_1 {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) :
    g.alignment θ φ ≤ 2 / 3 ∧ 0 ≤ g.gap θ φ ∧
    (g.alignment θ φ = 2 / 3 ↔ ∀ x, g.shearPotential φ x (here x) = 0) ∧
    (g.alignment θ φ = 2 / 3 ↔
      (∃ x i, g.gradient φ x i ≠ 0) ∧
        ∀ x, g.hessian φ x (here x) = (1 / 3 * g.laplacian φ x) • g.coeff x (here x)) := by sorry

/-- **Theorem 1 (1), the eigenfunction case.** Assume Obata's theorem. If `Var(θ) > 0`, `K = 2/3` and `-Δφ = λφ`, then
`(Σ, g)` is a round 3-sphere, and `λ = 3/r²` is its eigenvalue with `ℓ = 1`. -/
theorem theorem_1_1_obata (obata : Obata1962) {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ) (heq : g.alignment θ φ = 2 / 3) {l : ℝ}
    (heig : ∀ x, -g.laplacian φ x = l * φ x) :
    ∃ r : ℝ, g.IsRoundSphere r ∧ l = 3 / r ^ 2 := by sorry

/-- **Theorem 1 (2), no solution when `S = 0`.** If `Var(θ) > 0` and the momentum constraint has a smooth
symmetric trace-free solution, then `K < 2/3`, that is `d > 0`, and `S` is not zero. -/
theorem theorem_1_2_strict {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) {σ : SymTensor X} (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) :
    g.alignment θ φ < 2 / 3 ∧ 0 < g.gap θ φ ∧ ∃ x, g.shearPotential φ x (here x) ≠ 0 := by sorry

/-- **Theorem 1 (2).** Let `Var(θ) > 0`, and let `σ` be a smooth symmetric trace-free solution of the momentum
constraint with a York decomposition `σ = σL + σT`. Then `K < 2/3`, the two parts are orthogonal in `L²`, the backreaction
satisfies the exact remainder identity, and the inequalities follow, with both cases of equality. -/
theorem theorem_1_2 {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ)
    (hφ : g.IsPotential θ φ) {σ σL σT : SymTensor X} (htr : g.TraceFree σ)
    (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.alignment θ φ < 2 / 3 ∧ 0 < g.gap θ φ ∧
    g.mean (g.pairing σL.comp σT.comp) = 0 ∧
    g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) -
      g.mean (g.normSq fun x y ↦ σL.comp x y - (1 / (2 * g.gap θ φ)) • g.shearPotential φ x y) ∧
    2 / 3 * (g.variance θ / (1 - 3 / 2 * g.alignment θ φ)) ≤ g.mean (g.normSq σL.comp) ∧
    g.backreaction θ σ ≤ g.ceiling θ φ - g.mean (g.normSq σT.comp) ∧
    g.ceiling θ φ - g.mean (g.normSq σT.comp) ≤ g.ceiling θ φ ∧
    (g.backreaction θ σ = g.ceiling θ φ - g.mean (g.normSq σT.comp) ↔
      ∀ x, σL.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
    (g.backreaction θ σ = g.ceiling θ φ ↔
      (∀ x, σL.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
        ∀ x, σT.comp x (here x) = 0) := by sorry

/-- **Theorem 1 (2), the last sentence.** Let `Var(θ) > 0`. Whenever `d > 0`, the tensor field `S/(2d)` is smooth,
symmetric, trace-free and of the form `LW`, and it solves the momentum constraint if and only if `div S = (4/3) d Dθ`. No
solution of the constraint is assumed. -/
theorem theorem_1_2_shear {θ φ : X → ℝ} (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ) (hd : 0 < g.gap θ φ) :
    ∃ σ : SymTensor X,
      (∀ x, σ.comp x (here x) = (1 / (2 * g.gap θ φ)) • g.shearPotential φ x (here x)) ∧
      g.TraceFree σ ∧ (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      (g.MomentumConstraint θ σ ↔ ∀ x i, g.divergence (g.shearPotential φ) x i =
        4 / 3 * g.gap θ φ * partialCoord i (inChart θ x) (here x)) := by sorry

/-- **Theorem 1 (3).** If the smooth function `θ` has `Var(θ) = 0`, then `Q = -⟨|σ|²⟩ ≤ 0`. -/
theorem theorem_1_3 {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : g.variance θ = 0) (σ : SymTensor X) :
    g.backreaction θ σ = -g.mean (g.normSq σ.comp) ∧ -g.mean (g.normSq σ.comp) ≤ 0 := by sorry

/-- **York decomposition (York 1973), used in Theorems 1 and 2.** Every smooth symmetric trace-free tensor
field on a closed 3-manifold has a York decomposition, and its two parts are unique. -/
theorem york_decomposition {σ : SymTensor X} (htr : g.TraceFree σ) :
    (∃ σL σT : SymTensor X, g.IsYork σ σL σT) ∧
    ∀ σL σT σL' σT' : SymTensor X, g.IsYork σ σL σT → g.IsYork σ σL' σT' →
      ∀ x, σL.comp x (here x) = σL'.comp x (here x) ∧ σT.comp x (here x) = σT'.comp x (here x) := by sorry

/-- The hypotheses of Theorem 1 (2) can be met on every closed Riemannian 3-manifold. -/
theorem theorem_1_2_hypotheses : ∃ (θ φ : X → ℝ) (σ σL σT : SymTensor X),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ 0 < g.variance θ ∧ g.IsPotential θ φ ∧ g.TraceFree σ ∧
      g.MomentumConstraint θ σ ∧ g.IsYork σ σL σT := by sorry

end Closed

/-- **Theorem 1 (1), the warped spheres.** Let `t` be the last coordinate on `S³` and `γ = u(t)² g₀` with
`u > 0` smooth and `g₀` the unit round metric. With `dr = u dt / √(1 - t²)` and `h = u √(1 - t²)` this is
`γ = dr² + h(r)² g_{S²}`, and `φ = F(t)` with `F' = u²` is the function with `φ'(r) = h(r)`. Then `S = 0` and
`K = 2/3`. -/
theorem theorem_1_1_warped {u F : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < u t) (hF : ∀ t, HasDerivAt F (u t ^ 2) t) (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      u ((p : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w)) :
    let φ : Sphere3 → ℝ := fun p ↦ F ((p : EuclideanSpace ℝ (Fin 4)) 3)
    let θ : Sphere3 → ℝ := g.laplacian φ
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ g.IsPotential θ φ ∧ 0 < g.variance θ ∧
      (∀ p, g.shearPotential φ p (here p) = 0) ∧ g.alignment θ φ = 2 / 3 := by sorry

/-- **Theorem 1 (1), not all of them are round.** The metric with `u(t)² = (2 + t)²` for `|t| ≤ 1` exists and
is not isometric to a round sphere of any radius. -/
theorem theorem_1_1_nonround : ∃ g : Metric3 Sphere3,
    (∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      (2 + (p : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 *
        inner ℝ (sphereInclusion p v) (sphereInclusion p w)) ∧
    ∀ r : ℝ, ¬ g.IsRoundSphere r := by sorry

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Only negative Ricci alignment gives positive backreaction.** On every closed slice with a
trace-free solution `σ` of the momentum constraint of irrotational dust, `Q > 0` requires `Var(θ) > 0` and `K < 0`. -/
theorem negative_alignment_of_pos (g : Metric3 X) {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hφ : g.IsPotential θ φ) {σ : SymTensor X} (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ)
    (hQ : 0 < g.backreaction θ σ) : 0 < g.variance θ ∧ g.alignment θ φ < 0 := by sorry

section Dust

variable (D : DustSpacetime X) {t : ℝ}

/-- **The effective deceleration parameter.** For `H ≠ 0` one has `q = ½ Ω_m + 2 Ω_Q` with `Ω_Q = -Q/(6H²)`. -/
theorem deceleration_eq (ht : t ∈ D.I) (hH : D.hubble t ≠ 0) :
    D.deceleration t = 1 / 2 * D.omegaMatter t + 2 * (-D.backreaction t / (6 * D.hubble t ^ 2)) := by sorry

end Dust

/-- **Theorem 2.** On a closed slice of irrotational dust with `Rᵢⱼ ≥ 0` and `⟨ρ⟩ ≥ 0` there is no positive
backreaction, and the scale factor `a = V^(1/3)` of the volume `V` has `ä ≤ 0`. If `H ≠ 0`, then
`q ≥ Ω_m/2 + ⟨|σT|²⟩/(3H²) ≥ Ω_m/2`, and `q > 0` if `⟨ρ⟩ > 0`. -/
theorem theorem_2 (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I)
    (hR : (D.γ t).RicciGE 0) (hρ : 0 ≤ D.meanDensity t) {σL σT : SymTensor X}
    (hY : (D.γ t).IsYork (D.σ t) σL σT) :
    D.backreaction t ≤ -(D.γ t).mean ((D.γ t).normSq σT.comp) ∧
    -(D.γ t).mean ((D.γ t).normSq σT.comp) ≤ 0 ∧
    3 * (deriv (deriv D.scale) t / D.scale t) ≤
      -(4 * Real.pi * D.G * D.meanDensity t) - (D.γ t).mean ((D.γ t).normSq σT.comp) ∧
    -(4 * Real.pi * D.G * D.meanDensity t) - (D.γ t).mean ((D.γ t).normSq σT.comp) ≤ 0 ∧
    (D.hubble t ≠ 0 →
      1 / 2 * D.omegaMatter t + (D.γ t).mean ((D.γ t).normSq σT.comp) / (3 * D.hubble t ^ 2) ≤ D.deceleration t ∧
      1 / 2 * D.omegaMatter t ≤
        1 / 2 * D.omegaMatter t + (D.γ t).mean ((D.γ t).normSq σT.comp) / (3 * D.hubble t ^ 2) ∧
      (0 < D.meanDensity t → 0 < D.deceleration t)) := by sorry

/-- **Theorem 2, flat slices.** If `Rᵢⱼ = 0` and the trace-free `σ` solves the momentum constraint, then
`Dʲ(Sᵢⱼ/2) = ⅔ Dᵢθ`, the longitudinal part of the shear is `S/2`, and `Q = -⟨|σT|²⟩ ≤ 0` exactly. -/
theorem theorem_2_flat (g : Metric3 X) (hflat : ∀ x i j, ricci (g.coeff x) i j (here x) = 0)
    {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hφ : g.IsPotential θ φ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    (∀ x i, g.divergence (fun x y ↦ (1 / 2 : ℝ) • g.shearPotential φ x y) x i =
      2 / 3 * partialCoord i (inChart θ x) (here x)) ∧
    (∀ x, σL.comp x (here x) = (1 / 2 : ℝ) • g.shearPotential φ x (here x)) ∧
    g.backreaction θ σ = -g.mean (g.normSq σT.comp) ∧ -g.mean (g.normSq σT.comp) ≤ 0 := by sorry

/-- **Theorem 5 (1), the two forms of the threshold.** For all numbers `K < 2/3` and `M < ⅔ V` the conditions
`-K/(1 - (3/2) K) V > M` and `-K > M/(V - (3/2) M)` are equivalent. -/
theorem theorem_5_1_threshold {K V M : ℝ} (hK : K < 2 / 3) (hM : M < 2 / 3 * V) :
    M < -K / (1 - 3 / 2 * K) * V ↔ M / (V - 3 / 2 * M) < -K := by sorry

/-- **Theorem 5 (1).** In a closed irrotational dust spacetime with `⟨ρ⟩ > 0`, acceleration `ä > 0` requires
`Var(θ) > 0`, `K < 0`, `⅔ Var(θ) > M` and `(-K/d) Var(θ) > M`, where `M = 4πG⟨ρ⟩ + ⟨|σT|²⟩`, and also
`-K > M / (Var(θ) - (3/2) M)`. The last two conditions are equivalent for all numbers `K < 2/3` and `M < ⅔ V`, see
`theorem_5_1_threshold`. -/
theorem theorem_5_1 (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I)
    (hρ : 0 < D.meanDensity t) (hacc : 0 < deriv (deriv D.scale) t) {φ : X → ℝ}
    (hφ : (D.γ t).IsPotential (D.θ t) φ) {σL σT : SymTensor X} (hY : (D.γ t).IsYork (D.σ t) σL σT) :
    let K := (D.γ t).alignment (D.θ t) φ
    let V := (D.γ t).variance (D.θ t)
    let M := 4 * Real.pi * D.G * D.meanDensity t + (D.γ t).mean ((D.γ t).normSq σT.comp)
    0 < V ∧ K < 0 ∧ M < 2 / 3 * V ∧ M < -K / (1 - 3 / 2 * K) * V ∧ M / (V - 3 / 2 * M) < -K := by sorry

/-- **Theorem 3 (1).** On a closed Einstein 3-manifold, `Rᵢⱼ = 2k γᵢⱼ`, let `θ - ⟨θ⟩` be an eigenfunction with
eigenvalue `λ > 0`, `λ ≠ 3k`. Then `K = 2k/λ`, and `σ = S / (2(1 - 3k/λ))` is a purely longitudinal solution of the
momentum constraint that attains the ceiling: `Q = B = -2k/(λ - 3k) Var(θ)`. -/
theorem theorem_3_1 (g : Metric3 X) {k l : ℝ} (hE : g.IsEinstein k) (hl : 0 < l) (hne : l ≠ 3 * k)
    {θ φ : X → ℝ} (hθ : g.IsEigenmode θ l) (hφ : g.IsPotential θ φ) :
    g.alignment θ φ = 2 * k / l ∧ ∃ σ : SymTensor X,
      (∀ x, σ.comp x (here x) = (1 / (2 * (1 - 3 * k / l))) • g.shearPotential φ x (here x)) ∧
      g.TraceFree σ ∧ (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
      g.backreaction θ σ = -(2 * k) / (l - 3 * k) * g.variance θ := by sorry

/-- **Theorem 3 (1), closed hyperbolic 3-manifolds** (`k = -1`, `Rᵢⱼ = -2 γᵢⱼ`). For every eigenmode with
`λ > 0` one has `Q = 2/(λ + 3) Var(θ) > 0` for the longitudinal solution, which attains the ceiling. -/
theorem theorem_3_1_hyperbolic (g : Metric3 X) (hE : g.IsEinstein (-1)) {l : ℝ} (hl : 0 < l) {θ φ : X → ℝ}
    (hθ : g.IsEigenmode θ l) (hφ : g.IsPotential θ φ) :
    ∃ σ : SymTensor X, g.TraceFree σ ∧
      (∃ W : VecField X, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
      g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
      g.backreaction θ σ = 2 / (l + 3) * g.variance θ ∧ 0 < g.backreaction θ σ := by sorry

/-- **Theorem 3 (1), the unit sphere.** The positive eigenvalues on the unit round `S³` are the numbers `ℓ(ℓ+2)`,
`ℓ ≥ 1`. For `ℓ = 1` one has `K = 2/3` and `S = 0`, and the momentum constraint has no trace-free solution. For `ℓ ≥ 2` the longitudinal solution has `Q = -2/(ℓ(ℓ+2) - 3) Var(θ) < 0`, which is `-⅖ Var(θ)` for
`ℓ = 2`. -/
theorem theorem_3_1_sphere (g : Metric3 Sphere3)
    (hg : ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), g.inner p v w =
      inner ℝ (sphereInclusion p v) (sphereInclusion p w)) :
    (∀ (θ : Sphere3 → ℝ) (l : ℝ), 0 < l → g.IsEigenmode θ l → ∃ n : ℕ, 1 ≤ n ∧ l = n * (n + 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ θ, g.IsEigenmode θ (n * (n + 2))) ∧
    (∀ θ φ : Sphere3 → ℝ, g.IsEigenmode θ 3 → g.IsPotential θ φ → g.alignment θ φ = 2 / 3 ∧
      (∀ x, g.shearPotential φ x (here x) = 0) ∧
      ¬ ∃ σ : SymTensor Sphere3, g.TraceFree σ ∧ g.MomentumConstraint θ σ) ∧
    ∀ (n : ℕ) (θ φ : Sphere3 → ℝ), 2 ≤ n → g.IsEigenmode θ (n * (n + 2)) → g.IsPotential θ φ →
      ∃ σ : SymTensor Sphere3, g.TraceFree σ ∧
        (∃ W : VecField Sphere3, ∀ x, σ.comp x (here x) = g.conformalKilling W x (here x)) ∧
        g.MomentumConstraint θ σ ∧ g.backreaction θ σ = g.ceiling θ φ ∧
        g.backreaction θ σ = -2 / (n * (n + 2) - 3) * g.variance θ ∧ g.backreaction θ σ < 0 := by sorry

/-- **Theorem 3 (2), the spectral-gap ceiling.** Let `Var(θ) > 0`, let `σ` be a trace-free solution of the momentum
constraint, and `Rᵢⱼ ≥ -κ γᵢⱼ` with `κ ≥ 0`. Then `Q ≤ κ/(λ₁ + (3/2)κ) Var(θ) - ⟨|σT|²⟩`. The condition `λ₁ > 0` of the
paper is not needed. -/
theorem theorem_3_2 (g : Metric3 X) {κ : ℝ} (hκ : 0 ≤ κ) (hR : g.RicciGE (-κ))
    {θ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.variance θ) {σ σL σT : SymTensor X}
    (htr : g.TraceFree σ) (hmom : g.MomentumConstraint θ σ) (hY : g.IsYork σ σL σT) :
    g.backreaction θ σ ≤ κ / (g.firstEigenvalue + 3 / 2 * κ) * g.variance θ - g.mean (g.normSq σT.comp) := by sorry

/-- **Theorem 7.** On a closed slice let `σ` be a smooth trace-free solution of the momentum constraint with a momentum
density `j`, `Dʲσᵢⱼ = ⅔ Dᵢθ - 8πG jᵢ`, `G > 0`, with the York decomposition `σ = σL + σT`. Let `φ` be the potential of `θ`,
`Var(θ) > 0`, `K < 2/3` and `J = 12πG ⟨jᵢ Dⁱφ⟩ / Var(θ)`. Then `Q ≤ ⅔ [1 - (1+J)²/(1 - (3/2)K)] Var(θ) - ⟨|σT|²⟩`. If
moreover `Rᵢⱼ ≥ 0`, then `Q > 0` requires `J < 0` and `(1+J)² < 1 - (3/2)K`. -/
theorem theorem_7 (g : Metric3 X) {G : ℝ} (hG : 0 < G) {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hvar : 0 < g.variance θ) (hφ : g.IsPotential θ φ) (hK : g.alignment θ φ < 2 / 3)
    {σ σL σT : SymTensor X} {j : X → Fin 3 → ℝ} (htr : g.TraceFree σ) (hmom : g.SourcedConstraint G θ σ j)
    (hY : g.IsYork σ σL σT) :
    let K := g.alignment θ φ
    let J := 12 * Real.pi * G * g.mean (fun x ↦ ∑ i, j x i * g.gradient φ x i) / g.variance θ
    g.backreaction θ σ ≤ 2 / 3 * (1 - (1 + J) ^ 2 / (1 - 3 / 2 * K)) * g.variance θ - g.mean (g.normSq σT.comp) ∧
    (g.RicciGE 0 → 0 < g.backreaction θ σ → J < 0 ∧ (1 + J) ^ 2 < 1 - 3 / 2 * K) := by sorry

end

/-- **Theorem 4.** For `γ = ψ⁴ δ` on a torus `ℝ³ / Λ` with any lattice `Λ`, `ψ > 0` smooth:
`∫ R √γ = 8 ∫ |∇ψ|² ≥ 0`, with equality if and only if `ψ` is constant. Hence `⟨R⟩ ≥ 0`, and `⟨R⟩ > 0` if `ψ` is
not constant. -/
theorem theorem_4 {L : Fin 3 → Coord3} (hL : LinearIndependent ℝ L) {ψ : Coord3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hper : Periodic3 L ψ) (hpos : ∀ y, 0 < ψ y) :
    let h : Coord3 → Mat3 := fun y ↦ ψ y ^ 4 • (1 : Mat3)
    let R := ∫ y in cell L, scalarCoord h y * Real.sqrt (h y).det
    R = 8 * ∫ y in cell L, ∑ i, partialCoord i ψ y ^ 2 ∧ 0 ≤ R ∧ (R = 0 ↔ ∀ y z, ψ y = ψ z) ∧
      0 ≤ meanCell L h (scalarCoord h) ∧ ((∃ y z, ψ y ≠ ψ z) → 0 < meanCell L h (scalarCoord h)) := by sorry

/-- **Theorem 4, the curvature parameter.** For conformally flat data on a torus with `H ≠ 0` one has
`Ω_R = -⟨R⟩/(6H²) ≤ 0`. -/
theorem theorem_4_omega {L : Fin 3 → Coord3} (T : TorusData L) (h : T.IsConformallyFlat) (hH : T.hubble ≠ 0) :
    T.omegaCurvature ≤ 0 := by sorry

/-- **Corollary 1.** Over all smooth irrotational-dust data on conformally flat 3-tori with `ρ > 0`, the supremum of
`Q / (4πG⟨ρ⟩)` is exactly `4`: over all lattices together, and also on the torus `[0, 2π)³` alone. -/
theorem corollary_1 :
    IsLUB {r | ∃ (L : Fin 3 → Coord3) (T : TorusData L), T.IsConformallyFlat ∧ (∀ y, 0 < T.density y) ∧
      r = T.backreaction / (T.mean T.density / 4)} 4 ∧
    IsLUB {r | ∃ T : TorusData cube, T.IsConformallyFlat ∧ (∀ y, 0 < T.density y) ∧
      r = T.backreaction / (T.mean T.density / 4)} 4 := by sorry

/-- **Theorem 5 (2).** The explicit data on the torus `[0, 2π)³` with `γ = diag(e^{4 sin z}, e^{-4 sin z}, 1)`. With
`x = cos z`, `μ = -20 sin z - 8 sin 2z`, `s₃ = -μ'/3`, `u = -xμ`, the mixed components of the shear are
`diag(-s₃/2 + u, -s₃/2 - u, s₃)`. The momentum constraint holds (it is part of `TorusData`), the shear is `LW` for
`W = -(μ/4) ∂_z`, the density is positive everywhere with the minimum `16πGρ ≈ 33.74`, `θ > 0` everywhere, and all
averages have the printed values. The number `q` is the one that the averaged equations give for these initial data. -/
theorem theorem_5_2 : ∃ T : TorusData cube,
    (∀ y, T.h y = Matrix.diagonal ![Real.exp (4 * Real.sin (y 2)), Real.exp (-4 * Real.sin (y 2)), 1]) ∧
    (∀ y, T.θ y = 20 + 10 * Real.cos (y 2) + 16 * Real.cos (y 2) ^ 2 + 40 * Real.cos (y 2) ^ 3 +
      24 * Real.cos (y 2) ^ 4) ∧
    (∀ y, let μ : ℝ → ℝ := fun z ↦ -20 * Real.sin z - 8 * Real.sin (2 * z)
      let s₃ := -deriv μ (y 2) / 3
      let u := -Real.cos (y 2) * μ (y 2)
      T.s y = Matrix.diagonal ![Real.exp (4 * Real.sin (y 2)) * (-s₃ / 2 + u),
        Real.exp (-4 * Real.sin (y 2)) * (-s₃ / 2 - u), s₃]) ∧
    (∀ y i j, let w : Fin 3 → Coord3 → ℝ := fun k z ↦
        if k = 2 then (20 * Real.sin (z 2) + 8 * Real.sin (2 * z 2)) / 4 else 0
      T.s y i j = (∑ k, (T.h y j k * covVector T.h w i k y + T.h y i k * covVector T.h w j k y)) -
        2 / 3 * T.h y i j * (∑ k, covVector T.h w k k y)) ∧
    (∀ y, Real.sqrt (T.h y).det = 1) ∧ (∀ y, scalarCoord T.h y = -8 * Real.cos (y 2) ^ 2) ∧
    (∀ y, 0 < T.density y) ∧ (∀ y, 33.735 < T.density y) ∧ (∃ y, T.density y < 33.745) ∧ (∀ y, 0 < T.θ y) ∧
    T.mean T.θ = 37 ∧ T.mean (scalarCoord T.h) = -4 ∧ T.mean T.density = 1425 ∧
    T.backreaction = 1549 / 3 ∧ T.deceleration = -1921 / 5476 ∧ T.omegaCurvature = 6 / 1369 ∧
    (∃ φ, T.IsPotential φ) ∧ ∀ φ, T.IsPotential φ → T.alignment φ = -151561 / 75924 ∧
      T.backreaction / T.ceiling φ = 313172173 / 319642149 := by sorry

section Domain

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord3 X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (g : Metric3 X) (U : SmoothDomain X)

/-- **The boundary integral exists.** For every `u` that is continuous on some layer `{-δ ≤ f ≤ 0}`, `δ > 0`, the
averages over the layers `{-ε < f < 0}` converge for `ε → 0` from above. -/
theorem boundaryIntegral_tendsto {u : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u {x | -δ ≤ U.f x ∧ U.f x ≤ 0}) :
    Tendsto (fun ε ↦ 1 / ε * ∫ x in U.layer ε, u x * g.gradNorm U.f x ∂g.vol) (𝓝[>] (0 : ℝ))
      (𝓝 (g.boundaryIntegral U u)) := by sorry

/-- The Riemannian volume exists and is unique on every second countable Hausdorff 3-manifold, compact or not, and
compact sets have finite volume. -/
theorem volume_exists_unique' :
    g.IsVolume g.vol ∧ (∀ μ : Measure X, g.IsVolume μ → μ = g.vol) ∧ ∀ C : Set X, IsCompact C → g.vol C < ⊤ := by sorry

/-- **The divergence theorem.** For every smooth vector field `W` the boundary integral of `⟨W, ν⟩` is the volume
integral of `div W = DₖWᵏ` over the domain. The right side does not depend on the defining function `f`. So the
boundary integral is the area integral, because every smooth function on `∂𝒟` is of the form `⟨W, ν⟩` (this last fact is
not part of the theorem). -/
theorem boundaryIntegral_gauss (W : VecField X) :
    g.boundaryIntegral U (fun x ↦ ∑ i, ∑ j, g.coeff x (here x) i j * W.comp x i (here x) * g.normal U x j) =
      ∫ x in U.interior, ∑ k, covVector (g.coeff x) (W.comp x) k k (here x) ∂g.vol := by sorry

/-- **Theorem 6.** On a compact domain `𝒟` with smooth boundary let `σ` be a smooth symmetric trace-free solution of
the momentum constraint, `Var_𝒟(θ) > 0`, and `φ` a solution of the Neumann problem. Write `K = K_φ^𝒟`, `H = H_φ^∂𝒟`,
`B = B_σ`. Then `K + H ≤ 2/3`, with equality if and only if `S = 0` on `𝒟`, which forces `B = -⅔ Var_𝒟(θ)`. If
`K + H < 2/3`, then `Q_𝒟 ≤ ⅔ [1 - (1 + 3B/(2 Var))² / (1 - (3/2)(K + H))] Var_𝒟(θ)`. -/
theorem theorem_6 {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x)) :
    let K := g.alignmentOn U θ φ
    let H := g.boundaryAlignment U θ φ
    let B := g.shearFlux U σ φ
    let V := g.varianceOn U θ
    K + H ≤ 2 / 3 ∧ (K + H = 2 / 3 ↔ ∀ x ∈ U.carrier, g.shearPotential φ x (here x) = 0) ∧
      (K + H = 2 / 3 → B = -(2 / 3) * V) ∧
      (K + H < 2 / 3 →
        g.backreactionOn U θ σ ≤ 2 / 3 * (1 - (1 + 3 * B / (2 * V)) ^ 2 / (1 - 3 / 2 * (K + H))) * V) := by sorry

/-- **Theorem 6, the sources of positive regional backreaction.** Under the hypotheses of `theorem_6`, on a
flat or non-negatively curved domain, `Q_𝒟 > 0` requires a negative shear flux, `B_σ < 0`, or a concave part of the boundary, `H < 0`. -/
theorem theorem_6_sources {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x))
    (hR : ∀ x ∈ U.carrier, ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, ricci (g.coeff x) i j (here x) * v i * v j)
    (hQ : 0 < g.backreactionOn U θ σ) :
    g.shearFlux U σ φ < 0 ∨ g.boundaryAlignment U θ φ < 0 := by sorry

/-- **Theorem 6, flat domains.** Under the hypotheses of `theorem_6`, if `Rᵢⱼ = 0` on `𝒟` and `∇^∂ φ = 0` on `∂𝒟`,
then `K = H = B_σ = 0` and `Q_𝒟 ≤ 0`. For spherically symmetric balls in `ℝ³` see `theorem_6_ball`. -/
theorem theorem_6_flat {θ φ : X → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hvar : 0 < g.varianceOn U θ)
    (hφ : g.IsNeumannPotential U θ φ) {σ : SymTensor X} (htr : ∀ x ∈ U.carrier, g.trace σ.comp x (here x) = 0)
    (hmom : ∀ x ∈ U.carrier, ∀ i, g.divergence σ.comp x i = 2 / 3 * partialCoord i (inChart θ x) (here x))
    (hflat : ∀ x ∈ U.carrier, ∀ i j, ricci (g.coeff x) i j (here x) = 0)
    (htan : ∀ x ∈ U.boundary, ∀ i, g.tangentialGradient U φ x i = 0) :
    g.alignmentOn U θ φ = 0 ∧ g.boundaryAlignment U θ φ = 0 ∧ g.shearFlux U σ φ = 0 ∧
      g.backreactionOn U θ σ ≤ 0 := by sorry

/-- **Theorem 6, regional acceleration.** For a comoving domain in irrotational dust, `ä_𝒟 > 0` requires
`Q_𝒟 > 4πG ⟨ρ⟩_𝒟`. -/
theorem theorem_6_acceleration (D : DustSpacetime X) {t : ℝ} (ht : t ∈ D.I)
    (hacc : 0 < deriv (deriv (D.scaleOn U)) t) :
    4 * Real.pi * D.G * (D.γ t).meanOn U (D.ρ t) < (D.γ t).backreactionOn U (D.θ t) (D.σ t) := by sorry

end Domain

/-- **Theorem 6, spherically symmetric balls.** On the ball of radius `R` in flat space let `θ` be radial and let `φ` be
any solution of the Neumann problem `Δφ = θ - ⟨θ⟩`, `∂_ν φ = 0`. Then the whole gradient of `φ` vanishes on the sphere
`|y| = R`, so `∇^∂ φ = 0` there. -/
theorem theorem_6_ball {R : ℝ} (hR : 0 < R) {θ φ : Coord3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hφ : ContDiff ℝ ∞ φ)
    {t : ℝ → ℝ} (hθr : ∀ y, ‖y‖ ≤ R → θ y = t ‖y‖)
    (hlap : ∀ y, ‖y‖ ≤ R → ∑ i, partialCoord i (partialCoord i φ) y =
      θ y - ⨍ z in Metric.ball (0 : Coord3) R, θ z)
    (hneu : ∀ y, ‖y‖ = R → ∑ i, y i * partialCoord i φ y = 0) :
    ∀ y, ‖y‖ = R → ∀ i, partialCoord i φ y = 0 := by sorry

/-- **Theorem 6, radial flow in a flat ball.** Let `θ` be radial and smooth, and let `σ` be a smooth radial trace-free
solution of the momentum constraint `∂ⱼσᵢⱼ = ⅔ ∂ᵢθ` on the closed ball of radius `R` in `ℝ³`, `σᵢⱼ(y) = s(|y|) (yᵢyⱼ/|y|² - δᵢⱼ/3)`
for `y ≠ 0`. Then `Q = ⅔ Var(θ) - ⟨|σ|²⟩ = 0`. -/
theorem theorem_6_radial {R : ℝ} (hR : 0 < R) {θ : Coord3 → ℝ} {σ : Coord3 → Mat3} (hθ : ContDiff ℝ ∞ θ)
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y ↦ σ y i j) {t s : ℝ → ℝ} (hθr : ∀ y, ‖y‖ ≤ R → θ y = t ‖y‖)
    (hσr : ∀ y, y ≠ 0 → ‖y‖ ≤ R → ∀ i j, σ y i j = s ‖y‖ * (y i * y j / ‖y‖ ^ 2 - if i = j then 1 / 3 else 0))
    (hmom : ∀ y, ‖y‖ ≤ R → ∀ i, ∑ j, partialCoord j (fun z ↦ σ z i j) y = 2 / 3 * partialCoord i θ y) :
    let mean : (Coord3 → ℝ) → ℝ := fun u ↦ ⨍ y in Metric.ball (0 : Coord3) R, u y
    2 / 3 * mean (fun y ↦ (θ y - mean θ) ^ 2) - mean (fun y ↦ ∑ i, ∑ j, σ y i j ^ 2) = 0 := by sorry

/-- **Buchert's equations on closed slices**, `ȧ/a = ⟨θ⟩/3` and `3 ä/a = -4πG ⟨ρ⟩ + Q`. -/
theorem buchert_slice : Buchert2000 := by sorry

/-- **Buchert's equation for a comoving domain**, `3 ä_𝒟/a_𝒟 = -4πG ⟨ρ⟩_𝒟 + Q_𝒟`. -/
theorem buchert_domain : Buchert2000Domain := by sorry

/-- The positive eigenvalues of `-Δ` on the unit sphere `S³` are the numbers `n(n+2)`, `n ≥ 1`. -/
theorem sphere_spectrum : SphereSpectrum := by sorry

/-- **The conditions on a dust spacetime can be met together.** The closed Friedmann universe with dust, on a time
interval around `t = 0`: the slices are round 3-spheres of radius `a(t) > 0`, the shear is zero and the density is
positive. -/
theorem dustSpacetime_friedmann : ∃ D : DustSpacetime Sphere3, (0 : ℝ) ∈ D.I ∧ ∀ t ∈ D.I,
    (∀ p, 0 < D.ρ t p) ∧ (∀ p, (D.σ t).form p = 0) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (p : Sphere3) (v w : TangentSpace (𝓡 3) p), (D.γ t).inner p v w =
        a ^ 2 * inner ℝ (sphereInclusion p v) (sphereInclusion p w) := by sorry

end CosmicBackreaction

end
