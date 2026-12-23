-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Uses the library openai/math (Apache 2.0), folder OAI/Yamabe.
module

public import CosmicBackreaction.Geometry.Core
public import OAI.Yamabe.Manifolds.SmoothBumps
public import OAI.Yamabe.Manifolds.BumpExistence
public import OAI.Yamabe.Manifolds.PartitionOfUnity

@[expose] public section

/-!
# The York decomposition on a closed Riemannian 3-manifold

The operator `L` from vector fields to symmetric trace-free tensors has an injective symbol. By the Fredholm
theory of the library, `div L w = div τ` can be solved for every smooth symmetric trace-free `τ`.
-/

noncomputable section

namespace CosmicBackreaction

open OAI OAI.Yamabe OAI.Yamabe.Manifolds Filter Set Topology MeasureTheory
open scoped OAI.Yamabe.NormedInstances ContDiff Manifold

set_option maxSynthPendingDepth 8

namespace York

open OAI.Yamabe.Elliptic OAI.Yamabe.Sobolev

/-! ## The algebra of the symbol -/

/-- Twice the symmetric trace-free part of the bilinear form `g(A ·, ·)`. -/
def symTraceFree (g : Gram Coord3) (A : Coord3 →L[ℝ] Coord3) : Gram Coord3 :=
  g ∘L A + (g ∘L A).flip - (2 / 3 * LinearMap.trace ℝ Coord3 A.toLinearMap) • g

theorem symTraceFree_apply (g : Gram Coord3) (A : Coord3 →L[ℝ] Coord3) (u v : Coord3) :
    symTraceFree g A u v =
      g (A u) v + g (A v) u - 2 / 3 * LinearMap.trace ℝ Coord3 A.toLinearMap * g u v := rfl

theorem symTraceFree_add (g : Gram Coord3) (A B : Coord3 →L[ℝ] Coord3) :
    symTraceFree g (A + B) = symTraceFree g A + symTraceFree g B := by
  ext u v
  simp only [symTraceFree_apply, add_apply, ContinuousLinearMap.toLinearMap_add, map_add]
  ring

theorem symTraceFree_smul (g : Gram Coord3) (c : ℝ) (A : Coord3 →L[ℝ] Coord3) :
    symTraceFree g (c • A) = c • symTraceFree g A := by
  ext u v
  simp only [symTraceFree_apply, smul_apply, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  ring

/-- The trace of the endomorphism `u ↦ ξ(u) v` is `ξ(v)`. -/
theorem trace_smulRight (ξ : Coord3 →L[ℝ] ℝ) (v : Coord3) :
    LinearMap.trace ℝ Coord3 (ξ.smulRight v).toLinearMap = ξ v := by
  have h := LinearMap.trace_smulRight ξ.toLinearMap v
  exact h

theorem exists_ne_zero_orthogonal (ξ η : Coord3 →L[ℝ] ℝ) : ∃ u : Coord3, u ≠ 0 ∧ ξ u = 0 ∧ η u = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := ξ.toLinearMap.prod η.toLinearMap)
    (by simp [Module.finrank_prod])
  obtain ⟨u, hu, hne⟩ := (Submodule.ne_bot_iff _).mp h
  have hu' := LinearMap.mem_ker.mp hu
  exact ⟨u, hne, congrArg Prod.fst hu', congrArg Prod.snd hu'⟩

/-- The symbol of the conformal Killing operator is injective. -/
theorem eq_zero_of_symbol {g : Gram Coord3} (hg : IsGram g) {ξ : Coord3 →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : Coord3}
    (h : symTraceFree g (ξ.smulRight v) = 0) : v = 0 := by
  have key (a b : Coord3) : ξ a * g v b + ξ b * g v a - 2 / 3 * ξ v * g a b = 0 := by
    have := DFunLike.congr_fun (DFunLike.congr_fun h a) b
    rw [symTraceFree_apply, trace_smulRight] at this
    simpa using this
  obtain ⟨u, hu, hξu, hvu⟩ := exists_ne_zero_orthogonal ξ (g v)
  have h1 := key u u
  rw [hξu, hvu] at h1
  have hξv : ξ v = 0 := by
    have := (hg.pos hu).ne'
    have h2 : ξ v * g u u = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right this
  have h3 := key v (g.inverse ξ)
  rw [hξv] at h3
  have h4 : ξ (g.inverse ξ) ≠ 0 := by
    have hne : g.inverse ξ ≠ 0 := fun h0 => hξ (by rw [← hg.apply_inverse ξ, h0, map_zero])
    have := (hg.pos hne).ne'
    rwa [hg.apply_inverse] at this
  have h5 : ξ (g.inverse ξ) * g v v = 0 := by linarith
  exact hg.self_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h4)

theorem symbol_injective {g : Gram Coord3} (hg : IsGram g) {ξ : Coord3 →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective fun v => symTraceFree g (ξ.smulRight v) := by
  intro v w hvw
  refine sub_eq_zero.mp (eq_zero_of_symbol hg hξ ?_)
  have e : ξ.smulRight v = ξ.smulRight (v - w) + ξ.smulRight w := by
    ext u : 1
    simp [smul_sub]
  have hvw' : symTraceFree g (ξ.smulRight v) = symTraceFree g (ξ.smulRight w) := hvw
  rw [e, symTraceFree_add] at hvw'
  exact add_eq_right.mp hvw'

/-! ## The conformal Killing operator as a first-order operator -/

section Operator

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [RegularModel X ⊤] {G : Riemannian X}

theorem regular_gram : (tangentBundle X).gram.Regular ⊤ :=
  (regular_tangentBundle X).hom (regular_tangentBundle X).dual

/-- The covariant derivative of vector fields, as an operator of first order. -/
theorem firstOrder_covField (hG : G.SmoothMetric ⊤) :
    FirstOrder (tangentBundle X) ((tangentBundle X).hom (tangentBundle X)) (covField G)
      (fun _ ξ v => ξ.smulRight v) :=
  firstOrder_covD (regular_tangentBundle X) (hG.smoothConnection_leviCivita ⊤)

omit [RegularModel X ⊤] in
theorem smooth_symTraceFree (hG : G.SmoothMetric ⊤) {A : X → Coord3 →L[ℝ] Coord3} {x : X}
    (hA : ((tangentBundle X).hom (tangentBundle X)).SmoothSectionAt ⊤ A x) :
    (tangentBundle X).gram.SmoothSectionAt ⊤ (fun y => symTraceFree (G y) (A y)) x := by
  have h1 : (tangentBundle X).gram.SmoothSectionAt ⊤ (fun y => G y ∘L A y) x :=
    (hG x).smoothSectionWithin.clm_comp hA
  have h2 : (tangentBundle X).gram.SmoothSectionAt ⊤ (fun y => (G y ∘L A y).flip) x :=
    Bundle.SmoothSectionWithin.clm_flip (R := (1 : VectorBundle X ℝ)) h1
  have h3 : SmoothAt ⊤ (fun y => LinearMap.trace ℝ Coord3 (A y).toLinearMap) x := by
    have := Bundle.SmoothSectionWithin.clm_apply ((hG x).trace (1 : VectorBundle X ℝ)) h1
    refine SmoothAt.congr_of_eventuallyEq (Bundle.smoothSectionWithin_one.mp this) (.of_forall fun y => ?_)
    exact ((hG.isGram y).trace_comp (A y)).symm
  have h4 : SmoothAt ⊤ (fun y => 2 / 3 * LinearMap.trace ℝ Coord3 (A y).toLinearMap) x :=
    smoothAt_const.mul h3
  exact (h1.add h2).sub (Bundle.SmoothSectionWithin.smul h4 (hG x).smoothSectionWithin)

/-- The conformal Killing operator is of first order with the symbol `ξ ⊗ v♭ + v♭ ⊗ ξ - ⅔ ξ(v) g`. -/
theorem firstOrder_killing (hG : G.SmoothMetric ⊤) :
    FirstOrder (tangentBundle X) (tangentBundle X).gram (killingField G)
      (fun x ξ v => symTraceFree (G x) (ξ.smulRight v)) where
  smooth hu := smooth_symTraceFree hG ((firstOrder_covField hG).smooth hu)
  add {x u v} hu hv := by
    change symTraceFree (G x) (covField G (u + v) x) = _
    rw [(firstOrder_covField hG).add hu hv, symTraceFree_add]
    rfl
  leibniz {x f u} hf hu := by
    change symTraceFree (G x) (covField G (f • u) x) = _
    rw [(firstOrder_covField hG).leibniz hf hu, symTraceFree_add, symTraceFree_smul]
    rfl

/-- The divergence of a smooth field of bilinear forms is a smooth one-form. -/
theorem smooth_divTensor (hG : G.SmoothMetric ⊤) {τ : X → Gram Coord3}
    (hτ : (tangentBundle X).gram.SmoothSection ⊤ τ) :
    (tangentBundle X).dual.SmoothSection ⊤ (divTensor G τ) := fun x =>
  (firstOrder_codiv (P := (tangentBundle X).dual) (regular_tangentBundle X).dual
    (fun y => ((hG.smoothConnection_leviCivita ⊤) y).hom
      (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
      (((regular_tangentBundle X) y).of_le le_top) Bundle.regularWithin_one) hG).smooth
    (hτ x)

omit [RegularModel X ⊤] in
theorem smooth_sharp (hG : G.SmoothMetric ⊤) {β : X → Coord3 →L[ℝ] ℝ}
    (hβ : (tangentBundle X).dual.SmoothSection ⊤ β) :
    (tangentBundle X).SmoothSection ⊤ (fun x => (G x).inverse (β x)) := fun x =>
  Bundle.SmoothSectionWithin.clm_apply (hG x).sharp (hβ x)

omit [RegularModel X ⊤] in
theorem smooth_pairing {β : X → Coord3 →L[ℝ] ℝ} (hβ : (tangentBundle X).dual.SmoothSection ⊤ β)
    {v : X → Coord3} (hv : (tangentBundle X).SmoothSection ⊤ v) : Smooth ⊤ (fun x => β x (v x)) := fun x =>
  Bundle.smoothSectionWithin_one.mp (Bundle.SmoothSectionWithin.clm_apply (hβ x) (hv x))

end Operator

/-! ## The elliptic theory -/

section Elliptic

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] {G : Riemannian X}

theorem dimensionLEFour_coord3 : DimensionLEFour Coord3 := ⟨by simp⟩

attribute [local instance] dimensionLEFour_coord3

theorem integrable_of_smooth (hG : G.SmoothMetric ⊤) {f : X → ℝ} (hf : Smooth ⊤ f) :
    Integrable f G.volumeMeasure := by
  have : IsFiniteMeasure G.volumeMeasure := finite_volume hG
  exact hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Boundaryless X] in
/-- A smooth one-form whose pairing with every smooth vector field has integral zero vanishes. -/
theorem eq_zero_of_forall_integral (hG : G.SmoothMetric ⊤) {β : X → Coord3 →L[ℝ] ℝ}
    (hβ : (tangentBundle X).dual.SmoothSection ⊤ β)
    (h : ∀ v, (tangentBundle X).SmoothSection ⊤ v → ∫ x, β x (v x) ∂G.volumeMeasure = 0) : β = 0 := by
  have hs := smooth_sharp hG hβ
  have h0 : (fun x => (G x).inverse (β x)) = 0 := by
    refine eq_zero_of_l2Pairing_eq_zero hG (regular_tangentBundle X) hG (fun x => (hs x).of_le le_top)
      fun v hv => ?_
    rw [← h v hv, l2Pairing]
    exact integral_congr_ae (.of_forall fun x => by
      change G x ((G x).inverse (β x)) (v x) = β x (v x)
      rw [(hG.isGram x).apply_inverse])
  funext x
  have hx : (G x).inverse (β x) = 0 := congrFun h0 x
  rw [← (hG.isGram x).apply_inverse (β x), hx, map_zero]
  rfl

/-- **Solvability.** A smooth one-form `β` that is orthogonal to the smooth conformal Killing fields is
the divergence of `Lw` for a smooth vector field `w`. -/
theorem exists_divTensor_killing_eq (hG : G.SmoothMetric ⊤) {β : X → Coord3 →L[ℝ] ℝ}
    (hβ : (tangentBundle X).dual.SmoothSection ⊤ β)
    (h0 : ∀ v, (tangentBundle X).SmoothSection ⊤ v → killingField G v = 0 →
      ∫ x, β x (v x) ∂G.volumeMeasure = 0) :
    ∃ w : X → Coord3, (tangentBundle X).SmoothSection ⊤ w ∧ divTensor G (killingField G w) = β := by
  have hop := firstOrder_killing hG
  have hk : (tangentBundle X).gram.SmoothFiberMetric ⊤ (fun x => (G x).hom (G x).dual) :=
    fun x => (hG x).hom (hG x).dual
  have hA := hop.adjoint hG (regular_tangentBundle X) regular_gram hG hk
  set D' := adjOp G (tangentBundle X) G (fun x => (G x).hom (G x).dual) (killingField G)
    (fun x ξ v => symTraceFree (G x) (ξ.smulRight v))
  have hinj : ∀ (x : X) (ξ : Coord3 →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Injective ((fun x ξ v => symTraceFree (G x) (ξ.smulRight v) :
        X → (Coord3 →L[ℝ] ℝ) → Coord3 → Gram Coord3) x ξ) :=
    fun x ξ hξ => symbol_injective (hG.isGram x) hξ
  have hL {v : X → Coord3} (hv : (tangentBundle X).SmoothSection ⊤ v) :
      (tangentBundle X).gram.SmoothSection ⊤ (killingField G v) := fun x => hop.smooth (hv x)
  -- The right side is `-2 β♯`.
  let F : X → Coord3 := fun x => (-2 : ℝ) • (G x).inverse (β x)
  have hF : (tangentBundle X).SmoothSection ⊤ F := (smooth_sharp hG hβ).const_smul (-2)
  have hFv (v : X → Coord3) : l2Pairing G G F v = -2 * ∫ x, β x (v x) ∂G.volumeMeasure := by
    rw [l2Pairing, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change G x ((-2 : ℝ) • (G x).inverse (β x)) (v x) = -2 * β x (v x)
    rw [map_smul, (hG.isGram x).apply_inverse]
    rfl
  have : HighOrder 16 := ⟨le_rfl⟩
  have hs : (tangentBundle X).SobolevSection 16 F := hF.sob (regular_tangentBundle X)
  let S := (tangentBundle X).toSobolev 16 F
  have hSv : S.val = F := Bundle.val_toSobolev hs
  have hr : S ∈ (sobolevLaplacian 16 (tangentBundle X) (tangentBundle X).gram (killingField G) D' 0).range := by
    refine (hA.lap_mem_range hinj).mpr fun v hv hv0 => ?_
    rw [zero_smul, add_zero] at hv0
    have hzero : l2Pairing G (fun x => (G x).hom (G x).dual) (killingField G v) (killingField G v) = 0 := by
      rw [hA.l2Pairing_eq (fun x => (hv x).of_le le_top) (fun x => (hL hv x).of_le le_top), hv0,
        l2Pairing_zero_right]
    have hd : killingField G v = 0 := by
      by_contra hne
      exact (l2Pairing_self_pos hG hA.hQ hk (fun x => (hL hv x).of_le le_top) hne).ne' hzero
    change l2Pairing G G S.val v = 0
    rw [hSv, hFv, h0 v hv hd, mul_zero]
  obtain ⟨u, hu⟩ := hr
  have hval := hA.sobolevLaplacian_val (m := 16) 0 u
  change sobolevLaplacian 16 (tangentBundle X) (tangentBundle X).gram (killingField G) D' 0 u = S at hu
  rw [hu, hSv] at hval
  have hw : (tangentBundle X).SmoothSection ⊤ u.val :=
    hA.lap_smooth hinj (t := 0)
      (Bundle.SobolevSection.smoothSection u.property (regular_tangentBundle X) (k := 2) (by decide))
      (by rw [← hval]; exact hF)
  rw [zero_smul, add_zero] at hval
  refine ⟨u.val, hw, sub_eq_zero.mp (eq_zero_of_forall_integral hG
    (fun x => (smooth_divTensor hG (hL hw) x).sub (hβ x)) fun v hv => ?_)⟩
  -- The weak form of the equation.
  have h1 := integral_formInner_killing hG (smoothSym_killing hG hw) (traceZero_killing hG u.val) hv
  have h2 := hA.l2Pairing_eq (fun x => (hv x).of_le le_top) (fun x => (hL hw x).of_le le_top)
  rw [← hval, l2Pairing_comm G hG, hFv, l2Pairing_comm G hk] at h2
  have h3 := h1.symm.trans h2
  have i1 := integrable_of_smooth hG (smooth_pairing (smooth_divTensor hG (hL hw)) hv)
  have i2 := integrable_of_smooth hG (smooth_pairing hβ hv)
  refine (integral_sub i1 i2).trans ?_
  linarith

end Elliptic

/-! ## Functions with prescribed values -/

section Functions

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]

omit [Unparameterized X] [RegularModel X ⊤] in
/-- A nonempty 3-manifold without boundary has infinitely many points. -/
theorem infinite_of_boundaryless [Nonempty X] [Boundaryless X] : Infinite X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have h1 : (leafTarget x).Finite := (Set.toFinite _).image _
  exact infinite_of_mem_nhds (coord x x) (Boundaryless.inside x) h1

/-- Smooth functions that separate finitely many points. -/
theorem exists_smooth_dual [T2Space X] [CompactSpace X] {ι : Type} [Finite ι] {p : ι → X}
    (hp : Function.Injective p) :
    ∃ f : ι → X → ℝ, (∀ i, Smooth ⊤ (f i)) ∧ (∀ i, f i (p i) = 1) ∧ ∀ i j, j ≠ i → f i (p j) = 0 := by
  have h (i : ι) : ∃ f : X → ℝ, Smooth ⊤ f ∧ f (p i) = 1 ∧ ∀ j, j ≠ i → f (p j) = 0 := by
    have hs : (p '' {j | j ≠ i})ᶜ ∈ 𝓝 (p i) := by
      refine (Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨j, hj, hji⟩
      exact hj (hp hji)
    obtain ⟨f, hf, hsupp, h1, -⟩ := HasSmoothBumps.bump (n := ⊤) hs
    refine ⟨f, hf, h1.self_of_nhds, fun j hj => ?_⟩
    by_contra hne
    exact hsupp (subset_tsupport f hne) ⟨j, hj, rfl⟩
  choose f hf using h
  exact ⟨f, fun i => (hf i).1, fun i => (hf i).2.1, fun i => (hf i).2.2⟩

end Functions

end York

section Main

open York OAI.Yamabe.Elliptic OAI.Yamabe.Sobolev

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Coord3] [Unparameterized X] [RegularModel X ⊤]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [Boundaryless X] {G : Riemannian X}

attribute [local instance] dimensionLEFour_coord3

/-- **York 1973, existence.** For a smooth symmetric trace-free `τ` there is a smooth vector field `w` with
`div (Lw) = div τ`. -/
theorem exists_york (hG : G.SmoothMetric ⊤) {τ : X → Gram Coord3} (hτ : SmoothSym τ) (h0 : TraceZero G τ) :
    ∃ w : X → Coord3, (tangentBundle X).SmoothSection ⊤ w ∧
      divTensor G (killingField G w) = divTensor G τ := by
  refine exists_divTensor_killing_eq hG (smooth_divTensor hG hτ.smooth) fun v hv hv0 => ?_
  have h := integral_formInner_killing hG hτ h0 hv
  have hz : ∫ x, formInner G τ (killingField G v) x ∂G.volumeMeasure = 0 := by
    simp [formInner, hv0]
  rw [hz] at h
  linarith

/-- There are a non-constant smooth `θ` and a smooth `w` with `div (Lw) = ⅔ dθ`. -/
theorem exists_momentum_solution [Nonempty X] (hG : G.SmoothMetric ⊤) :
    ∃ (θ : X → ℝ) (w : X → Coord3), Smooth ⊤ θ ∧ (∃ x y, θ x ≠ θ y) ∧
      (tangentBundle X).SmoothSection ⊤ w ∧
      ∀ x, divTensor G (killingField G w) x = (2 / 3 : ℝ) • diff θ x := by
  have hop := firstOrder_killing hG
  let K := smoothKernel (tangentBundle X) (killingField G)
  have hK : FiniteDimensional ℝ K :=
    hop.smoothKernel_finiteDimensional (regular_tangentBundle X) regular_gram
      fun x ξ hξ => symbol_injective (hG.isGram x) hξ
  have hKs (v : K) : (tangentBundle X).SmoothSection ⊤ v.1 := (hop.mem_smoothKernel.mp v.2).1
  -- `n + 2` points and functions that separate them, where `n` is the dimension of the kernel.
  let n := Module.finrank ℝ K
  have := infinite_of_boundaryless (X := X)
  let p : Fin (n + 2) → X := fun i => Infinite.natEmbedding X i
  have hp : Function.Injective p := fun i j hij => Fin.ext ((Infinite.natEmbedding X).injective hij)
  obtain ⟨f, hf, hf1, hf0⟩ := exists_smooth_dual hp
  have hdf {θ : X → ℝ} (hθ : Smooth ⊤ θ) : (tangentBundle X).dual.SmoothSection ⊤ (diff θ) := fun x =>
    SmoothWithin.smoothSectionWithin_dual_diffWithin (n := ⊤) (hθ x) uniqueDiffOnLeaves_univ (mem_univ x)
  have hint {θ : X → ℝ} (hθ : Smooth ⊤ θ) (v : K) : Integrable (fun x => diff θ x (v.1 x)) G.volumeMeasure :=
    integrable_of_smooth hG (smooth_pairing (hdf hθ) (hKs v))
  let Φ : Fin (n + 1) → Module.Dual ℝ K := fun i =>
    { toFun := fun v => ∫ x, diff (f i.succ) x (v.1 x) ∂G.volumeMeasure
      map_add' := fun v v' => by
        rw [← integral_add (hint (hf _) v) (hint (hf _) v')]
        exact integral_congr_ae (.of_forall fun x => map_add _ _ _)
      map_smul' := fun a v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => map_smul (diff (f i.succ) x) a (v.1 x)) }
  have hdep : ¬ LinearIndependent ℝ Φ := fun hli => by
    have := hli.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Fintype.card_fin] at this
    exact absurd this (by simp [n])
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let θ : X → ℝ := fun x => ∑ j, c j * f j.succ x
  have hθ : Smooth ⊤ θ := Smooth.sum fun j _ => fun x => smoothAt_const.mul (hf _ x)
  have hdθ (x : X) (u : Coord3) : diff θ x u = ∑ j, c j * diff (f j.succ) x u := by
    refine (diffWithin_sum_apply (mem_univ x) uniqueDiffOnLeaves_univ
      (fun j _ => (smoothAt_const.mul (hf _ x)).of_le le_top) u).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact diffWithin_const_mul_apply (mem_univ x) uniqueDiffOnLeaves_univ ((hf _ x).of_le le_top) (c j) u
  have h0 (v : X → Coord3) (hv : (tangentBundle X).SmoothSection ⊤ v) (hv0 : killingField G v = 0) :
      ∫ x, ((2 / 3 : ℝ) • diff θ x) (v x) ∂G.volumeMeasure = 0 := by
    let v' : K := ⟨v, hop.mem_smoothKernel.mpr ⟨hv, hv0⟩⟩
    have h1 : ∑ j, c j * ∫ x, diff (f j.succ) x (v x) ∂G.volumeMeasure = 0 := by
      have := DFunLike.congr_fun hc v'
      rw [LinearMap.sum_apply] at this
      exact this
    have h2 : ∫ x, diff θ x (v x) ∂G.volumeMeasure = 0 := by
      simp_rw [hdθ]
      rw [integral_finsetSum _ fun j _ => (hint (hf j.succ) v').const_mul (c j)]
      simp_rw [integral_const_mul]
      exact h1
    change ∫ x, (2 / 3 : ℝ) * diff θ x (v x) ∂G.volumeMeasure = 0
    rw [integral_const_mul, h2, mul_zero]
  obtain ⟨w, hw, hdiv⟩ := exists_divTensor_killing_eq hG ((hdf hθ).const_smul (2 / 3 : ℝ)) h0
  refine ⟨θ, w, hθ, ⟨p i.succ, p 0, ?_⟩, hw, fun x => congrFun hdiv x⟩
  have e1 : θ (p 0) = 0 := Finset.sum_eq_zero fun j _ => by
    rw [hf0 _ _ (Fin.succ_ne_zero j).symm, mul_zero]
  have e2 : θ (p i.succ) = c i := by
    change ∑ j, c j * f j.succ (p i.succ) = c i
    rw [Finset.sum_eq_single i, hf1, mul_one]
    · intro j _ hj
      rw [hf0 _ _ fun h => hj (Fin.succ_injective _ h).symm, mul_zero]
    · simp
  rw [e1, e2]
  exact hi

end Main

end CosmicBackreaction

end
