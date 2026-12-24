/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.Normed.Operator.LinearIsometry. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Linear independence, postcomposition, and separation-quotient lifts of linear isometries

A linear isometry is injective, so composing an indexed family or a pair of vectors with a linear
isometry preserves linear independence (`LinearIsometry.linearIndependent_iff` and
`LinearIsometry.linearIndependent_pair_iff`).

Postcomposition by a (semilinear) isometry `i` acts pointwise on continuous linear maps, and
its image consists precisely of the operators whose values lie in the range of `i`
(`LinearIsometry.range_postcomp`). Consequently, if the range of `i` is closed, the
postcomposition operator also has closed range (`LinearIsometry.isClosed_range_postcomp`).
This lets regularity of an operator-valued map be checked after a closed isometric embedding
of the codomain, for instance of alternating maps into multilinear maps. We also record
submodule codomain restriction (`LinearIsometry.codRestrict`) and dense-range surjectivity for
complete domains (`LinearIsometry.surjective_of_denseRange`, `LinearIsometry.equivOfDenseRange`).

Dually, precomposition with a linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F` is a linear isometric
equivalence `LinearIsometryEquiv.precomp G e : (F →L[𝕜] G) ≃ₗᵢ[𝕜] (E →L[𝕜] G)` for any seminormed
target `G`. Taking `G = 𝕜` gives contravariant functoriality of the continuous dual on linear
isometric equivalences, used to pass between duals and biduals of submodules and quotients.
Conjugating an operator by a linear isometric equivalence preserves its norm
(`LinearIsometryEquiv.norm_conjContinuousAlgEquiv_apply`) and its distance to the identity
(`LinearIsometryEquiv.norm_comp_comp_symm_sub_id`).

Also defines `SeparationQuotient.liftₗᵢ`, descending any semilinear isometry `E →ₛₗᵢ[σ₁₂] F`
into a separated normed module `F` to `SeparationQuotient E →ₛₗᵢ[σ₁₂] F`, together with its
characteristic, uniqueness, and auxiliary scalar-equivariance lemmas.
-/

public section

open Set
open scoped Matrix

namespace LinearIsometry

section LinearIndependent

variable {R ι E F : Type*} [Semiring R] [NormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module R F] (l : E →ₗᵢ[R] F)

/-- A linear isometry preserves linear independence of an indexed family. -/
@[simp]
protected theorem linearIndependent_iff {v : ι → E} :
    LinearIndependent R (l ∘ v) ↔ LinearIndependent R v :=
  l.toLinearMap.linearIndependent_iff_of_injOn l.injective.injOn

/-- A linear isometry preserves linear independence of a pair. -/
@[simp]
theorem linearIndependent_pair_iff {u v : E} :
    LinearIndependent R ![l u, l v] ↔ LinearIndependent R ![u, v] := by
  have hcomp : (![l u, l v] : Fin 2 → F) = l ∘ ![u, v] :=
    funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [hcomp, l.linearIndependent_iff]

end LinearIndependent

variable {𝕜 𝕜₂ 𝕜₃ D E F : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [SeminormedAddCommGroup D] [NormedSpace 𝕜 D]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₃ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜 →+* 𝕜₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂] [RingHomIsometric σ₁₃]

variable [NormedAddCommGroup E] [NormedSpace 𝕜₂ E]

end LinearIsometry


