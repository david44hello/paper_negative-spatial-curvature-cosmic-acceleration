/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.InnerProductSpace.Nondegenerate. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Nondegeneracy of the real inner product

The real inner product `innerₗ E` is a nondegenerate bilinear form on `E`
(`TauCeti.nondegenerate_inner`): a vector orthogonal to every vector is orthogonal to itself, hence
zero. This is the hypothesis under which Mathlib's bilinear-form constructions, such as the dual
basis `LinearMap.BilinForm.dualBasis`, apply to the inner product. The inner product is also
symmetric (`TauCeti.isSymm_innerₗ`) and positive definite
(`TauCeti.posDef_toQuadraticMap_innerₗ`), and it is the bilinear form of the continuous inner
product `innerSL ℝ` (`TauCeti.toBilinForm_innerSL`). In finite dimension it is
moreover a perfect pairing (`TauCeti.bijective_innerₗ`), as Mathlib's `exteriorPower.hodgeStar`
requires of its bilinear form. Its pullback along an injective linear map, such as the metric
induced by an immersion, is again nondegenerate (`TauCeti.nondegenerate_inner_comp`), so a vector
is determined by its pairings with it (`TauCeti.eq_of_forall_inner_comp`).

The dual basis of a basis `b` for the inner product pairs with a vector to give its coordinates
in `b` (`Module.Basis.inner_dualBasis_left`), and it is obtained from `b` by the inverse of the Gram
matrix (`Module.Basis.dualBasis_innerₗ_eq_sum`). In a coordinate frame `∂ᵢ` of a Riemannian metric
`g`, the `i`-th dual basis vector is thus the image `(dxⁱ)♯ = ∑ⱼ gⁱʲ ∂ⱼ` of the coordinate covector
`dxⁱ` under the sharp isomorphism.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product is a symmetric bilinear form. -/
theorem isSymm_innerₗ : LinearMap.BilinForm.IsSymm (innerₗ E) :=
  LinearMap.BilinForm.isSymm_iff.2 isSymm_inner

end TauCeti

