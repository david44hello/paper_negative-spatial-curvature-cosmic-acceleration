/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers at bad099820035, module TauCeti.Analysis.InnerProductSpace.Gram.Pair. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Gram determinants of pairs

The Gram determinant of two vectors, with inner products valued in a commutative ring, is
`<u, u> * <v, v> - <u, v> * <v, u>`.  Over the reals this is
`<u, u> * <v, v> - <u, v> ^ 2`, the squared area of the parallelogram spanned by the pair and the
denominator in the definition of sectional curvature.

The results here specialize Mathlib's general Gram-matrix API to a pair, exposing the explicit
formula without introducing a second notion of Gram determinant, and record invariance of the
`2 × 2` Gram matrix of a pair under linear isometries (`LinearIsometry.gram_pair`).  The real Gram
determinant `‖u‖² ‖v‖² - ⟪u, v⟫²` of a pair is also differentiated as a function of the pair
(`TauCeti.hasStrictFDerivAt_sq_sub_inner_sq`); in mechanics it is the squared angular momentum
`ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²` of a phase-space point `(q, p)`.  Replacing the pair by
`(a q + b p, c q + d p)` multiplies it by `(a d - b c)²`
(`TauCeti.sq_sub_inner_sq_smul_add_smul`), so changes with `a d - b c = ±1` preserve it.
A bilinear form `B = c ⟪·, ·⟫` has `(B(u, u) B(v, v) - B(u, v)²) / det Gram(u, v) = c²` on
linearly independent pairs
(`TauCeti.apply_self_mul_apply_self_sub_sq_div_det_gram_of_eq_mul_inner`).

Over any `RCLike` scalar field `𝕜`, `(Matrix.gram 𝕜 ![u, v]).det` is the real number
`‖u‖² ‖v‖² - ‖⟪u, v⟫_𝕜‖²` coerced into `𝕜` (`TauCeti.rclike_det_gram_fin_two`); its real
part vanishes iff Cauchy–Schwarz is saturated (`TauCeti.re_det_gram_fin_two_eq_zero_iff`)
(adapted from `naype888-cloud/nava-robertson-schrodinger`, `D1_CauchyGramInequality`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-- The Gram determinant of a pair, for inner products valued in a commutative ring. -/
theorem det_gram_fin_two {𝕜 E : Type*} [CommRing 𝕜] [Inner 𝕜 E] (u v : E) :
    (gram 𝕜 ![u, v]).det =
      inner 𝕜 u u * inner 𝕜 v v - inner 𝕜 u v * inner 𝕜 v u := by
  simp [det_fin_two]

/-- The Gram determinant of a pair in a real inner-product space is its squared parallelogram
area. -/
theorem real_det_gram_fin_two {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    (gram ℝ ![u, v]).det = inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 := by
  rw [det_gram_fin_two, real_inner_comm v u, pow_two]

end Matrix

