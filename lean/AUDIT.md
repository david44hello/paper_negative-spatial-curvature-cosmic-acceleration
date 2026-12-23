# Kernel axiom audit

Lean reported dependencies for 41 distinct declarations in 41 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CosmicBackreaction.boundaryIntegral_gauss` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.boundaryIntegral_tendsto` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.buchert_domain` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.buchert_slice` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.corollary_1` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.deceleration_eq` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.dustSpacetime_friedmann` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.negative_alignment_of_pos` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.sphere_spectrum` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_1_nonround` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_1_obata` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_1_warped` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_2_hypotheses` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_2_shear` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_2_strict` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_3` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_1_potential` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_2` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_2_flat` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_3_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_3_1_hyperbolic` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_3_1_sphere` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_3_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_4` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_4_omega` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_5_1` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_5_1_threshold` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_5_2` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_6` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_6_acceleration` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_6_ball` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_6_flat` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_6_radial` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_6_sources` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.theorem_7` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.variance_pos_iff` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.volume_exists_unique` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.volume_exists_unique'` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `CosmicBackreaction.york_decomposition` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
