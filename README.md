# Only Negative Spatial Curvature Unlocks Cosmic Acceleration Without Dark Energy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/ANNCS.LHRXY  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25790379  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25482472  
**Hexagon Math:** https://hexagonmath.org/2612.06695

## Abstract

Can an uneven distribution of matter speed up the expansion of the universe without dark energy? Green and Wald showed that short-wavelength perturbations of a smooth background cannot imitate dark energy if matter satisfies the weak energy condition. We use the exact Einstein constraint equations for a closed universe filled with irrotational dust of positive density, and assume no background and no symmetry. We prove a formula for the backreaction, the term by which uneven expansion and shear change the acceleration, and deduce a sharp upper bound whose sign is opposite to that of a weighted mean of the Ricci curvature. Without a cosmological constant the scale factor, which is the cube root of the volume, can accelerate only if the Ricci curvature is negative somewhere. We construct an explicit three-torus on which it does accelerate, with deceleration parameter -1921/5476, about -0.351. On conformally flat tori the mean scalar curvature is never negative, and yet the backreaction can be almost four times as large as acceleration requires. The factor 4 is the supremum, and it is not attained. When we evolve the explicit torus numerically, the acceleration ends after the volume has grown by 45%.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1 to 7 and Corollary 1 are proved in Lean, with no step of this paper and no result of the literature assumed. The checked list has 41 theorems. Obata's sphere rigidity theorem of 1962, which the paper cites for Theorem 1 (1), is proved, too, for closed 3-manifolds. For Theorem 5 (2), Lean proves the statements about the initial data and the value of q that the averaged equations give, not the existence of a dust spacetime that develops from these data. Not formalized: Proposition 1, the remarks after Theorems 4, 6 and 7, the tori after Theorem 3 on which the bound is attained, the remark after Corollary 1 that the value 4 is not attained, the example after Theorem 6, Appendix B, and the numerical simulations.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000109&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_negative-spatial-curvature-cosmic-acceleration/

## Contents

- `paper/negative_spatial_curvature_cosmic_acceleration_v3.pdf`: the paper (v3, 23 pages).
- `paper/negative_spatial_curvature_cosmic_acceleration_v3.tex`: its LaTeX source.
- `paper/figures/fig_front1_alignment.pdf, paper/figures/fig_front2_conformal.pdf, paper/figures/fig_cases_and_weak.pdf, paper/figures/fig_sol_family.pdf, paper/figures/fig_flux_and_box.pdf, paper/figures/fig_evolution.pdf, paper/figures/fig_residuals.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/blob/main/timestamps/v1/SHA256SUMS.txt) (7 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 09:53:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:10:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:15:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982305** (`2026-12-30 12:19:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
