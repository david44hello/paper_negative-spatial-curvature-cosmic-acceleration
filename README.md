# Only Negative Spatial Curvature Unlocks Cosmic Acceleration Without Dark Energy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/ANNCS.LHRXY  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25558081  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25482472

## Abstract

Whether nonlinear cosmic structure formation can drive macroscopic spatial-volume acceleration without dark energy remains a central open question in general relativity because existing weak-limit no-go theorems assume a fixed smooth background metric and small metric perturbations. Starting directly from the exact 3+1 Einstein constraint equations on an arbitrary closed, connected comoving spatial 3-manifold without any background metric or perturbative expansion, we combine the momentum constraint, York transverse-traceless (TT) decomposition, and the curved-space Bochner identity to derive, for non-constant expansion theta, an exact remainder identity and sharp upper bound for Buchert's kinematic backreaction scalar Q_Sigma in terms of the dimensionless Ricci-gradient alignment ratio K_phi. This resolves key questions on both sides of the backreaction debate: (i) on every closed comoving dust slice with non-negative spatial Ricci curvature (R_ij >= 0), non-negative mean density and Lambda = 0, Q_Sigma <= -<|sigma^TT|^2>_Sigma <= 0 and 3 a_ddot/a <= -4 pi G <rho>_Sigma - <|sigma^TT|^2>_Sigma <= 0 at arbitrary density contrast, ruling out backreaction-driven spatial-volume acceleration; (ii) adding orthogonal TT shear strictly lowers Q_Sigma by <|sigma^TT|^2>_Sigma; (iii) every conformally flat 3-torus satisfies non-negative mean scalar curvature <R> >= 0 while single-scale weak-potential slices obey |K_phi| = O(|Phi|), isolating locally aligned negative Ricci curvature (K_phi < 0) as the sole non-perturbative channel for positive Q_Sigma; (iv) the bound is attained with exact equality on round 3-spheres S^3 (l >= 2, with an exact l = 1 compatibility obstruction) and compact hyperbolic 3-manifolds H^3/Gamma, while bounded sub-domains acquire an exact Reilly-Bochner boundary term explaining positive regional backreaction on flat slices; (v) we prove an exact, algebraically certified smooth zero-Lambda accelerating initial-data solution on a Sol-type 3-torus with strictly positive continuum energy density everywhere (q_Sigma = -1921/5476 approx -0.351, |Omega_R| = 6/1369 approx 0.0044), and prove, for positive density, the sharp conformally flat 3-torus acceleration supremum sup Q/(4 pi G <rho>) = 4 despite <R> >= 0; and (vi) the bound generalizes directly to arbitrary closed spacelike hypersurfaces with general momentum density j_i != 0. Double-precision 3D curved-space constraint solvers and 3+1 nonlinear Einstein-dust numerical relativity evolutions confirm 94-99.8% bound tightness, verify sustained transient spatial-volume acceleration (up to +13.2% scale-factor / +45.0% physical volume growth), and demonstrate controlled TT-shear quenching.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1 to 7 and Corollary 1 are proved in Lean, with no step of this paper and no result of the literature assumed. The checked list has 41 theorems. Obata's sphere rigidity theorem of 1962, which the paper cites for Theorem 1 (1), is proved, too, for closed 3-manifolds. For Theorem 5 (2), Lean proves the statements about the initial data and the value of q that the averaged equations give, not the existence of a dust spacetime that develops from these data. Not formalized: Proposition 1, the remarks after Theorems 4, 6 and 7, and the numerical simulations.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000109&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_negative-spatial-curvature-cosmic-acceleration/

## Contents

- `paper/negative_spatial_curvature_cosmic_acceleration_v2.pdf`: the paper (v2, 18 pages).
- `paper/negative_spatial_curvature_cosmic_acceleration_v2.tex`: its LaTeX source.
- `paper/figures/fig1_saturation_and_weak_potential.pdf, paper/figures/fig2_sol_phase_diagram.pdf, paper/figures/fig4_fluid_and_reilly_subdomain.pdf, paper/figures/fig3_3p1_evolution_and_gw_quenching.pdf`: the figures.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
