# Only Negative Spatial Curvature Unlocks Cosmic Acceleration Without Dark Energy

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Zenodo DOI (latest version):** https://doi.org/10.5281/zenodo.25482472  
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25482473  
**MSC 2020:** 83F05, 83C05, 53C21, 83-08

## Summary

Starting directly from the exact 3+1 Einstein constraint equations on an arbitrary closed, connected comoving spatial 3-manifold without any background metric or weak-field approximation, this paper combines the momentum constraint, York transverse-traceless (TT) decomposition, and the curved-space Bochner identity to establish an exact remainder identity and sharp upper bound for Buchert's kinematic backreaction scalar $`\mathcal{Q}_\Sigma`$.

Main results:
- **Unconditional non-negative Ricci no-go:** On every closed comoving irrotational-dust slice with $`\mathcal{R}_{ij} \ge 0`$ and $\Lambda = 0$, $`\mathcal{Q}_\Sigma \le -\langle |\sigma^{\mathrm{TT}}|^2 \rangle_\Sigma \le 0`$ and $`3\ddot{a}_\Sigma/a_\Sigma \le -4\pi G\langle\rho\rangle_\Sigma - \langle |\sigma^{\mathrm{TT}}|^2 \rangle_\Sigma \le 0`$ at arbitrary density contrast.
- **Exact space-form sharpness and spectral-gap ceiling:** The ceiling is attained with exact equality on round 3-spheres $S^3$ ($\ell \ge 2$, with an exact $\ell = 1$ compatibility obstruction) and compact hyperbolic 3-manifolds $\mathbb{H}^3/\Gamma$.
- **Conformally flat 3-tori and weak-potential scaling:** Every conformally flat 3-torus has non-negative mean scalar curvature $`\langle\mathcal{R}\rangle_{\mathbb{T}^3} \ge 0`$, yet local negative Ricci alignment achieves the sharp supremum $`\sup \mathcal{Q}_{\mathbb{T}^3}/(4\pi G\langle\rho\rangle_{\mathbb{T}^3}) = 4`$.
- **Exact smooth zero-$`\Lambda`$ accelerating witness and 3+1 numerical relativity:** An explicit closed-form polynomial Sol-type 3-torus solution with algebraically certified strictly positive continuum energy density ($\rho > 0$ everywhere) attains $`q_\Sigma = -1921/5476 \approx -0.3508`$, sustains transient spatial-volume acceleration in 3+1 nonlinear Einstein-dust evolutions (up to $+13.2\%$ scale-factor / $+45.0\%$ volume growth), and confirms controlled TT-shear quenching.
- **Sub-domain and sourced extensions:** Exact Reilly-Bochner boundary terms explain positive regional backreaction on flat bounded sub-domains, and the closed-slice bound generalizes to arbitrary spacelike hypersurfaces with general momentum density $`j_i \neq 0`$.

## Contents

- `negative_spatial_curvature_cosmic_acceleration_v1.pdf` — Preprint PDF.
- `negative_spatial_curvature_cosmic_acceleration_v1.tex` — LaTeX source (`amsart`).
- `figures/` — Four vector PDF figures (`fig1_saturation_and_weak_potential.pdf`, `fig2_sol_phase_diagram.pdf`, `fig3_3p1_evolution_and_gw_quenching.pdf`, `fig4_fluid_and_reilly_subdomain.pdf`).
- [`timestamps/`](https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/main/timestamps) — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps).

## Build Instructions

```bash
pdflatex -interaction=nonstopmode negative_spatial_curvature_cosmic_acceleration_v1.tex
pdflatex -interaction=nonstopmode negative_spatial_curvature_cosmic_acceleration_v1.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (7 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 09:53:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
