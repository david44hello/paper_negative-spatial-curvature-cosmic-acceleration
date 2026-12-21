# Cryptographic Timestamp Proof — paper_negative-spatial-curvature-cosmic-acceleration (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_negative-spatial-curvature-cosmic-acceleration (v1)`
- **Proof Package Generated:** `2026-12-21 09:53:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0b7b26856d5e00921b6fd94cf11e014d8c0a9f81c3f13c8121d69cc1416dc0a0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 09:53:05 UTC** (signed by DigiCert, serial `0xD1E3F97C6440B17FF1B4D6CB938C838A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 09:53 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `negative_spatial_curvature_cosmic_acceleration_v1.pdf` | 887,968 | `10c9aef3fddda95d256b5309652067d19184c32fe6f60924d072b4181da7f2ec` |
| `negative_spatial_curvature_cosmic_acceleration_v1.tex` | 90,020 | `fa4c7da10204cb59b93999216ea790d48a94c42bde4f264cacb556b1d52c252c` |
| `negative_spatial_curvature_cosmic_acceleration_v1_source.zip` | 172,648 | `da4a293ce6736b85564175b87afaf861d91d6c93709bd72c128746c3098b63e3` |
| `figures/fig1_saturation_and_weak_potential.pdf` | 60,347 | `2a4a3e82441ca60fd80639ba0f408c4b60cb8dd141d13859b1992229c31f646f` |
| `figures/fig2_sol_phase_diagram.pdf` | 52,569 | `95d785a3a11cb75900c64df74ce034dc2ccf7fa74cc92552855592007fb59026` |
| `figures/fig3_3p1_evolution_and_gw_quenching.pdf` | 56,205 | `a1e840e7ba4df26b178494a04863d87fc7d6ceb3724823b896f2cae43e4fb04d` |
| `figures/fig4_fluid_and_reilly_subdomain.pdf` | 47,791 | `4b8b23a4aa4dbd941409a46430909d350a9246e52a48d0232477e6d04c001e61` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0b7b26856d5e00921b6fd94cf11e014d8c0a9f81c3f13c8121d69cc1416dc0a0`) at **`2026-12-21 09:53:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `negative_spatial_curvature_cosmic_acceleration_v1.pdf.tsr` certifies `negative_spatial_curvature_cosmic_acceleration_v1.pdf` (SHA-256 `10c9aef3fddda95d256b5309652067d19184c32fe6f60924d072b4181da7f2ec`) at **`2026-12-21 09:53:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0b7b26856d5e00921b6fd94cf11e014d8c0a9f81c3f13c8121d69cc1416dc0a0`) — **Pending Bitcoin confirmation — submitted 2026-12-21 09:53 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `negative_spatial_curvature_cosmic_acceleration_v1.pdf.ots` certifies `negative_spatial_curvature_cosmic_acceleration_v1.pdf` (SHA-256 `10c9aef3fddda95d256b5309652067d19184c32fe6f60924d072b4181da7f2ec`) — **Pending Bitcoin confirmation — submitted 2026-12-21 09:53 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25482473
- **GitHub:** https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25482473`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_negative-spatial-curvature-cosmic-acceleration (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `negative_spatial_curvature_cosmic_acceleration_v1.pdf` and `negative_spatial_curvature_cosmic_acceleration_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
