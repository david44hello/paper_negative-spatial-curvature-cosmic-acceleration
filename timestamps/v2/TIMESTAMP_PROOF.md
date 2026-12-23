# Cryptographic Timestamp Proof — paper_negative-spatial-curvature-cosmic-acceleration (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_negative-spatial-curvature-cosmic-acceleration (v2)`
- **Proof Package Generated:** `2026-12-23 11:10:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8d27bbc3b3d3e56851c5e52a77c237178d6c9f8b6e138491052a6649c791af7d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:10:16 UTC** (signed by DigiCert, serial `0x9F6EF18C6726A621DDAF7B0DC9513E2F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `negative_spatial_curvature_cosmic_acceleration_v2.pdf` | 894,453 | `51c4e7accfc1b0901c432b45176b3412125ab61e45c358ef078db266107c4c96` |
| `negative_spatial_curvature_cosmic_acceleration_v2.tex` | 91,666 | `b1421b8e589be01438cb139960043fbd3ea1e202389d4c5382ee3cf7434a4d50` |
| `negative_spatial_curvature_cosmic_acceleration_v2_source.zip` | 173,076 | `a99b625b9ca5c786cb716c0bfd66202ca5df746965a5b86517f130a2055df9f2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8d27bbc3b3d3e56851c5e52a77c237178d6c9f8b6e138491052a6649c791af7d`) at **`2026-12-23 11:10:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `negative_spatial_curvature_cosmic_acceleration_v2.pdf.tsr` certifies `negative_spatial_curvature_cosmic_acceleration_v2.pdf` (SHA-256 `51c4e7accfc1b0901c432b45176b3412125ab61e45c358ef078db266107c4c96`) at **`2026-12-23 11:10:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8d27bbc3b3d3e56851c5e52a77c237178d6c9f8b6e138491052a6649c791af7d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `negative_spatial_curvature_cosmic_acceleration_v2.pdf.ots` certifies `negative_spatial_curvature_cosmic_acceleration_v2.pdf` (SHA-256 `51c4e7accfc1b0901c432b45176b3412125ab61e45c358ef078db266107c4c96`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558081
- **GitHub:** https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558081`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `negative_spatial_curvature_cosmic_acceleration_v2.pdf` and `negative_spatial_curvature_cosmic_acceleration_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
