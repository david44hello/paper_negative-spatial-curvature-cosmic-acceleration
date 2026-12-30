# Cryptographic Timestamp Proof — paper_negative-spatial-curvature-cosmic-acceleration (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_negative-spatial-curvature-cosmic-acceleration (v3)`
- **Proof Package Generated:** `2026-12-30 12:15:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `51f91bc1192ff15f7cb64e2e5ec63b23c158122c0885b01e8d7a34bc6235fef3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 12:15:37 UTC** (signed by DigiCert, serial `0x963075630D82B364E704F34B97FF89`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 12:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `negative_spatial_curvature_cosmic_acceleration_v3.pdf` | 774,087 | `b6b876cba0050a6c2e647063e6469d6d2edd3a2cf0d3abae17c60ecec146c93f` |
| `negative_spatial_curvature_cosmic_acceleration_v3.tex` | 92,861 | `e8bb2a73e98631e45f072e3a64c41c4f98f37c88aa008308789fd8ae62469f76` |
| `negative_spatial_curvature_cosmic_acceleration_v3_source.zip` | 251,574 | `eb27c73ec6f76130d4b6fbb4817f2373d70f05b022ce6da6bebb9e3e97161d08` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `51f91bc1192ff15f7cb64e2e5ec63b23c158122c0885b01e8d7a34bc6235fef3`) at **`2026-12-30 12:15:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `negative_spatial_curvature_cosmic_acceleration_v3.pdf.tsr` certifies `negative_spatial_curvature_cosmic_acceleration_v3.pdf` (SHA-256 `b6b876cba0050a6c2e647063e6469d6d2edd3a2cf0d3abae17c60ecec146c93f`) at **`2026-12-30 12:15:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `51f91bc1192ff15f7cb64e2e5ec63b23c158122c0885b01e8d7a34bc6235fef3`) — **Pending Bitcoin confirmation — submitted 2026-12-30 12:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `negative_spatial_curvature_cosmic_acceleration_v3.pdf.ots` certifies `negative_spatial_curvature_cosmic_acceleration_v3.pdf` (SHA-256 `b6b876cba0050a6c2e647063e6469d6d2edd3a2cf0d3abae17c60ecec146c93f`) — **Pending Bitcoin confirmation — submitted 2026-12-30 12:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25790379
- **GitHub:** https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25790379`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_negative-spatial-curvature-cosmic-acceleration`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_negative-spatial-curvature-cosmic-acceleration (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `negative_spatial_curvature_cosmic_acceleration_v3.pdf` and `negative_spatial_curvature_cosmic_acceleration_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
