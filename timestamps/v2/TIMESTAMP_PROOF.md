# Cryptographic Timestamp Proof — paper_remond-height-gap-division-towers (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_remond-height-gap-division-towers (v2)`
- **Proof Package Generated:** `2026-12-23 13:51:10 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6e713cf6c3d1ddc7771df3583777621e3175740dc867fd8c02a073683cd5888e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:51:09 UTC** (signed by DigiCert, serial `0x31876248CE76D07E6E8AB64E8A3C8142`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:51 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `remond_height_gap_division_towers_v2_frozen.pdf` | 556,205 | `83f875c9810493a329b291b7bbf85a97189e42b037a2c588e5d16b08af0d2d78` |
| `remond_height_gap_division_towers_v2_source.zip` | 22,936 | `2f6c626649542001fdb78add4853ae9c09315cd6fe236d52bedf846a229d6b27` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6e713cf6c3d1ddc7771df3583777621e3175740dc867fd8c02a073683cd5888e`) at **`2026-12-23 13:51:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `remond_height_gap_division_towers_v2_frozen.pdf.tsr` certifies `remond_height_gap_division_towers_v2_frozen.pdf` (SHA-256 `83f875c9810493a329b291b7bbf85a97189e42b037a2c588e5d16b08af0d2d78`) at **`2026-12-23 13:51:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6e713cf6c3d1ddc7771df3583777621e3175740dc867fd8c02a073683cd5888e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `remond_height_gap_division_towers_v2_frozen.pdf.ots` certifies `remond_height_gap_division_towers_v2_frozen.pdf` (SHA-256 `83f875c9810493a329b291b7bbf85a97189e42b037a2c588e5d16b08af0d2d78`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567897
- **GitHub:** https://github.com/david44hello/paper_remond-height-gap-division-towers/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25567897`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_remond-height-gap-division-towers/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_remond-height-gap-division-towers`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_remond-height-gap-division-towers (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `remond_height_gap_division_towers_v2_frozen.pdf` and `remond_height_gap_division_towers_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
