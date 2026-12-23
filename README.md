# Rémond's (2017) Height Gap Conjecture Proved for Radical Towers at Finitely Many Primes

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/GQEKW.FZBEM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567897  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25322258  
**Hexagon:** https://hexagonmath.org/2612.03682  

## Summary

For a number field `K`, a finitely generated subgroup `Γ ⊂ K^×`, and any finite set `S` of rational primes, let `F` be obtained by adjoining to `K^ab` all roots of elements of `Γ` of orders supported on `S`. We prove that for every nonzero algebraic number `x` outside the full division hull of `Γ`, the infimum of `h(x/y)` over `y` in that hull is at least `c / (D^4 log(2D))`, where `h` is the logarithmic Weil height and `D = [F(x) : F]`, with no local independence, good reduction, or non-Wieferich hypotheses. More generally, for a product of an abelian variety and a split torus, Rémond's height gap over the full torsion field (and its finite extensions) implies the corresponding gap after adjoining all `S`-division points of any finitely generated subgroup — holding unconditionally for CM abelian varieties and powers of any elliptic curve over `ℚ`, also with split torus factors.

## Repository Contents

- `paper/remond_height_gap_division_towers_v2.pdf` — Frozen `v2` manuscript PDF (15 pages).
- `paper/remond_height_gap_division_towers_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_remond-height-gap-division-towers/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_remond-height-gap-division-towers/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_remond-height-gap-division-towers/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 6 of 9 checked statements are proved unconditionally (the annihilation step and p-primary continuous cocycle extension (5) for a discrete p-primary module with finite-image cocycle in Section 3, the uniform p-adic matrix orbit lemma of Section 6.1, the binomial valuation step and depth-one powering bound in Section 8.2, and the Vandermonde Weil-height bound in Section 8.3), and 3 (the parameter-choice deduction of the Vandermonde bound, the moving-case bound, and the three-case combination for (2) in Section 8.3) are proved from unformalized paper inequalities established in Section 8 of this paper (the N-parameter Vandermonde inequality, the moving-case relation (13) with the Vandermonde bound at δ = c/D, and the three case bounds of Section 8), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems I and II themselves, abelian varieties, Néron–Tate heights, higher ramification groups, p-adic Lie theory, Raynaud uniformization, prime-to-p cocycle vanishing, and the rank-zero transfer are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:51:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
