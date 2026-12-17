# Rémond's (2017) Height Gap Conjecture Proved for Radical Towers at Finitely Many Primes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Rémond's (2017) Height Gap Conjecture Proved for Radical Towers at Finitely Many Primes*.

## Summary

For a number field `K`, a finitely generated subgroup `Γ ⊂ K^×`, and any finite set `S` of rational primes, let `F` be obtained by adjoining to `K^ab` all roots of elements of `Γ` of orders supported on `S`. We prove that for every nonzero algebraic number `x` outside the full division hull of `Γ`, the infimum of `h(x/y)` over `y` in that hull is at least `c / (D^4 log(2D))`, where `h` is the logarithmic Weil height and `D = [F(x) : F]`, with no local independence, good reduction, or non-Wieferich hypotheses. More generally, for a product of an abelian variety and a split torus, Rémond's height gap over the full torsion field (and its finite extensions) implies the corresponding gap after adjoining all `S`-division points of any finitely generated subgroup — holding unconditionally for CM abelian varieties and powers of any elliptic curve over `ℚ`, also with split torus factors.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/remond_height_gap_division_towers_v1.pdf` | Frozen `v1` manuscript PDF (15 pages) |
| `paper/remond_height_gap_division_towers.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`RemondHeightGap`, `9` unconditional `PROVED` declarations across `12` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`9` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems I and II kept in paper):** Selected steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the `p`-primary cocycle extension in Section 3, the uniform `GL_r(ℤ_p)` orbit lemma of Section 6.1, and the unconditional Vandermonde Weil-height bound and selected depth and exponent estimates in Section 8. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
