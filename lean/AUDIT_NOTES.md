# Audit notes

Notes for readers of [AUDIT.md](AUDIT.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The map's line numbers refer to the paper's Markdown source of version 1.10.

## Status words

- `PROVED`: proved in Lean from the three standard axioms alone, with only the hypotheses stated in the theorem.
- `not formalized`: outside the formalization, for the reason given in the map.

## Rows that need a remark

- `sec3_lemma` is the Lemma of Section 3 for cocycles with values in the `p`-primary part `T = M[p^∞]`. The paper's first step, that a cocycle into all of `M` has zero prime-to-`p` part because `U` is pro-`p`, is not formalized. The paper obtains the finite image of `f` from compactness; the theorem takes it as a hypothesis and needs no compactness of `V`.
- `sec3_annihilation` holds for any abelian group `H` in which every element is killed by a power of `p`; the prime `p` need not be odd, and `j = 0` is allowed.
- `sec6_1_lemma` is stated for any group `P` with homomorphisms to `GL_{r_p}(ℤ_p)`; continuity and closedness of the image, which the paper mentions, are not needed. The element `ξ` is given by representatives in `ℚ_p^{r_p}`, and a relation `Σ (g_i ξ − h_i ξ) = 0` in `∏_p (D_p ⊗ ℚ_p)/D_p` is the statement that the corresponding sum of representatives is integral at every `p ∈ S`.
- `sec8_2_binomial_step` and `sec8_2_depth_one` hold for any additive valuation with values in `ℝ ∪ {∞}` on a commutative ring with `w(p) = 1`; in the paper the ring is an algebraic closure of a `p`-adic field.
- `sec8_3_vandermonde_bound` measures the proportion of places by local degrees over `[K : ℚ]`, so its constant depends only on `p`, and it allows any finite set `W` of places. For places of `K` above a place `v` of a fixed number field `k`, the paper's proportion of prolongations differs by the fixed factor `[k_v : ℚ_p]/[k : ℚ]`.
- `sec8_3_choice_of_N` takes the paper's Vandermonde inequality as its hypothesis for every `N ≥ 2`; it is the paper's choice of `N`, kept as its own row. `sec8_3_vandermonde_bound` proves the bound without that hypothesis.
- `sec8_3_moving_case` and `sec8_3_combine` are the computations that turn the bounds of Section 8 into the exponent of (2). The bounds they start from (equation (13), the fixed case of Section 8.1 and the degree-one gap) rest on parts of the paper that are not formalized, so Theorem II is not proved here.

## Route differences

See [WHAT_TO_READ.md](WHAT_TO_READ.md), section "Where Lean takes another route".

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
