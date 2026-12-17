# Kernel axiom audit

Lean reported dependencies for 9 distinct declarations in 9 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RemondHeightGap.sec3_annihilation` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec3_lemma` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec6_1_lemma` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec8_2_binomial_step` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec8_2_depth_one` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec8_3_choice_of_N` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec8_3_combine` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec8_3_moving_case` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RemondHeightGap.sec8_3_vandermonde_bound` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
