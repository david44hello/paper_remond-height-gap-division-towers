# Lean proofs: steps of the proof of Rémond's height gap for division towers at finite sets of primes

This folder proves in Lean 4 selected self-contained steps of the paper's proofs that Lean's mathematical library (Mathlib) can state: the extension of a translation cocycle across one step of a filtration (Section 3, Lemma and equation (5), for coefficients in the `p`-primary part after the paper's reduction to it) with its annihilation step, the uniform lemma on orbits (Section 6.1), the raising of local depth by powering (Section 8.2), and in Section 8.3 the Vandermonde lower bound for the Weil height together with the computation that turns the local estimates into the exponent of (2). The paper's main results, Theorems I and II, are not formalized. Both use higher ramification groups and `p`-adic Lie theory (Sen's theorem), and Theorem I also uses abelian varieties and Néron–Tate heights; these are beyond the current scope of Mathlib. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full; no theorem takes a cited result as given, and the Lean files contain no axioms of their own.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 9 distinct declarations across 9 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
