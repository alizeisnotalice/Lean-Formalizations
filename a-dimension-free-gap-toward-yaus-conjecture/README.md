# A Dimension-Free Gap toward Yau's Conjecture — Lean development snapshot

This source-only development snapshot accompanies the preprint [A Dimension-Free Gap toward Yau's Conjecture](https://hexagonmath.org/2612.10365v1). The original version's TeX SHA-256 is `1adc527d19b0466a79bdb6ad54a36a9d2635b303e713e3e49100530d4ed8ff72`.

**Status: development snapshot, not a completed independent formal verification.** The 3,361 Lean source files are a frozen candidate; the original development axiom checks covered 63 designated target statements and 551 shared-foundation declarations with the standard Lean axioms only. This does not establish exact equivalence to all original printed statements, independent cold-build acceptance, or a successful official Comparator run. The later scope audit identified additional literal-statement obligations, including zero-weight source-energy conventions. These must be reconciled with the revised manuscript and independently checked. No claim of a proof of the full Yau conjecture or of Palomar acceptance is made.

`FullPaperSolution.lean` imports the proof-side facades. `FullPaperChallenge.lean` imports independent statement facets; any intentional proof placeholders are isolated in the challenge side. `LEAN-SOURCE-SHA256SUMS` binds the Lean source bytes. The source snapshot uses Lean 4.38.0-rc2 and the pinned Mathlib revision in `lakefile.toml`. The comparison configuration and code are provided for further audit, not as an acceptance certificate.

The source excludes research workflows, private notes and development tooling. No independent human peer review is claimed. Apache-2.0.

The supplied Comparator configuration uses the corrected definition-hole contract (no definition holes; all 63 theorem names and permitted axioms remain unchanged). This is a proposed configuration for future independent validation. Earlier definitionally equal development entries and a later incomplete strict export are not successful strict comparison results.

The manuscript revision clarifies the finite source-energy convention (positive numerator over zero has value +∞), specifies the support requirements for split sources, and narrows an auxiliary recovery statement to the fixed physical pair used in the main proof. Further literal scope alignment and independent validation against the revised statement remain pending. This repository is not a certificate for the revised paper.
