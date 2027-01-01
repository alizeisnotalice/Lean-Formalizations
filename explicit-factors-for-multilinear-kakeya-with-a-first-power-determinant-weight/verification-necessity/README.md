# Section 7 supplementary verification receipt

Verified 2027-01-02 with the project's pinned Lean 4.38.0-rc2 and Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce.

- The original seven independent targets and 745 standard-axiom guards retain the original sandboxed Comparator result and two separate clean-source replays; the 105 previous Lean files are byte-identical to those historical sources.
- New proof module and independently written Mathlib-only Challenge and corresponding Solution each actually built from newly added source, with previously checked dependencies. All 35 new publicly named proofs passed `#print axioms` with only `propext`, `Classical.choice`, `Quot.sound` (see [axioms.txt](axioms.txt)).
- Actual independently generated challenge and solution exports were compared with official Comparator 0.2.0 in `--paranoid`, sandboxed from-export mode. The three target statements, both statement comparers, the official standard-axiom check and all four kernels passed. The exact [receipt.json](receipt.json) gives their hashes, raw report hash and build receipts. The [comparator-redacted.json](comparator-redacted.json) retains the actual report, with only the absolute local export filename replaced by its basename. Its build and export entries are correctly marked skipped because those steps were performed separately. No new full ten-target independent cold build is claimed.
- The raw exports are 159 MiB and 207 MiB, separately retained with recorded SHA-256 hashes; they are intentionally not bundled. The original public version and verification configuration remain available at the immutable commit given in the receipt. No human review, external registration, or Mathlib acceptance is implied.

For an independent cold rerun of the supplemental comparison use a fresh checkout, the pinned manifest and `lake comparator --config comparator-necessity.json --paranoid --json`.
