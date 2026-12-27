# Density of Riesz Wavelets

[Hexagon 2612.07145v2](https://hexagonmath.org/2612.07145v2), by Yibo Peng, Haotian Tang and Zhihao Zheng. Source manuscript SHA-256
f3e4a0c17bd07376702703e71e337dcc966a2f5d9ff28ec7d3d916f31c5eb931.

Earlier Lean proof, including the exact active-translation/gauge strengthening independently replayed at the original pin: [PTZ-Lean, fixed commit](https://github.com/alizeisnotalice/PTZ-Lean/tree/c5eface762f3dc662b765873ef9358cb80a51c21/Papers/density-of-riesz-wavelets).

The independent comparison statements live in Challenge.lean and their proof adaptations in Solution.lean, with no import of Challenge by Solution. The fixed earlier proof was checked under stable Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. This independent migration uses Lean 4.38.0-rc2 and Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce to support the current Comparator and website toolchain window. No site rendering or registration is claimed.

See [the statement map](STATEMENT-ALIGNMENT.md) for all ten numbered results. For a committed checkout with the pinned Lean and Python 3.11 or later, and the operating system sandbox, run python3 scripts/verify.py OUT in this directory with an unused output location OUT outside the checkout. The script records the two fresh project builds, all nine dependency revisions, exact declaration-name checks and the official batched axiom collector report, and the actual sandboxed Comparator report. The earlier 238 embedded guard occurrences (220 distinct declarations) are preserved exactly by source location in scripts/original-guards.json and in commented query lines; together with the 18 independent comparison targets all 238 distinct names are checked. The official batched collector avoids repeatedly reloading the same private proof dependencies. No query is skipped.

The fresh local source build passed all 196 local Lean modules; 18 independent targets and 220 historical unique guards (238 distinct names total) passed standard-only axiom checks. Sandboxed Comparator 0.2.0 accepted all 18 targets, both statement comparers, and all four kernel checks. This project makes no claim of registry admission, website rendering, or independent human review.
