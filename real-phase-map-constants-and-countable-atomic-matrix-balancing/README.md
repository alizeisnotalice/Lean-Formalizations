# Real phase-map constants and countable atomic matrix balancing

Formalization of Yibo Peng, Haotian Tang and Zhihao Zheng,
[Hexagon 2612.08445v1](https://hexagonmath.org/2612.08445v1).
The manuscript credits Zixuan He for the finite complex comparison. No
separate priority claim is made here.

`Challenge.lean` contains standalone Mathlib-based comparison statements
with actual matrix norms, independent Gaussian product law, positive-definite
weights, and genuine Hilbert tuple amplifications. `Solution.lean` uses the
included proofs. `STATEMENT-ALIGNMENT.md` maps all four numbered results and
their explicit constants to the individual targets.

Toolchain: Lean 4.38.0-rc2, Mathlib b388042a3844422c2f0c29bb40a8c3c0595befce,
with exact transitive package revisions in `lake-manifest.json`. The
reused source files are included locally and recorded by SHA-256; no
external project proof objects are required.

Reproduce from the committed repository with Python 3.11+, Git, the
pinned toolchain and the official Mathlib cache:

```sh
python3 scripts/verify.py /path/to/new-verification-output
```

This exports the same committed source twice, builds every module from
source, audits every comparison target and recorded auxiliary guard, and
invokes the official sandboxed Comparator with paranoid checking.
Independent local verification passed on 2026-12-28: two source-only
replays, 17 comparison targets and 399 distinct standard-axiom checks.
The sandboxed Comparator 0.2.0 accepted both statement comparers and all
four kernel checks. No remote Palomar registration or independent human
review is claimed.

The original manuscript discloses OpenAI ChatGPT assistance. This
formalization was prepared with OpenAI AI agents and checked using Lean.
