# Sidon constants of four integer frequencies

Lean 4 formalization of the seven numbered results of the fixed public [preprint, version 1](https://hexagonmath.org/2612.08498v1), by Yibo Peng, Haotian Tang and Zhihao Zheng.

- `Challenge.lean`: independently specified mathematical definitions and target statements.
- `Solution.lean`: the same target statements proved using the `R533` library.
- `STATEMENT-ALIGNMENT.md`: theorem-by-theorem manuscript crosswalk.
- `calculation-certificate/`: all exact source and input files, the original complete replay, and an independent hash/output verifier.

The source is locked to Lean 4.38.0-rc2 and the matching Mathlib commit in `lake-manifest.json`. Build with `lake exe cache get` and `lake build`. Run `python3 -B calculation-certificate/verify_replay.py` for the finite arithmetic certificates. Run `python3 scripts/verify.py /path/to/new-directory` from a clean committed checkout to export two separate source trees, check every named guard, independently reproduce the finite certificates, and run the official sandboxed Comparator. No precompiled project objects are used by the verifier.

The original manuscript acknowledges AI assistance. OpenAI AI agents assisted Lean proof development and independent comparison statement preparation. A local kernel/Comparator result is not a claim of registry acceptance or editorial review.

## Independent local verification

Two independent local clean source replays succeeded on the pinned toolchain. The first built all 255 Lean modules and audited 5,226 unique declarations (25 comparison targets and 5,201 auxiliary guards) using only standard axioms. The original supplementary computation certificates were independently replayed twice. Official sandboxed Comparator 0.2.0 accepted all six stages, both statement comparers and all four kernels. No remote registry entry or human peer review is claimed. See [verification results](verification/result.json).
