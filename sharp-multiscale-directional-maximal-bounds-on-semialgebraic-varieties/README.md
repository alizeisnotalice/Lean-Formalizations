# Sharp multiscale directional maximal bounds on semialgebraic varieties

Lean formalization of the fixed public source [Hexagon 2612.09842v1](https://hexagonmath.org/2612.09842v1) by Yibo Peng, Haotian Tang and Zhihao Zheng (28 December 2026).

The formal statements use the actual all-positive-radius centered line averages, maximally sharply truncated Hilbert transform, normalized Euclidean plane-ball averages, semialgebraic projective/Grassmannian parameter carriers and their polynomial complexity, and grouped independently varying scales. They cover the sharp carrier-dependent cardinality rates, below-two strong bounds and weak endpoint, carrier-wall partitioning, sampling and conflict estimates, and the algebraic sharp plane examples. See [statement alignment](STATEMENT-ALIGNMENT.md) and [exact target mapping](STATEMENT-ALIGNMENT.tsv).

## Verification

The original **14 numbered environments and 3 section-level conclusion groups (Sections 11, 12 and 13)** are represented by **38 independent comparison targets** in nine separately built projects. Each of the nine passed the cold solution build (A), full recursive standard-axiom audit, matched target types/fingerprints, and an independent fresh official sandboxed Comparator build/export/comparison (B). Comparator 0.2.0 returned accepted with exit zero, both statement comparers and all four kernels (con-ron, con-leche, Lean default and Lean paranoid) successful. A verified prefix of the long C-wall-joint-b A build was resumed from its original clean-source build, with all prefix artifacts rehashed before the remaining modules and complete environment audit. Each B build started with no project build artifacts. Pinned upstream dependency caches were allowed.

One **additional** target implements the smaller uniform almost-everywhere angular slope-image dimension refinement in Section 12 (TeX line 573). Five new proof modules, using the already accepted and rehashed underlying A environment, and two independent Challenge modules were freshly compiled. The complete environment audit and a separate official sandboxed `--challenge-from-export --solution-from-export --paranoid --json` comparison passed all four kernels and both statement comparers. An initial from-export attempt rejected differing compiler-generated auxiliary proof names; a split of the independent Challenge vocabulary corrected this without changing the mathematical target or proof. This supplement is **not** claimed as a separate full dual-cold build. Thus 38 original dual-cold targets and one additional accepted from-export target are distinguished, not 39 dual-cold targets.

The solution environments use only `Quot.sound`, `Classical.choice` and `propext`; no extra user axioms or admitted solution proofs. `Challenge.lean` provides independent statement contracts with intentional placeholders; the solution does not import these contracts. The verification reports under [`verification/`](verification/) contain actual verdict summaries and SHA-256 identifiers of the original retained receipts. Original large exports and path-bearing logs are not distributed. These are local formal verification results, not an assertion of human peer review, Mathlib acceptance or external registration.

## Source organization and replay

Pinned toolchain: Lean `v4.38.0-rc2`; Mathlib `b388042a3844422c2f0c29bb40a8c3c0595befce`.

There are nine independent roots under `groups/` and a supplemental independent root `angular-refinement/`; use one root at a time, not a combined Lean namespace or working directory. Each root retains the exact audited Lean files in its transitive local import closure, its pinned dependency manifest and comparison configuration. The main roots omit unused unbuilt modules, and the supplemental root adds the Lake library declaration for its independent vocabulary. No Lean theorem or proof source was edited to prepare this distribution. The pruning and import closure were checked against the actual A receipts and each retained file's hash. A new full cold replay of this trimmed distribution is not claimed.

To reproduce a group independently from a clean copy, install the pinned toolchain via elan, obtain the pinned Mathlib dependency cache (or compile the dependencies), and in that root run:

```sh
lake exe cache get
lake build
```

For an independent official comparison in a separate source copy with no project build artifacts, run:

```sh
lake exe cache get
lake comparator --paranoid --json
```

Use the normal sandbox; do not disable it. The supplemental root is provided for a repeatable build/comparison with the exact checked source; its historical acceptance was from separately generated official exports rather than a fresh two-cold group. See [`scripts/check_distribution.py`](scripts/check_distribution.py) for the lightweight local integrity and dependency check; it is not a substitute for Lean or Comparator. Full builds are substantial.

## Scope boundary and mathematical background

The paper's unnumbered geometric complex-projective-degree-to-bounded-separating-polynomial implication is a classical mathematical input (Heintz, 1983, Proposition 3; Solymosi and Tao, [arXiv:1103.2926](https://arxiv.org/abs/1103.2926), Lemma 4.2). That implication is not itself formalized end-to-end here. The main numbered conclusions use the actual semialgebraic complexity hypotheses of the published source, rather than an added degree-to-separator assumption. This project does not claim every line of unnumbered prose is formalized.

The earlier same-author [Sharp Cardinality Bounds for Directional Maximal Operators, 2612.07740v1](https://hexagonmath.org/2612.07740v1) includes the full-ambient line special case. Related precursors include Di Plinio–Parissis [algebraic varieties](https://arxiv.org/abs/1807.08255), [algebraic curves](https://arxiv.org/abs/2611.15517v1), [maximal subspace averages](https://arxiv.org/abs/2107.02109), [survey open questions §7.4](https://arxiv.org/html/2610.02483v1#S7.SS4), Kim–Pramanik's [maximal directional Hilbert transform](https://arxiv.org/abs/1909.05454), and Christ–Duoandikoetxea–Rubio de Francia (Duke Math. J. 53 (1986), 189–209). These cover related single-scale, ordinary Hilbert, ambient or restricted cases and are mathematical antecedents, not claimed as newly established here. The prior-art screen did not identify an external result covering the entire stated all-radius arbitrary-carrier and grouped geometry scope; it is not an exhaustive priority determination.

The fixed source PDF SHA-256 is `c760308d75f64f37b5e8d591fb09f62b6a2360e20092748e55b8b1436da67d20`; its accompanying source archive SHA-256 is `9d5ed620a1d9552ef168b4dc311ec33c7c4607d7e16b55cf8f2666969a3d9333`; the original main TeX SHA-256 is `ac31a8045c6231f968f21f4124a95f1c015336cab1c51e456122ebfb34be5b6d`. The source was consulted unchanged. OpenAI AI agents assisted with mathematical proof development, comparison statements and verification; this is the authors' and maintainer's formalization project, not an externally reviewed certificate.
