# Third-party proof sources (attribution and license)

The density Hales–Jewett theorem is a cited prerequisite of the manuscript
(Polymath1 Theorem 1.4; Furstenberg–Katznelson). This project independently
ports **the actual Lean proof** by Jan Hubička, Matěj Konečný and Stevo
Todorčević, accompanying *A proof of the density Hales–Jewett theorem*,
arXiv:2612.40705, from
https://github.com/janhubicka/lean-density-hales-jewett/tree/a7d4063edf08a38c14c5c45460ce25e446874b4b
(license Apache-2.0). 16 dependency modules are copied into
`DensityHalesJewett/` and adapted to the current pinned Mathlib and public
module headers. Original source archive SHA-256
e820e5cbaeaa8c84829a5f910f0de142d9c0c0e06589de7cac5ac994f111abb5.
The actual theorem must pass independent kernel verification in the current
pin. Neither the cited theorem nor the authors' checked status is taken as
an axiom. No claim of new mathematical priority or authorship of the ported
proof is made. Its LICENSE is retained.

The other cited prerequisite is Braverman–Minzer, *Parallel Repetition for
k-Player XOR Games*, arXiv:2610.30455v1, Lemma 3.5. The actual Lean proof
of ordered-contradiction tensor decay by Samuel Schlesinger and contributors
is reused from the Apache-2.0 CslibFrontier source at
https://github.com/cslib-community/cslib-frontier/tree/bdf043a145ea030aae3e4a2908dd2466e9087d64
and Cslib source at
https://github.com/leanprover/cslib/tree/b4c4db6e49352b4aafc625fd2a1e793002aca4dd.
The selected closure retains the genuine complete generalized XOR game core,
free-group ordered contradiction, reading-sequence descent, gluing inequality
and support restriction. The original full Basic and ParallelRepetition
files remain pinned in the source lock. Unrelated canonical two-player/quantum
compatibility declarations are omitted rather than porting an unused library.
The selected Lemma 3.5 proof itself is copied unchanged. The port is checked
under the project's own pinned Mathlib and ordinary Lean axioms. Source
authors are credited, with no new claim to their proof.
