# Statement alignment for R493

*A sharp density threshold for fractal uncertainty on nonconsecutive porous scales*, Yibo Peng, Haotian Tang and Zhihao Zheng, Hexagon 2612.08029v1. The statements were transcribed from the supplied paper independently of the solution. All names below belong to the namespace `PalomarR493` in `Challenge.lean`.

## Source and scope

The local source is `PTZ-four-Hexagon-20261225/R493/main.tex` with SHA-256 `bc3cf9d1e035f0fafeae6ab3f73b687fd649d85dcf0148aa2becf6b2571f1a80`. Page numbers refer to the accompanying `main.pdf` with SHA-256 `54dc52d55bb31afc869c197ca9a0a773b9307e40f3bb3f5b3a12eb03a99f36b3`.

| Paper | Lean target | Content |
| --- | --- | --- |
| Theorem 1.1, p. 1, lines 97–115 | `theorem_1_1` | `Decay` and `Sharpness`, including equality and the endpoints in the converse |
| Lemma 2.1, p. 2, lines 121–142 | `lemma_2_1` | `Chain` at every admissible offset sequence, frequency set, cell and hole |
| Lemma 3.1, p. 3, lines 162–185 | `lemma_3_1` | `Weighted` with both partial-cell bounds and the all-cell consequence |
| Proposition 4.1, p. 4, lines 202–254 | `proposition_4_1` | `Survival` with the greedy costs, product and exponential majorant |
| Proposition 4.2, p. 5, lines 266–279 | `proposition_4_2` | `Partial` with the mass fraction and its uniform positive-part consequence |
| Lemma 5.1, p. 5, lines 291–312 | `lemma_5_1` | The integer window count, including the ceiling for a short final block |
| Constants shared across Sections 2–4 | `jointConstants` | Auxiliary target fixing a single simultaneous choice and including the cited single-scale estimate as a conclusion |

## Spaces and scales

`Space d` is Euclidean space indexed by `Fin d`. Its norm and balls are Euclidean. `Signal d` uses complex `Lp` at exponent 2 with volume. The expression `𝓕 f` in `BandLimited` uses Mathlib's L² Plancherel isometry, with negative phase and the factor of 2π. The vanishing condition holds almost everywhere off the indicated set. The Schwartz transform in `Sharpness` and `Cutoff` uses closed support (`tsupport`). Mathlib's `SchwartzMap.toLp_fourier_eq` identifies its L² realization with the same transform. `localNorm` takes the square root of the integral of the squared modulus over the set. `NullMeasurableSet` allows Lebesgue measurable physical and frequency sets.

`Good` requires positive N and permits arbitrary subsets of the range from 0 through N−1. The physical diameter is 2^(−i−1) and the frequency diameter is 2^j. Each outer ball has radius half the diameter and each open hole has radius ν times the diameter. `LinePorous` uses every unit vector and every center. Its signed parameter locates the hole center on the prescribed diameter.

`Decay` quantifies the excess η in (0,1] before choosing both positive constants. It then ranges over all a and b in [0,1] with a+b−1 = η, every N, all good data with the two real cardinality bounds and every bandlimited signal. `Sharpness` chooses one positive ratio before N for each pair a+b ≤ 1. Both closed balls, both index sets and a nonzero Schwartz function are witnesses for each N. The boxes, Fourier support, strictly positive denominator and exact equality of the ratio are explicit. The construction of particular radii in Section 6 belongs to the proof.

## Uniform choices and weighted estimates

`Chain` chooses a function J of r and a function m of r and ε after d and ν are fixed. `IsLeast` requires the first positive index for which the radius is at most r. Sequences have domain ℕ and only indices 1 through J enter. Thus each finite sequence admits irrelevant extensions. Integer offsets use signed subtraction. `cthickening 1 S` is the closed unit neighborhood, also correct for an empty S. The estimate uses the sum of the actual terms r_ℓ 2^(u_ℓ).

`Uniform` chooses the function φ ↦ C_φ before ν. The admissible Schwartz cutoffs satisfy the compact support and pointwise lower bound in Section 3. One choice of C, δ, J and m works for every such φ. The extra target `jointConstants` also requires an admissible cutoff to exist, identifies C and δ with parameters of (2.1), and uses exactly the same constants in all four estimates. The individual targets do not assume the analytic input as an axiom. No assertion is made for arbitrary alternative choices of single-scale constants.

`cell` uses the half-open unit cube in each coordinate. The index set G may be empty, infinite or the entire lattice. Only centers on G are constrained. `mass F t f D` integrates the squared modulus divided by 1 + dist(x,F)/t on D. F is nonempty and need not be closed. In Section 3, t = 1. The second bound squares the positive part after subtraction. The all-cell implication sets ε = 1/(2C_φ).

## Matching and counting

`matched` filters A by existence of a full feasible chain from B. `Greedy` requires the least eligible B-index at each step. The selection is made before f and may reuse indices at different physical scales. `Survival` takes r = ν/4 and ε = 1/(2C_φ), imposes no density condition and allows the empty product.

`Partial` requires nonempty X and nonzero f. It allows any integer i with t = 2^(−i) and any matching chain. It does not require i in A. The selected physical holes have radius νt/2 inside balls of radius t/4 centered at tk. The numerator integrates over the image of the selected cell union under dilation by t. The denominator is the total weighted mass of the same input. The last clause quantifies every positive θ₀ satisfying both inequalities of Proposition 4.2.

`windowCount` intersects the actual B with the integer interval (i,i+L]. Lemma 5.1 holds for any positive integers J, m and L with K = Jm. Its right-hand side in the paper is computed in ℤ, with the ceiling of the real quotient N/L. The lemma imposes no analytic assumptions.

## Local check

The 278-line, 13,580-byte challenge has SHA-256 `5863010da8d6e8882617c2f68089277471399e3166c080ce3a47c193e17949ec`. Lean 4.38.0-rc2 (commit `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`) checked this file with Mathlib commit `b388042a3844422c2f0c29bb40a8c3c0595befce` and Lake manifest SHA-256 `94f5e18e1c4ff2c47d6c4dcbb0e792e205575a56f7f947e5df0082da3b673604`. The command `lake env lean <absolute path to Challenge.lean>` from the cached Mathlib checkout with `LEAN_NUM_THREADS=1` exited successfully. The only diagnostics were the seven expected warnings for the target proof placeholders. This check establishes elaboration of the statements. Solution proofs, axiom audits, Comparator and kernel replay lie outside this independent transcription.
