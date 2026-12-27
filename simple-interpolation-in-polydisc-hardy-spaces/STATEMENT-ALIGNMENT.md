# Simple interpolation in polydisc Hardy spaces

[Hexagon 2612.08010v1](https://hexagonmath.org/2612.08010v1) · [PDF](https://hexagonmath.org/pdf/2612.08010v1) · Namespace `PTZ.R466`

- Public PDF SHA-256 `dbd41a0972cec89cf1b9e22c5051c96e29a187d11fdd6a2b9dd5c366c56c5517`
- Source TeX SHA-256 `01b24533878fb6bd2400fe1bf20a907e5c9b54445ab5aa02b421b6c42ac9e223`
- Submission preview SHA-256 `32e293225a0ef1f4f8d0920f484742bf2682c215b2c7402372ebc7964666d5e2` (the public PDF adds the v1 identifier on page 1)

Nodes are finite or countably many distinct points of the d-polydisc, d ≥ 1. All exponents are finite. The Hardy weight a is the product of 1−|zⱼ|². Simple interpolation prescribes every ℓᵖ datum for the trace weighted by a^(1/p). Universality also bounds the trace on the whole space.

| Paper | Lean target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `theorem_1_1` | For p > 2, simple interpolation implies the tent estimate for all open sets, analytic embeddings for s > 0, separately harmonic embeddings for s > 1 and universality at p. At fixed interpolation cost the constants are uniform over sequences. Only the harmonic constant varies with s. |
| Lemma 2.1, p. 2 | `lemma_2_1` | For p > 1 one C > 0 controls interpolation and gives the reciprocal lower synthesis bound for q = p/(p−1), every finite set and arbitrary complex coefficients of the weighted Szegő kernels. |
| Lemma 3.1, p. 3 | `lemma_3_1` | On any measure space, positive weights, complex measurable functions, 1 < q < 2, independent uniform signs and the three size and tail bounds give packing constant M₀/(η−δ) when δ < η = (c A₀^(−q/2))^(1/(1−q/2)). |
| Proposition 5.1, p. 6 | `proposition_5_1` | For p > 2, either a fixed positive fraction or a fixed positive moment bound for sign costs, uniformly over finite nonempty sets, suffices for packing and both embeddings. Surjectivity is outside this conclusion. |
| Remark 5.2, p. 7 | `remark_5_2`, `remark_5_2_threshold` | The power reduction applies to any sequence with the stated properties of the cited example. For every d ≥ 2 and finite p > 0, simple interpolation implies universality for all sequences exactly when p > 2. This threshold statement has no counterexample hypothesis. |
| Proposition 6.1, p. 7 | `proposition_6_1` | For p > 2, simple Bergman interpolation with normalized product area and weight a² implies analytic embeddings for all s > 0 and universality at p. |

The torus uses probability Haar measure. Only full-circle tents contain zero. In Theorem 1.1 the analytic bound is independent of s. In Proposition 6.1 each s > 0 has an embedding bound. Lemma 3.1 allows arbitrary index types and receiving sets, with nonnegative real estimate constants. No bounded linear choice of interpolants is asserted.

Remark 5.2 credits the bidisc construction to N. Chalmoukis and A. Dayan, [*Simply interpolating and Carleson sequences for Hardy spaces in the polydisc*](https://doi.org/10.1007/s12220-025-02155-5), Theorem 1.1, as cited in the manuscript. The threshold requires an unconditional witness. The new development constructs the actual countable symmetric compressed bidisc quilt and proves failure of the Hardy embedding at every p > 0 by actual globally holomorphic polynomial tests (no abstract counterexample premise). The positive interpolation receiver for [1,2] uses finite high-power Szegő synthesis in the actual Hardy Banach realization, together with the verified bilateral normalized evaluation-row estimates and a bounded inverse. The integer-power reduction and adjoining zero coordinates then yield the original full threshold. This is a formalization of the credited construction, with no separate priority claim. The integrated Solution has passed the local development compiler and direct axiom queries for all seven comparison declarations and the actual CD witness. Complete direct and independent cold Comparison verification remains pending.
