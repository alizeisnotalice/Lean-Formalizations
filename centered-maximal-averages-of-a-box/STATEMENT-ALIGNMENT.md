# Centered Maximal Averages of a Box

[Hexagon 2612.07597v1](https://hexagonmath.org/2612.07597v1) by Yibo Peng, Haotian Tang and Zhihao Zheng. The declarations in `Challenge.lean` use the namespace `PTZ.R363`.

The input is the indicator of one closed axis-parallel box Q with positive half-widths sᵢ, centered at zero by translation. Every point uses the same chain of positive, nondecreasing, locally absolutely continuous radii rᵢ(ℓ). At least one radius tends to infinity as ℓ → +∞, which forces positive dimension. The supremum runs over all real ℓ. Independent choices of the radii at each point are outside the result.

| PDF | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1, p. 1 | `theorem_1_1_upper` | For each λ > 0, λ times the volume of the strict superlevel M > λ is at most the volume of Q. |
| Theorem 1.1, p. 1 | `theorem_1_1_sharp` | If every radius tends to zero as ℓ → −∞, the supremum over positive λ equals the volume of Q. |
| Cube consequence, p. 1 | `cube_case` | The sharp equality holds for rᵢ(ℓ) = exp(ℓ) in every positive dimension. Anisotropic exponential dilations are instances of the general theorem. |
| (2.1), p. 2 | `fixed_time_law` | For every ℓ, active set J and Borel loss event, the joint law multiplies the Bernoulli probability of J by the law of the shift plus independent rate-two exponentials indexed by J. |
| Lemma 3.1, pp. 2–3 | `lemma_3_1_probability`, `lemma_3_1_occupation` | At each ℓ the density Aℓ/vol(Q) gives a probability with zero mass at infinite loss. For every nonnegative Borel g, the integral over ℓ of the expected Vℓ g(Tℓ) is at most the integral of g on [0,∞), with equality for shrinking chains. Both sides allow infinity. |
| (4.1), p. 4 | `loss_derivative` | For each fixed x, at almost every ℓ with positive overlap, the loss is differentiable in ℓ and its derivative is at most Vℓ. |

The independent slope indicators Bᵢ use strict slope tests and probabilities min(sᵢ,rᵢ)/max(sᵢ,rᵢ). The shift sums the positive parts of log(rᵢ/sᵢ). With aᵢ = (log rᵢ)′, taken as zero where undefined, each speed term is aᵢBᵢ/2 for rᵢ < sᵢ and aᵢ(1−Bᵢ/2) otherwise. At zero overlap the loss is +∞ and its test value is zero. Any Borel extension of g to negative arguments gives the same integrals.

## Source checksums

- PDF SHA-256 `1523f4f7130e9a4740662e83778413a7e705a45832f4593f5dcfafcea9124a5a`
- TeX SHA-256 `fb0a14c72059e92befb08c2a01b32f2979b3e6af14cef9f256b06c364b024bf6`
