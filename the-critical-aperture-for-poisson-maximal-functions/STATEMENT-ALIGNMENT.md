# The Critical Aperture for Poisson Maximal Functions

[Hexagon 2612.07291v2](https://hexagonmath.org/2612.07291v2) · Namespace `PTZ.R263`

Fix 1 < p < ∞. Dimensions are positive integers and apertures are finite and nonnegative. The norm takes all nonzero complex Lᵖ inputs. The kernel includes $\Gamma((d+1)/2)/\pi^{(d+1)/2}$, and the cone uses all t > 0 and ‖y−x‖ ≤ αt, including α = 0. The suprema allow infinity.

## Theorem 1.1, p. 1

- `theorem_1_1_sequence` equates a finite supremum of the norms with an eventual bound $\alpha_d \le b$ for some b < √(p−1). This expresses strict limsup separation, allows finite exceptions and ignores the zeroth entry.
- `theorem_1_1_transition` gives a lower bound c T^(1/(2p)) for T ≥ T₀. Both c > 0 and T₀ ≥ 1 depend only on p. On either side, T is the minimum of √d and the reciprocal absolute gap between α² and p−1. At equality T = √d.
- `theorem_1_1_supercritical` gives exp(c d) as a lower bound for all sufficiently large d, with c > 0 depending on p and the fixed α satisfying α² > p−1.

## Consequences and explicit estimate

On p. 1, `fixed_aperture` gives the exact criterion α² < p−1 and `critical_growth` gives the lower bound c(p) d^(1/(4p)) at equality for sufficiently large d.

In §2, pp. 2–3, `subcritical_upper` takes 1+α² < a < p, a′ = a/(a−1), b = p/a and any c > 0 with D = a′−(a′−1)c²−a′(a′−1)α² > 0. For every 0 ≤ α′ ≤ α and every dimension the bound is

$$
\|N_{\alpha'} f\|_p \le
\left(\frac{c^{1-a'}}{\sqrt D}\right)^{1/a'}
\left(\frac{2b}{b-1}\right)^{1/a}\|f\|_p.
$$

The older conditional `R263/Main.lean` setup is not used in this migration: it assumed abstract upper and lower analytic estimates as structure fields. The actual unconditional `R263/ActualMain.lean`, `R263/PaperTheorem.lean`, and the independent `Solution.lean` replace it for the entire original numbered scope. No comparison or audited declaration depends on that historical model. The accepted earlier source README expressly excludes those superseded conditional statements. Its source SHA-256 was `64d432f0e3faf340a1b4fa66fb7b58bdd7880cb114f2002684718fdcf887ee75`; the archived port snapshot SHA-256 is `5c96c8b30a105f5942d12a9b7e59a5c8766052c1e0e07790702783b06b147ee1`. Every named original audit declaration is retained.

This map describes the statements only. The proofs in `Challenge.lean` are left open for comparison.

- PDF SHA-256 `8d5e30842afa7106e5fc5bcaad57256b892dbeb4b837cf08f0b1f79abab76051`
- `Challenge.lean` SHA-256 `1c5e68db51fa297682a04ae69df16c3f1aa0a0bd5496e888bd88eab52fc4ddc2`
