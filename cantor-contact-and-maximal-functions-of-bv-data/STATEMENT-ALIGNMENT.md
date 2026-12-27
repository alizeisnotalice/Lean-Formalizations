# Cantor Contact and Maximal Functions of BV Data

[Hexagon 2612.07292v2](https://hexagonmath.org/2612.07292v2) · §1, p. 1 · Namespace `PTZ.R136`

Both targets use real global BV data, g = |u| and U = Mαu. At each radius s > 0 the centers satisfy ‖z−x‖ ≤ αs.

- **Theorem 1.1** — `theorem_1_1` fixes d ≥ 1 and α > 0, then one c(d,α) > 0 for all inputs. The limsup of $(A_s g(x)-\widetilde g(x))/(s^{1-d}|Dg|(B(x,4s)))$ along s = 2⁻ᵏ is at least c a.e. for the diffuse variation of g. The target also records approximate convergence and positive denominators there. Strict detachment U > g∨ holds a.e. for the Cantor variation of **u**.
- **Theorem 1.2** — `theorem_1_2` gives $D^s U = \nu_g (g^\vee-U)_+\,\mathcal H^{d-1}\!\lfloor J_g$ for every d ≥ 2, α > 0 and input. The normal points toward the higher trace. A single C(d,α) > 0 gives local W¹,¹ regularity and ‖∇U‖₁ ≤ C(d,α)|Du|(ℝᵈ) for all inputs exactly when α ≥ 1.

The derivative identities use compactly supported smooth tests. A null carrier with absolutely continuous complement selects the singular part. Removing jumps gives the Cantor part. The jump identity holds on all Borel sets, with the diameter-based Hausdorff measure scaled by the unit k-ball volume divided by 2ᵏ for k = d−1. Finiteness of U is asserted a.e. for volume and on the jump surface. The BV estimate cited after Theorem 1.2 is neither an added hypothesis nor a separate target.

This map describes the statements only. The proofs in `Challenge.lean` are left open for comparison.

- PDF SHA-256 `5317b5d5c507d9f48efb4c9cf4bde56f83e665a8b98cd5afc2d451e68be4b7ea`
- `Challenge.lean` SHA-256 `b621b7170f90cbb58642ef8603db578b02d3a82a0c9636180419988047dc1bb8`
