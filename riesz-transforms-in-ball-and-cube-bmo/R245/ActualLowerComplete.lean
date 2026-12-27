module

public import Mathlib

/-! ## R245.Subcaloric -/

@[expose] public section

/-!
# R245: Subcaloric Energy, Critical Aperture, and Maximal Step

This module formalizes Sections 2, 3, and 4 of *Aperture Thresholds for Gaussian Heat Square
Functions* (Peng, Tang, Zheng):
- The critical aperture `lambdaStar p = (p - 1) / (2 - p)` and energy coefficient
  `eta p lam = p * ((p - 1) - lam * (2 - p))`.
- Equivalence of `0 < eta p lam`, `1 + lam / (1 + lam) < p`, and `lam < lambdaStar p`
  for `1 < p < 2` and `lam ≥ 0`.
- The subcaloric differential inequality Eq. (5).
- The concavity inequality `(x + eps)^q - eps^q ≤ x^q` for `0 < q ≤ 1`.
- The reversible Doob `L^r` maximal step (Section 3).
- Pointwise supremum extraction and Hölder combination yielding the explicit constant
  `(r / (r - 1)) ^ ((1 - q) / p₀) * eta^(-1/2)` (Section 4).
-/

namespace R245

open Real

/-- Critical aperture `λ_*(p) = (p - 1) / (2 - p)` (Eq. (2)). -/
noncomputable def lambdaStar (p : ℝ) : ℝ := (p - 1) / (2 - p)

/-- Energy coefficient `η(p, λ) = p[(p - 1) - λ(2 - p)]` (Eq. (5)). -/
def eta (p lam : ℝ) : ℝ := p * ((p - 1) - lam * (2 - p))

lemma lambdaStar_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) : 0 < lambdaStar p := by
  unfold lambdaStar
  exact div_pos (by linarith) (by linarith)

/-- `η(p, λ) > 0 ↔ λ < λ_*(p)` for `1 < p < 2`. -/
lemma eta_pos_iff {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < eta p lam ↔ lam < lambdaStar p := by
  unfold eta lambdaStar
  have hp : 0 < p := by linarith
  have h2p : 0 < 2 - p := by linarith
  rw [mul_pos_iff_of_pos_left hp, sub_pos, lt_div_iff₀ h2p]

/-- The hypercontractivity threshold `1 + λ/(1+λ) < p` holds iff `λ < λ_*(p)`
for `1 < p < 2` and `λ ≥ 0`. -/
lemma hypercontractivity_threshold_iff {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam) :
    1 + lam / (1 + lam) < p ↔ lam < lambdaStar p := by
  unfold lambdaStar
  have h1lam : 0 < 1 + lam := by linarith
  have h2p : 0 < 2 - p := by linarith
  constructor
  · intro h
    have h1 : lam / (1 + lam) < p - 1 := by linarith
    have h2 : lam < (p - 1) * (1 + lam) := (div_lt_iff₀ h1lam).mp h1
    rw [lt_div_iff₀ h2p]
    linarith
  · intro h
    have h1 : lam * (2 - p) < p - 1 := (lt_div_iff₀ h2p).mp h
    have h2 : lam < (p - 1) * (1 + lam) := by linarith
    have h3 : lam / (1 + lam) < p - 1 := (div_lt_iff₀ h1lam).mpr h2
    linarith

/-- Subcaloric differential inequality Eq. (5):
for `1 < p < 2`, `q = p / 2`, `A = 1 + lam`, `F_eps > 0`, `Q ≥ 0`, and
`gradF_sq ≤ 4 * F_eps * Q`:
`η(p, λ) * F_eps^(q - 1) * Q ≤ 2q F_eps^(q - 1) Q + A q (q - 1) F_eps^(q - 2) gradF_sq`. -/
theorem subcaloric_ineq {p lam F_eps Q gradF_sq : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam)
    (hF : 0 < F_eps) (hQ : 0 ≤ Q) (hgrad : gradF_sq ≤ 4 * F_eps * Q) :
    let q := p / 2
    let A := 1 + lam
    eta p lam * F_eps ^ (q - 1) * Q ≤
      2 * q * F_eps ^ (q - 1) * Q + A * q * (q - 1) * F_eps ^ (q - 2) * gradF_sq := by
  intro q A
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hcoeff_neg : A * q * (q - 1) * F_eps ^ (q - 2) ≤ 0 := by
    have h1 : 0 < A * q := mul_pos hA_pos hq_pos
    have h2 : q - 1 < 0 := by linarith
    have h3 : A * q * (q - 1) < 0 := mul_neg_of_pos_of_neg h1 h2
    have h4 : 0 < F_eps ^ (q - 2) := rpow_pos_of_pos hF (q - 2)
    exact le_of_lt (mul_neg_of_neg_of_pos h3 h4)
  have hmul :
      A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q) ≤
        A * q * (q - 1) * F_eps ^ (q - 2) * gradF_sq :=
    mul_le_mul_of_nonpos_left hgrad hcoeff_neg
  have hpow : F_eps ^ (q - 2) * F_eps = F_eps ^ (q - 1) := by
    calc F_eps ^ (q - 2) * F_eps
        = F_eps ^ (q - 2) * F_eps ^ (1 : ℝ) := by rw [rpow_one]
      _ = F_eps ^ ((q - 2) + 1) := (rpow_add hF (q - 2) 1).symm
      _ = F_eps ^ (q - 1) := by ring_nf
  have hsimp :
      A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q) =
        4 * A * q * (q - 1) * F_eps ^ (q - 1) * Q := by
    calc A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q)
        = 4 * A * q * (q - 1) * (F_eps ^ (q - 2) * F_eps) * Q := by ring
      _ = 4 * A * q * (q - 1) * F_eps ^ (q - 1) * Q := by rw [hpow]
  have hcoeff : eta p lam = 2 * q + 4 * A * q * (q - 1) := by
    dsimp only [eta, q, A]
    ring
  have hlhs :
      eta p lam * F_eps ^ (q - 1) * Q =
        2 * q * F_eps ^ (q - 1) * Q + A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q) := by
    rw [hsimp, hcoeff]
    ring
  linarith

/-- Concavity inequality `(x + ε)^q - ε^q ≤ x^q` for `x ≥ 0`, `ε ≥ 0`, `0 < q ≤ 1`. -/
theorem concavity_rpow_sub {x eps q : ℝ}
    (hx : 0 ≤ x) (heps : 0 ≤ eps) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (x + eps) ^ q - eps ^ q ≤ x ^ q := by
  have h := Real.rpow_add_le_add_rpow hx heps (le_of_lt hq0) hq1
  linarith

/-- Reversible Doob `L^r` maximal step (Section 3):
From `0 ≤ M`, `0 ≤ g`, `1 < r`, and `M^r ≤ (r / (r - 1)) * g * M^(r - 1)`,
deduce `M ≤ (r / (r - 1)) * g`. -/
theorem doob_maximal_step {M g r : ℝ}
    (hM : 0 ≤ M) (hg : 0 ≤ g) (hr : 1 < r)
    (hlayer : M ^ r ≤ (r / (r - 1)) * g * M ^ (r - 1)) :
    M ≤ (r / (r - 1)) * g := by
  rcases hM.eq_or_lt with rfl | hMpos
  · exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hg
  · have hpow_pos : 0 < M ^ (r - 1) := rpow_pos_of_pos hMpos (r - 1)
    have hsplit : M ^ r = M * M ^ (r - 1) := by
      calc M ^ r
          = M ^ (1 + (r - 1)) := by ring_nf
        _ = M ^ (1 : ℝ) * M ^ (r - 1) := rpow_add hMpos 1 (r - 1)
        _ = M * M ^ (r - 1) := by rw [rpow_one]
    rw [hsplit] at hlayer
    exact le_of_mul_le_mul_right hlayer hpow_pos

/-- Exact layer integral formula used in the Doob `L^r` maximal inequality:
`∫ t in (0)..M, r * t ^ (r - 2) = (r / (r - 1)) * M ^ (r - 1)` for `r > 1`, `M ≥ 0`. -/
lemma doob_layer_integral {M r : ℝ} (hM : 0 ≤ M) (hr : 1 < r) :
    ∫ t in (0 : ℝ)..M, r * t ^ (r - 2) = (r / (r - 1)) * M ^ (r - 1) := by
  have hr2 : -1 < r - 2 := by linarith
  have h1 : (r - 2) + 1 = r - 1 := by ring
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr2)]
  rw [h1, Real.zero_rpow (by linarith)]
  ring

/-- Pointwise supremum extraction step (Section 4):
Given `F^* ≥ 0`, `q ∈ (0, 1)`, and `S_sq = I_Q ≤ (F^*)^{1-q} * I_FQ`, raising to the
`q`-th power gives `S_sq ^ q ≤ (F^*) ^ (q * (1 - q)) * I_FQ ^ q`. -/
theorem pointwise_sup_extraction {Fstar I_Q I_FQ q : ℝ}
    (hFstar : 0 ≤ Fstar) (hIQ : 0 ≤ I_Q) (hIFQ : 0 ≤ I_FQ)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hle : I_Q ≤ Fstar ^ (1 - q) * I_FQ) :
    I_Q ^ q ≤ Fstar ^ (q * (1 - q)) * I_FQ ^ q := by
  calc I_Q ^ q
      ≤ (Fstar ^ (1 - q) * I_FQ) ^ q := rpow_le_rpow hIQ hle (le_of_lt hq0)
    _ = (Fstar ^ (1 - q)) ^ q * I_FQ ^ q :=
        mul_rpow (rpow_nonneg hFstar (1 - q)) hIFQ
    _ = Fstar ^ ((1 - q) * q) * I_FQ ^ q := by rw [← rpow_mul hFstar]
    _ = Fstar ^ (q * (1 - q)) * I_FQ ^ q := by ring_nf

/-- Explicit upper bound constant assembly (Section 4):
From `∫ (F^*)^q ≤ (r/(r-1))^r ‖f‖_p^p`, `∫∫ F^{q-1} Q ≤ η^{-1} ‖f‖_p^p`, and
`‖S_λ f‖_p^p ≤ (∫ (F^*)^q)^{1-q} (∫∫ F^{q-1} Q)^q`, derive
`‖S_λ f‖_p ≤ (r / (r - 1))^((1 - q) / p₀) * η^(-1/2) * ‖f‖_p`. -/
theorem upper_bound_constant {p p0 lam normS normF FstarQ energy : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam)
    (hp0_lo : 1 + lam / (1 + lam) < p0) (hp0_hi : p0 < p)
    (hnormS : 0 ≤ normS) (hnormF : 0 ≤ normF)
    (hFstarQ : 0 ≤ FstarQ) (henergy : 0 ≤ energy)
    (hmax : FstarQ ≤ ((p / p0) / (p / p0 - 1)) ^ (p / p0) * normF ^ p)
    (hsub : energy ≤ (eta p lam)⁻¹ * normF ^ p)
    (hholder : normS ^ p ≤ FstarQ ^ (1 - p / 2) * energy ^ (p / 2)) :
    let r := p / p0
    let q := p / 2
    normS ≤ (r / (r - 1)) ^ ((1 - q) / p0) * (eta p lam) ^ (-(1 / 2 : ℝ)) * normF := by
  intro r q
  have hp_pos : 0 < p := by linarith
  have hp0_pos : 0 < p0 := by
    have : 0 ≤ lam / (1 + lam) := div_nonneg hlam (by linarith)
    linarith
  have hr_gt1 : 1 < r := (one_lt_div hp0_pos).mpr hp0_hi
  have hrc_pos : 0 < r / (r - 1) := div_pos (by linarith) (by linarith)
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have hlam_lt : lam < lambdaStar p :=
    (hypercontractivity_threshold_iff hp1 hp2 hlam).mp (lt_trans hp0_lo hp0_hi)
  have heta_pos : 0 < eta p lam := (eta_pos_iff hp1 hp2).mpr hlam_lt
  have hFp_nonneg : 0 ≤ normF ^ p := rpow_nonneg hnormF p
  have hstep1 : FstarQ ^ (1 - q) ≤ ((r / (r - 1)) ^ r * normF ^ p) ^ (1 - q) :=
    rpow_le_rpow hFstarQ hmax (le_of_lt h1q_pos)
  have hstep2 : energy ^ q ≤ ((eta p lam)⁻¹ * normF ^ p) ^ q :=
    rpow_le_rpow henergy hsub (le_of_lt hq_pos)
  have hprod :
      normS ^ p ≤
        (r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p := by
    calc normS ^ p
        ≤ FstarQ ^ (1 - q) * energy ^ q := hholder
      _ ≤ ((r / (r - 1)) ^ r * normF ^ p) ^ (1 - q) * ((eta p lam)⁻¹ * normF ^ p) ^ q :=
          mul_le_mul hstep1 hstep2 (rpow_nonneg henergy q)
            (rpow_nonneg (mul_nonneg (rpow_nonneg (le_of_lt hrc_pos) r) hFp_nonneg) (1 - q))
      _ = ((r / (r - 1)) ^ r) ^ (1 - q) * (normF ^ p) ^ (1 - q) *
            (((eta p lam)⁻¹) ^ q * (normF ^ p) ^ q) := by
          rw [mul_rpow (rpow_nonneg (le_of_lt hrc_pos) r) hFp_nonneg,
              mul_rpow (inv_nonneg.mpr (le_of_lt heta_pos)) hFp_nonneg]
      _ = (r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) *
            ((normF ^ p) ^ (1 - q) * (normF ^ p) ^ q) := by
          rw [← rpow_mul (le_of_lt hrc_pos), inv_rpow (le_of_lt heta_pos),
              ← rpow_neg (le_of_lt heta_pos)]
          ring
      _ = (r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p := by
          have hadd : (normF ^ p) ^ (1 - q) * (normF ^ p) ^ q = normF ^ p := by
            rcases hFp_nonneg.eq_or_lt with h0 | hpos
            · rw [← h0, zero_rpow (by linarith), zero_mul]
            · rw [← rpow_add hpos, show (1 - q) + q = 1 by ring, rpow_one]
          rw [hadd]
  have hpow_inv : (normS ^ p) ^ (1 / p) ≤
      ((r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p) ^ (1 / p) :=
    rpow_le_rpow (rpow_nonneg hnormS p) hprod (by positivity)
  have hlhs : (normS ^ p) ^ (1 / p) = normS := by
    rw [← rpow_mul hnormS, mul_one_div_cancel (ne_of_gt hp_pos), rpow_one]
  have hrhs :
      ((r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p) ^ (1 / p) =
        (r / (r - 1)) ^ ((1 - q) / p0) * (eta p lam) ^ (-(1 / 2 : ℝ)) * normF := by
    rw [mul_rpow (mul_nonneg (rpow_nonneg (le_of_lt hrc_pos) (r * (1 - q)))
          (rpow_nonneg (le_of_lt heta_pos) (-q))) hFp_nonneg,
        mul_rpow (rpow_nonneg (le_of_lt hrc_pos) (r * (1 - q)))
          (rpow_nonneg (le_of_lt heta_pos) (-q)),
        ← rpow_mul (le_of_lt hrc_pos),
        ← rpow_mul (le_of_lt heta_pos),
        ← rpow_mul hnormF]
    have hexp1 : r * (1 - q) * (1 / p) = (1 - q) / p0 := by
      dsimp [r]
      field_simp [ne_of_gt hp_pos, ne_of_gt hp0_pos]
    have hexp2 : -q * (1 / p) = -(1 / 2 : ℝ) := by
      dsimp [q]
      field_simp [ne_of_gt hp_pos]
    have hexp3 : p * (1 / p) = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    rw [hexp1, hexp2, hexp3, rpow_one]
  rw [hlhs, hrhs] at hpow_inv
  exact hpow_inv

end R245

end

/-! ## R245.GaussianLower -/

@[expose] public section

/-!
# R245: Gaussian Lower Bounds (Section 5)

This module formalizes Section 5 of *Aperture Thresholds for Gaussian Heat Square Functions*
(Peng, Tang, Zheng):
- The exact exponent `E(d, p, λ, t, R) = -(d/2)(log(1 + 2t) + log(1 + ct)) + R(1 - 1/(1 + ct))`
  where `c = 2 + 4λ`.
- Exact first and second derivatives `E'(t, R)` and `E''(t, R)`.
- At the critical aperture `λ = λ_*(p)`:
  - `c = 2p / (2 - p)` and `c * (1/p - 1/2) = 1`.
  - Uniform lower bound `E(t, R) ≥ -C_p` on the Gaussian shell `|R - d/p| ≤ (4/p)√d`
    and `0 ≤ t ≤ d^{-1/2}`.
  - Integral lower bound `∫₀^{d^{-1/2}} exp(E(t, R)) * (R / v^2) dt ≥ c_p √d`.
  - Resulting ratio bound `‖S_{λ_*} f_d‖_p / ‖f_d‖_p ≥ c'_p d^{1/4}`.
- In the supercritical case `λ > λ_*(p)`:
  - `E(t, R) = d L(t) + (R - d/p)(1 - 1/v)` with `L(0) = 0` and `L'(0) = c(1/p - 1/2) - 1 > 0`.
  - Existence of `0 < t₀ < t₁` and `α > 0` with `L(t) ≥ α` on `[t₀, t₁]`.
  - Exponential lower bound `∫_{t₀}^{t₁} exp(E(t, R)) * (R / v^2) dt ≥ c_{p,λ} exp(c'_{p,λ} d)`
    for all sufficiently large `d`.
-/

namespace R245

open Real Set MeasureTheory Filter Topology

/-- Auxiliary parameter `c(λ) = 2 + 4λ`. -/
def cParam (lam : ℝ) : ℝ := 2 + 4 * lam

/-- Exponent `E(d, p, λ, t, R)` in Eq. (7). -/
noncomputable def exponent (d p lam t R : ℝ) : ℝ :=
  -(d / 2) * (Real.log (1 + 2 * t) + Real.log (1 + cParam lam * t)) +
    R * (1 - 1 / (1 + cParam lam * t))

/-- First derivative `E'(d, λ, t, R)` with respect to `t`. -/
noncomputable def exponentDeriv (d lam t R : ℝ) : ℝ :=
  -(d / 2) * (2 / (1 + 2 * t) + cParam lam / (1 + cParam lam * t)) +
    R * cParam lam / (1 + cParam lam * t) ^ 2

/-- Second derivative `E''(d, λ, t, R)` with respect to `t`. -/
noncomputable def exponentDeriv2 (d lam t R : ℝ) : ℝ :=
  (d / 2) * (4 / (1 + 2 * t) ^ 2 + (cParam lam) ^ 2 / (1 + cParam lam * t) ^ 2) -
    2 * (cParam lam) ^ 2 * R / (1 + cParam lam * t) ^ 3

/-- Leading normalized function `L(p, λ, t)` in the supercritical decomposition. -/
noncomputable def L_func (p lam t : ℝ) : ℝ :=
  -(1 / 2) * (Real.log (1 + 2 * t) + Real.log (1 + cParam lam * t)) +
    (1 / p) * (1 - 1 / (1 + cParam lam * t))

lemma cParam_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < cParam lam := by
  unfold cParam; linarith

/-- At equality `λ = λ_*(p)`, `c = 2p / (2 - p)`. -/
lemma critical_c {p : ℝ} (hp2 : p < 2) :
    cParam (lambdaStar p) = 2 * p / (2 - p) := by
  unfold cParam lambdaStar
  have h2p : 2 - p ≠ 0 := by linarith
  field_simp [h2p] <;> ring

/-- At equality `λ = λ_*(p)`, `c * (1/p - 1/2) = 1`. -/
lemma critical_c_identity {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    cParam (lambdaStar p) * (1 / p - 1 / 2) = 1 := by
  rw [critical_c hp2]
  have hp : p ≠ 0 := by linarith
  have h2p : 2 - p ≠ 0 := by linarith
  field_simp [hp, h2p] <;> ring

lemma exponent_zero (d p lam R : ℝ) : exponent d p lam 0 R = 0 := by
  simp [exponent, cParam]

/-- Exact derivative of `t ↦ exponent d p lam t R` whenever `1 + 2t > 0` and `1 + ct > 0`. -/
lemma hasDerivAt_exponent {d p lam t R : ℝ}
    (hu : 0 < 1 + 2 * t) (hv : 0 < 1 + cParam lam * t) :
    HasDerivAt (fun s => exponent d p lam s R) (exponentDeriv d lam t R) t := by
  unfold exponent exponentDeriv
  have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul 2).const_add 1)
  have h2 : HasDerivAt (fun s => 1 + cParam lam * s) (cParam lam) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (cParam lam)).const_add 1)
  have hlog1 : HasDerivAt (fun s => Real.log (1 + 2 * s)) (2 / (1 + 2 * t)) t := by
    simpa [div_eq_mul_inv] using h1.log (ne_of_gt hu)
  have hlog2 : HasDerivAt (fun s => Real.log (1 + cParam lam * s)) (cParam lam / (1 + cParam lam * t)) t := by
    simpa [div_eq_mul_inv] using h2.log (ne_of_gt hv)
  have hinv : HasDerivAt (fun s => 1 / (1 + cParam lam * s))
      (-(cParam lam) / (1 + cParam lam * t) ^ 2) t := by
    have h := h2.fun_inv (ne_of_gt hv)
    simpa only [one_div] using! h
  have hterm1 := (hlog1.fun_add hlog2).const_mul (-(d / 2))
  have hterm2 := ((hasDerivAt_const t (1 : ℝ)).fun_sub hinv).const_mul R
  convert! hterm1.fun_add hterm2 using 1
  ring

/-- At `λ = λ_*(p)`, `E'(0, R) = c * (R - d / p)`. -/
lemma hasDerivAt_exponent_zero_crit {d p R : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    HasDerivAt (fun s => exponent d p (lambdaStar p) s R)
      (cParam (lambdaStar p) * (R - d / p)) 0 := by
  have h := hasDerivAt_exponent (d := d) (p := p) (lam := lambdaStar p) (t := 0) (R := R)
    (by norm_num) (by norm_num)
  have heq : exponentDeriv d (lambdaStar p) 0 R = cParam (lambdaStar p) * (R - d / p) := by
    unfold exponentDeriv
    have hcid := critical_c_identity hp1 hp2
    have hp : p ≠ 0 := by linarith
    simp only [mul_zero, add_zero, div_one, one_pow]
    have hsub : cParam (lambdaStar p) / p = cParam (lambdaStar p) / 2 + 1 := by
      have : cParam (lambdaStar p) * (1 / p) - cParam (lambdaStar p) * (1 / 2) = 1 := by
        linarith [hcid]
      have : cParam (lambdaStar p) / p - cParam (lambdaStar p) / 2 = 1 := by
        simpa [div_eq_mul_inv] using this
      linarith
    calc -(d / 2) * (2 + cParam (lambdaStar p)) + R * cParam (lambdaStar p)
        = R * cParam (lambdaStar p) - d * (cParam (lambdaStar p) / 2 + 1) := by ring
      _ = R * cParam (lambdaStar p) - d * (cParam (lambdaStar p) / p) := by rw [← hsub]
      _ = cParam (lambdaStar p) * (R - d / p) := by ring
  rwa [heq] at h

/-- Exact second derivative `E''(t, R) = (d/2)(4/u^2 + c^2/v^2) - 2 c^2 R / v^3`. -/
lemma hasDerivAt_exponentDeriv {d lam t R : ℝ}
    (hu : 0 < 1 + 2 * t) (hv : 0 < 1 + cParam lam * t) :
    HasDerivAt (fun s => exponentDeriv d lam s R) (exponentDeriv2 d lam t R) t := by
  unfold exponentDeriv exponentDeriv2
  have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul 2).const_add 1)
  have h2 : HasDerivAt (fun s => 1 + cParam lam * s) (cParam lam) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (cParam lam)).const_add 1)
  have h1i : HasDerivAt (fun s => 2 / (1 + 2 * s)) (-(4 / (1 + 2 * t) ^ 2)) t := by
    have h := (h1.fun_inv (ne_of_gt hu)).const_mul 2
    simp only [div_eq_mul_inv]
    convert! h using 1 <;> ring
  have h2i : HasDerivAt (fun s => cParam lam / (1 + cParam lam * s))
      (-(cParam lam ^ 2 / (1 + cParam lam * t) ^ 2)) t := by
    have h := (h2.fun_inv (ne_of_gt hv)).const_mul (cParam lam)
    simp only [div_eq_mul_inv]
    convert! h using 1 <;> field_simp [hv.ne'] <;> ring
  have h2sq : HasDerivAt (fun s => (1 + cParam lam * s) ^ 2)
      (2 * (1 + cParam lam * t) * cParam lam) t := by
    simpa using! h2.fun_pow 2
  have h2sqi : HasDerivAt (fun s => R * cParam lam / (1 + cParam lam * s) ^ 2)
      (-(2 * cParam lam ^ 2 * R / (1 + cParam lam * t) ^ 3)) t := by
    have h := (h2sq.fun_inv (ne_of_gt (pow_pos hv 2))).const_mul (R * cParam lam)
    simp only [div_eq_mul_inv]
    convert! h using 1 <;> field_simp [hv.ne'] <;> ring
  have hterm1 := (h1i.fun_add h2i).const_mul (-(d / 2))
  convert! hterm1.fun_add h2sqi using 1
  ring

/-- On the shell `|R - d/p| ≤ (4/p)√d` with `d ≥ 64`, `d/(2p) ≤ R ≤ 2d/p`. -/
lemma shell_bounds {d p R : ℝ} (hp : 0 < p) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d) :
    d / (2 * p) ≤ R ∧ R ≤ 2 * d / p := by
  have hd_pos : 0 < d := by linarith
  have hsqrt_le : 4 * Real.sqrt d ≤ d / 2 := by
    have h8 : 8 ≤ Real.sqrt d := by
      have : (8 : ℝ) ^ 2 ≤ d := by norm_num; linarith
      exact Real.le_sqrt_of_sq_le this
    have hsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
    nlinarith
  have habs := abs_le.mp hshell
  have hbound : (4 / p) * Real.sqrt d ≤ d / (2 * p) := by
    have : 4 * Real.sqrt d / p ≤ (d / 2) / p := div_le_div_of_nonneg_right hsqrt_le (le_of_lt hp)
    calc (4 / p) * Real.sqrt d = 4 * Real.sqrt d / p := by ring
      _ ≤ (d / 2) / p := this
      _ = d / (2 * p) := by ring
  have hhalf : d / p - d / (2 * p) = d / (2 * p) := by field_simp [ne_of_gt hp] <;> ring
  have htwo : d / p + d / (2 * p) ≤ 2 * d / p := by
    have : 0 ≤ d / (2 * p) := by positivity
    have h1 : d / p + d / (2 * p) = 3 * d / (2 * p) := by field_simp [ne_of_gt hp] <;> ring
    have h2 : 2 * d / p = 4 * d / (2 * p) := by field_simp [ne_of_gt hp] <;> ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor <;> linarith

/-- Uniform lower bound on `E''(t, R)` for `t ≥ 0` and `0 ≤ R ≤ 2d/p`. -/
lemma exponentDeriv2_lower {d p lam t R : ℝ}
    (hd : 0 ≤ d) (hp : 0 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hR_hi : R ≤ 2 * d / p) :
    -2 * (cParam lam) ^ 2 * (2 / p) * d ≤ exponentDeriv2 d lam t R := by
  unfold exponentDeriv2
  have hc_pos : 0 < cParam lam := cParam_pos hlam
  have hu1 : 1 ≤ 1 + 2 * t := by linarith
  have hv1 : 1 ≤ 1 + cParam lam * t := by nlinarith
  have hterm1 : 0 ≤ (d / 2) * (4 / (1 + 2 * t) ^ 2 + (cParam lam) ^ 2 / (1 + cParam lam * t) ^ 2) := by
    positivity
  have hterm2 : 2 * (cParam lam) ^ 2 * R / (1 + cParam lam * t) ^ 3 ≤
      2 * (cParam lam) ^ 2 * (2 * d / p) := by
    have hv3 : 1 ≤ (1 + cParam lam * t) ^ 3 := one_le_pow₀ hv1
    calc 2 * (cParam lam) ^ 2 * R / (1 + cParam lam * t) ^ 3
        ≤ 2 * (cParam lam) ^ 2 * (2 * d / p) / (1 + cParam lam * t) ^ 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR_hi (by positivity))
            (by linarith)
      _ ≤ 2 * (cParam lam) ^ 2 * (2 * d / p) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hv3
      _ = 2 * (cParam lam) ^ 2 * (2 * d / p) := div_one _
  have heq : 2 * (cParam lam) ^ 2 * (2 * d / p) = 2 * (cParam lam) ^ 2 * (2 / p) * d := by ring
  linarith

/-- Helper: if `f(0) = 0`, `f'(0) ≥ -A`, and `f''(s) ≥ -B` on `[0, t]`,
then `f(t) ≥ -A*t - (B/2)*t^2`. -/
lemma taylor_lower_bound {f f' : ℝ → ℝ} {t A B : ℝ}
    (ht : 0 ≤ t)
    (hf0 : f 0 = 0)
    (hf_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (f' s) s)
    (hf'_deriv : ∀ s ∈ Set.Icc 0 t, ∃ f''s, HasDerivAt f' f''s s ∧ -B ≤ f''s)
    (hf'0 : -A ≤ f' 0) :
    -A * t - (B / 2) * t ^ 2 ≤ f t := by
  let g : ℝ → ℝ := fun s => f s + A * s + (B / 2) * s ^ 2
  let g' : ℝ → ℝ := fun s => f' s + A + B * s
  have hg'd (x : ℝ) {a : ℝ} (h : HasDerivAt f' a x) : HasDerivAt g' (a + B) x := by
    simpa only [g', mul_one] using! (h.add_const A).fun_add ((hasDerivAt_id' x).const_mul B)
  have hgd_at (x : ℝ) (hx : x ∈ Set.Icc 0 t) : HasDerivAt g (g' x) x := by
    have h1 := (hf_deriv x hx).fun_add ((hasDerivAt_id' x).const_mul A)
    have h2 := (hasDerivAt_pow 2 x).const_mul (B / 2)
    dsimp [g, g']
    convert! h1.fun_add h2 using 1
    ring
  have hg'_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ g' s := by
    intro s hs
    have hmono : MonotoneOn g' (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · intro x hx
        have hx' : x ∈ Set.Icc 0 t := ⟨hx.1, le_trans hx.2 hs.2⟩
        rcases hf'_deriv x hx' with ⟨f''x, hf''x, _⟩
        have hgd := hg'd x hf''x
        exact hgd.continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hs.2⟩
        rcases hf'_deriv x hx' with ⟨f''x, hf''x, _⟩
        have hgd := hg'd x hf''x
        exact hgd.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hs.2⟩
        rcases hf'_deriv x hx' with ⟨f''x, hf''x, hB⟩
        have hgd := hg'd x hf''x
        rw [hgd.deriv]
        linarith
    have h0 : g' 0 ≤ g' s := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hg'0 : 0 ≤ g' 0 := by dsimp [g']; linarith
    linarith
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro x hx
      have hgd := hgd_at x hx
      exact hgd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hgd := hgd_at x hx'
      exact hgd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hgd := hgd_at x hx'
      rw [hgd.deriv]
      exact hg'_nonneg x hx'
  have h0 : g 0 ≤ g t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0
  rw [hf0] at h0
  linarith

/-- Uniform critical exponent lower bound on the Gaussian shell:
for `1 < p < 2`, `d ≥ 64`, `|R - d/p| ≤ (4/p)√d`, and `0 ≤ t ≤ d^{-1/2}`,
`E(d, p, λ_*(p), t, R) ≥ -(c * (4/p) + c^2 * (2/p))`. -/
theorem critical_exponent_lower {d p t R : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ d ^ (-(1 / 2 : ℝ))) :
    -(cParam (lambdaStar p) * (4 / p) + (cParam (lambdaStar p)) ^ 2 * (2 / p)) ≤
      exponent d p (lambdaStar p) t R := by
  let c := cParam (lambdaStar p)
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < d := by linarith
  have hlam_nonneg : 0 ≤ lambdaStar p := le_of_lt (lambdaStar_pos hp1 hp2)
  have hc_pos : 0 < c := cParam_pos hlam_nonneg
  have hR_hi : R ≤ 2 * d / p := (shell_bounds hp_pos hd hshell).2
  let A := c * (4 / p) * Real.sqrt d
  let B := 2 * c ^ 2 * (2 / p) * d
  have hf'0 : -A ≤ exponentDeriv d (lambdaStar p) 0 R := by
    have h1 := hasDerivAt_exponent_zero_crit (d := d) (R := R) hp1 hp2
    have h2 := hasDerivAt_exponent (d := d) (p := p) (lam := lambdaStar p) (t := 0) (R := R)
      (by norm_num) (by norm_num)
    rw [h2.unique h1]
    have habs := (abs_le.mp hshell).1
    dsimp [A]
    nlinarith
  have htaylor : -A * t - (B / 2) * t ^ 2 ≤ exponent d p (lambdaStar p) t R := by
    apply taylor_lower_bound (f' := fun s => exponentDeriv d (lambdaStar p) s R) ht0
      (exponent_zero d p (lambdaStar p) R)
    · intro s hs
      exact hasDerivAt_exponent (by linarith [hs.1]) (by nlinarith [hs.1])
    · intro s hs
      refine ⟨exponentDeriv2 d (lambdaStar p) s R,
        hasDerivAt_exponentDeriv (by linarith [hs.1]) (by nlinarith [hs.1]), ?_⟩
      have h := exponentDeriv2_lower (d := d) (p := p) (lam := lambdaStar p) (t := s) (R := R)
        (le_of_lt hd_pos) hp_pos hlam_nonneg hs.1 hR_hi
      dsimp [B]
      linarith
    · exact hf'0
  have hsqrt_t : Real.sqrt d * t ≤ 1 := by
    have ht_inv : d ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow]
    rw [ht_inv] at ht1
    calc Real.sqrt d * t
        ≤ Real.sqrt d * (Real.sqrt d)⁻¹ := mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg d)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hd_pos))
  have hd_t2 : d * t ^ 2 ≤ 1 := by
    have hsq : (Real.sqrt d * t) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg d) ht0) hsqrt_t 2
    rw [mul_pow, Real.sq_sqrt (le_of_lt hd_pos), one_pow] at hsq
    exact hsq
  have hAt : A * t ≤ c * (4 / p) := by
    dsimp [A]
    have : c * (4 / p) * Real.sqrt d * t = c * (4 / p) * (Real.sqrt d * t) := by ring
    rw [this]
    calc c * (4 / p) * (Real.sqrt d * t)
        ≤ c * (4 / p) * 1 := mul_le_mul_of_nonneg_left hsqrt_t (by positivity)
      _ = c * (4 / p) := mul_one _
  have hBt2 : (B / 2) * t ^ 2 ≤ c ^ 2 * (2 / p) := by
    dsimp [B]
    have : 2 * c ^ 2 * (2 / p) * d / 2 * t ^ 2 = c ^ 2 * (2 / p) * (d * t ^ 2) := by ring
    rw [this]
    calc c ^ 2 * (2 / p) * (d * t ^ 2)
        ≤ c ^ 2 * (2 / p) * 1 := mul_le_mul_of_nonneg_left hd_t2 (by positivity)
      _ = c ^ 2 * (2 / p) := mul_one _
  linarith

/-- Bracket lower bound at the critical aperture on the shell for `0 ≤ t ≤ d^{-1/2}`. -/
lemma critical_bracket_lower {d p t R : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ d ^ (-(1 / 2 : ℝ))) :
    let c := cParam (lambdaStar p)
    d / (2 * p * (1 + c) ^ 2) ≤ R / (1 + c * t) ^ 2 := by
  intro c
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < d := by linarith
  have hc_pos : 0 < c := cParam_pos (le_of_lt (lambdaStar_pos hp1 hp2))
  have hR_lo : d / (2 * p) ≤ R := (shell_bounds hp_pos hd hshell).1
  have ht_le1 : t ≤ 1 := by
    have ht_inv : d ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow]
    have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
      exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
    exact le_trans ht1 (by rw [ht_inv]; exact inv_le_one_of_one_le₀ hsqrt_ge1)
  have hv_le : (1 + c * t) ^ 2 ≤ (1 + c) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  calc d / (2 * p * (1 + c) ^ 2)
      = (d / (2 * p)) / (1 + c) ^ 2 := by field_simp [ne_of_gt hp_pos]
    _ ≤ R / (1 + c) ^ 2 := div_le_div_of_nonneg_right hR_lo (by positivity)
    _ ≤ R / (1 + c * t) ^ 2 :=
        div_le_div_of_nonneg_left (le_trans (by positivity) hR_lo) (pow_pos (by nlinarith) 2) hv_le

/-- Critical integral lower bound (Section 5):
on the shell `|R - d/p| ≤ (4/p)√d` with `d ≥ 64`,
`∫₀^{d^{-1/2}} exp(E(t, R)) * (R / v^2) dt ≥ c_p * √d`. -/
theorem critical_integral_lower {d p R : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d) :
    let c := cParam (lambdaStar p)
    let C_p := c * (4 / p) + c ^ 2 * (2 / p)
    let c_p := Real.exp (-C_p) / (2 * p * (1 + c) ^ 2)
    c_p * Real.sqrt d ≤
      ∫ t in (0 : ℝ)..(d ^ (-(1 / 2 : ℝ))),
        Real.exp (exponent d p (lambdaStar p) t R) * (R / (1 + c * t) ^ 2) := by
  intro c C_p c_p
  have hd_pos : 0 < d := by linarith
  have hc_pos : 0 < c := cParam_pos (le_of_lt (lambdaStar_pos hp1 hp2))
  have hT_nonneg : 0 ≤ d ^ (-(1 / 2 : ℝ)) := rpow_nonneg (le_of_lt hd_pos) _
  have hconst_int : ∫ t in (0 : ℝ)..(d ^ (-(1 / 2 : ℝ))), (c_p * d) = c_p * Real.sqrt d := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h1 : d ^ (-(1 / 2 : ℝ)) * d = Real.sqrt d := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hd_pos)]
      exact (Real.sq_sqrt hd_pos.le).symm
    calc d ^ (-(1 / 2 : ℝ)) * (c_p * d) = c_p * (d ^ (-(1 / 2 : ℝ)) * d) := by ring
      _ = c_p * Real.sqrt d := by rw [h1]
  rw [← hconst_int]
  apply intervalIntegral.integral_mono_on hT_nonneg intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT_nonneg]
    intro t ht
    have hv_ne : 1 + c * t ≠ 0 := by nlinarith [ht.1]
    have hc1 : ContinuousAt (fun s => exponent d p (lambdaStar p) s R) t :=
      (hasDerivAt_exponent (by linarith [ht.1]) (by nlinarith [ht.1])).continuousAt
    have hc2 : ContinuousAt (fun s => Real.exp (exponent d p (lambdaStar p) s R)) t :=
      Real.continuous_exp.continuousAt.comp hc1
    have hc3 : ContinuousAt (fun s => R / (1 + c * s) ^ 2) t :=
      continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hv_ne)
    exact (hc2.mul hc3).continuousWithinAt
  · intro t ht
    have hE := critical_exponent_lower hp1 hp2 hd hshell ht.1 ht.2
    have hbr := critical_bracket_lower hp1 hp2 hd hshell ht.1 ht.2
    have hexp : Real.exp (-C_p) ≤ Real.exp (exponent d p (lambdaStar p) t R) :=
      Real.exp_le_exp.mpr hE
    have hbr_nonneg : 0 ≤ d / (2 * p * (1 + c) ^ 2) := by positivity
    calc c_p * d
        = Real.exp (-C_p) * (d / (2 * p * (1 + c) ^ 2)) := by dsimp [c_p]; ring
      _ ≤ Real.exp (exponent d p (lambdaStar p) t R) * (R / (1 + c * t) ^ 2) :=
          mul_le_mul hexp hbr hbr_nonneg (le_of_lt (Real.exp_pos _))

/-- Critical `L^p` norm ratio step:
from shell probability `≥ 7/8` and pointwise `S_{λ_*}^2 / f^2 ≥ c_p √d` on the shell,
derive `‖S_{λ_*} f_d‖_p / ‖f_d‖_p ≥ (7/8)^(1/p) * √c_p * d^(1/4)`. -/
theorem critical_ratio_lower {p d c_p ratio : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hc_p : 0 < c_p) (hratio : 0 ≤ ratio)
    (hprob : (7 / 8 : ℝ) * (c_p * Real.sqrt d) ^ (p / 2) ≤ ratio ^ p) :
    (7 / 8 : ℝ) ^ (1 / p) * Real.sqrt c_p * d ^ (1 / 4 : ℝ) ≤ ratio := by
  have h1 := rpow_le_rpow (by positivity) hprob (show 0 ≤ 1 / p by positivity)
  have hlhs : ((7 / 8 : ℝ) * (c_p * Real.sqrt d) ^ (p / 2)) ^ (1 / p) =
      (7 / 8 : ℝ) ^ (1 / p) * Real.sqrt c_p * d ^ (1 / 4 : ℝ) := by
    rw [mul_rpow (by norm_num) (rpow_nonneg (by positivity) _),
        ← rpow_mul (by positivity),
        show p / 2 * (1 / p) = (1 / 2 : ℝ) by field_simp [ne_of_gt hp] <;> ring,
        mul_rpow (le_of_lt hc_p) (Real.sqrt_nonneg d),
        Real.sqrt_eq_rpow c_p,
        Real.sqrt_eq_rpow d,
        ← rpow_mul (le_of_lt hd)]
    norm_num
    ring
  have hrhs : (ratio ^ p) ^ (1 / p) = ratio := by
    rw [← rpow_mul hratio, mul_one_div_cancel (ne_of_gt hp), rpow_one]
  linarith [h1, hlhs, hrhs]

/-! ### Supercritical case `λ > λ_*(p)` -/

/-- Exact decomposition `E(d, p, λ, t, R) = d * L(p, λ, t) + (R - d/p) * (1 - 1/(1 + ct))`. -/
lemma exponent_decomp (d p lam t R : ℝ) :
    exponent d p lam t R =
      d * L_func p lam t + (R - d / p) * (1 - 1 / (1 + cParam lam * t)) := by
  unfold exponent L_func
  ring

lemma L_func_zero (p lam : ℝ) : L_func p lam 0 = 0 := by
  simp [L_func, cParam]

/-- Exact derivative of `L(p, λ, t)` at `t = 0`: `L'(0) = c(1/p - 1/2) - 1`. -/
lemma hasDerivAt_L_func_zero (p lam : ℝ) :
    HasDerivAt (L_func p lam) (cParam lam * (1 / p - 1 / 2) - 1) 0 := by
  have h := hasDerivAt_exponent (d := 1) (p := p) (lam := lam) (t := 0) (R := 1 / p)
    (by norm_num) (by norm_num)
  have heq : (fun s => exponent 1 p lam s (1 / p)) = L_func p lam := by
    ext s; unfold exponent L_func; ring
  have hval : exponentDeriv 1 lam 0 (1 / p) = cParam lam * (1 / p - 1 / 2) - 1 := by
    unfold exponentDeriv
    simp only [mul_zero, add_zero, div_one, one_pow]
    ring
  rwa [heq, hval] at h

/-- For `1 < p < 2` and `λ > λ_*(p)`, `L'(0) = c(1/p - 1/2) - 1 > 0`. -/
lemma L_func_deriv_zero_pos {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam : lambdaStar p < lam) :
    0 < cParam lam * (1 / p - 1 / 2) - 1 := by
  have hpos : 0 < 1 / p - 1 / 2 := by
    have : 0 < (2 - p) / (2 * p) := div_pos (by linarith) (by linarith)
    have heq : 1 / p - 1 / 2 = (2 - p) / (2 * p) := by
      have hp : p ≠ 0 := by linarith
      rw [div_sub_div 1 1 hp (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1 <;> ring
    rw [heq]; exact this
  have hclt : cParam (lambdaStar p) < cParam lam := by
    unfold cParam; linarith
  have hcrit : cParam (lambdaStar p) * (1 / p - 1 / 2) = 1 :=
    critical_c_identity hp1 hp2
  nlinarith

/-- In the supercritical range `λ > λ_*(p)`, there exist `0 < t₀ < t₁` and `α > 0`
such that `L(t) ≥ α` for all `t ∈ [t₀, t₁]`. -/
theorem exists_supercritical_interval {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam : lambdaStar p < lam) :
    ∃ t0 t1 α : ℝ, 0 < t0 ∧ t0 < t1 ∧ 0 < α ∧
      ∀ t ∈ Set.Icc t0 t1, α ≤ L_func p lam t := by
  have hderiv_pos : 0 < cParam lam * (1 / p - 1 / 2) - 1 :=
    L_func_deriv_zero_pos hp1 hp2 hlam
  have hderiv := hasDerivAt_L_func_zero p lam
  have hslope : Filter.Tendsto (fun t => (L_func p lam t - L_func p lam 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cParam lam * (1 / p - 1 / 2) - 1)) := by
    have h := hderiv.tendsto_slope_zero_right
    have heq : (fun t : ℝ => t⁻¹ • (L_func p lam (0 + t) - L_func p lam 0)) =
        (fun t : ℝ => (L_func p lam t - L_func p lam 0) / t) := by
      ext t; simp [div_eq_inv_mul]
    rwa [heq] at h
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < (L_func p lam t - L_func p lam 0) / t :=
    hslope.eventually (Ioi_mem_nhds hderiv_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  let tstar := δ / 2
  have htstar_pos : 0 < tstar := by dsimp [tstar]; linarith
  have htstar_ball : dist tstar 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htstar_pos]
    dsimp [tstar]; linarith
  have hL_pos : 0 < L_func p lam tstar := by
    have h := hδ htstar_ball htstar_pos
    rw [L_func_zero, sub_zero] at h
    exact (div_pos_iff_of_pos_right htstar_pos).mp h
  let α := L_func p lam tstar / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt (lambdaStar_pos hp1 hp2)) (le_of_lt hlam)
  have hc_pos : 0 < cParam lam := cParam_pos hlam_nonneg
  have hcont : ContinuousAt (L_func p lam) tstar := by
    have h := hasDerivAt_exponent (d := 1) (p := p) (lam := lam) (t := tstar) (R := 1 / p)
      (by linarith) (by nlinarith)
    have heq : (fun s => exponent 1 p lam s (1 / p)) = L_func p lam := by
      ext s; unfold exponent L_func; ring
    rw [heq] at h
    exact h.continuousAt
  have hev_cont : ∀ᶠ t in nhds tstar, α < L_func p lam t :=
    hcont.eventually (Ioi_mem_nhds (by dsimp [α]; linarith))
  rw [Metric.eventually_nhds_iff] at hev_cont
  rcases hev_cont with ⟨ε, hε_pos, hε⟩
  let η := min (ε / 2) (tstar / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨tstar - η, tstar + η, α, ?_, ?_, hα_pos, ?_⟩
  · have : η ≤ tstar / 2 := min_le_right _ _
    linarith
  · linarith
  · intro t ht
    have hdist : dist t tstar < ε := by
      rw [Real.dist_eq]
      have h1 : η ≤ ε / 2 := min_le_left _ _
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact le_of_lt (hε hdist)

/-- On the Gaussian shell and `[t₀, t₁]` where `L(t) ≥ α > 0`, for all sufficiently
large `d`, `E(d, p, λ, t, R) ≥ (α / 2) * d`. -/
theorem supercritical_exponent_lower {d p lam t R α : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hα : 0 < α) (ht0 : 0 ≤ t)
    (hL : α ≤ L_func p lam t)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d)
    (hd_large : (8 / (p * α)) ^ 2 ≤ d) :
    (α / 2) * d ≤ exponent d p lam t R := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_large
  rw [exponent_decomp]
  have hc_pos : 0 < cParam lam := cParam_pos hlam
  have hv_ge1 : 1 ≤ 1 + cParam lam * t := by nlinarith
  have hfac_nonneg : 0 ≤ 1 - 1 / (1 + cParam lam * t) := by
    have : 1 / (1 + cParam lam * t) ≤ 1 := div_le_one_of_le₀ hv_ge1 (by linarith)
    linarith
  have hfac_le1 : 1 - 1 / (1 + cParam lam * t) ≤ 1 := by
    have : 0 ≤ 1 / (1 + cParam lam * t) := by positivity
    linarith
  have herr_abs : |(R - d / p) * (1 - 1 / (1 + cParam lam * t))| ≤ (4 / p) * Real.sqrt d := by
    rw [abs_mul, abs_of_nonneg hfac_nonneg]
    calc |R - d / p| * (1 - 1 / (1 + cParam lam * t))
        ≤ |R - d / p| * 1 := mul_le_mul_of_nonneg_left hfac_le1 (abs_nonneg _)
      _ = |R - d / p| := mul_one _
      _ ≤ (4 / p) * Real.sqrt d := hshell
  have herr_ge : -((4 / p) * Real.sqrt d) ≤ (R - d / p) * (1 - 1 / (1 + cParam lam * t)) :=
    (abs_le.mp herr_abs).1
  have hsqrt_le : (4 / p) * Real.sqrt d ≤ (α / 2) * d := by
    have h1 : 8 / (p * α) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le hd_large
    have h2 : (8 / (p * α)) * Real.sqrt d ≤ d := by
      have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg d)
      rwa [Real.mul_self_sqrt (le_of_lt hd_pos)] at this
    have hpa : 0 < p * α := mul_pos hp hα
    have h3 : (4 / p) * Real.sqrt d = (α / 2) * ((8 / (p * α)) * Real.sqrt d) := by
      field_simp [ne_of_gt hp, ne_of_gt hα] <;> ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hdL : α * d ≤ d * L_func p lam t := by
    have := mul_le_mul_of_nonneg_left hL (le_of_lt hd_pos)
    linarith
  linarith

/-- Supercritical exponential lower bound on the integral over `[t₀, t₁]`. -/
theorem supercritical_integral_lower {p lam : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : lambdaStar p < lam) :
    ∃ (t0 t1 α D0 : ℝ), 0 < t0 ∧ t0 < t1 ∧ 0 < α ∧ 64 ≤ D0 ∧
      ∀ d R, D0 ≤ d → |R - d / p| ≤ (4 / p) * Real.sqrt d →
        ((t1 - t0) * d / (2 * p * (1 + cParam lam * t1) ^ 2)) * Real.exp ((α / 2) * d) ≤
          ∫ t in t0..t1, Real.exp (exponent d p lam t R) * (R / (1 + cParam lam * t) ^ 2) := by
  rcases exists_supercritical_interval hp1 hp2 hlam with ⟨t0, t1, α, ht0, ht01, hα, hL⟩
  let D0 := max 64 ((8 / (p * α)) ^ 2)
  refine ⟨t0, t1, α, D0, ht0, ht01, hα, le_max_left _ _, ?_⟩
  intro d R hd hshell
  have hp_pos : 0 < p := by linarith
  have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt (lambdaStar_pos hp1 hp2)) (le_of_lt hlam)
  have hc_pos : 0 < cParam lam := cParam_pos hlam_nonneg
  have hd64 : 64 ≤ d := le_trans (le_max_left _ _) hd
  have hd_large : (8 / (p * α)) ^ 2 ≤ d := le_trans (le_max_right _ _) hd
  have hR_lo : d / (2 * p) ≤ R := (shell_bounds hp_pos hd64 hshell).1
  let K := (d / (2 * p * (1 + cParam lam * t1) ^ 2)) * Real.exp ((α / 2) * d)
  have hconst_int : ∫ _ in t0..t1, K =
      ((t1 - t0) * d / (2 * p * (1 + cParam lam * t1) ^ 2)) * Real.exp ((α / 2) * d) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [K]; ring
  rw [← hconst_int]
  apply intervalIntegral.integral_mono_on (le_of_lt ht01) intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt ht01)]
    intro t ht
    have ht_nonneg : 0 ≤ t := le_trans (le_of_lt ht0) ht.1
    have hv_ne : 1 + cParam lam * t ≠ 0 := by nlinarith
    have hc1 : ContinuousAt (fun s => exponent d p lam s R) t :=
      (hasDerivAt_exponent (by linarith) (by nlinarith)).continuousAt
    have hc2 : ContinuousAt (fun s => Real.exp (exponent d p lam s R)) t :=
      Real.continuous_exp.continuousAt.comp hc1
    have hc3 : ContinuousAt (fun s => R / (1 + cParam lam * s) ^ 2) t :=
      continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hv_ne)
    exact (hc2.mul hc3).continuousWithinAt
  · intro t ht
    have ht_nonneg : 0 ≤ t := le_trans (le_of_lt ht0) ht.1
    have hE := supercritical_exponent_lower hp_pos hlam_nonneg hα ht_nonneg
      (hL t ht) hshell hd_large
    have hexp : Real.exp ((α / 2) * d) ≤ Real.exp (exponent d p lam t R) :=
      Real.exp_le_exp.mpr hE
    have hv_le : (1 + cParam lam * t) ^ 2 ≤ (1 + cParam lam * t1) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by nlinarith [ht.2]) 2
    have hbr : d / (2 * p * (1 + cParam lam * t1) ^ 2) ≤ R / (1 + cParam lam * t) ^ 2 := by
      calc d / (2 * p * (1 + cParam lam * t1) ^ 2)
          = (d / (2 * p)) / (1 + cParam lam * t1) ^ 2 := by field_simp [ne_of_gt hp_pos]
        _ ≤ R / (1 + cParam lam * t1) ^ 2 := div_le_div_of_nonneg_right hR_lo (by positivity)
        _ ≤ R / (1 + cParam lam * t) ^ 2 :=
            div_le_div_of_nonneg_left (le_trans (by positivity) hR_lo) (pow_pos (by nlinarith) 2) hv_le
    calc K
        = Real.exp ((α / 2) * d) * (d / (2 * p * (1 + cParam lam * t1) ^ 2)) := by
          dsimp [K]; ring
      _ ≤ Real.exp (exponent d p lam t R) * (R / (1 + cParam lam * t) ^ 2) :=
          mul_le_mul hexp hbr (by positivity) (le_of_lt (Real.exp_pos _))

end R245

end

/-! ## R245.ActualHeatGaussian -/

@[expose] public section
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev HeatSpace (d:ℕ) := Fin d → ℝ

def radiusSq {d:ℕ} (x:HeatSpace d) : ℝ := ∑ i,x i^2

lemma radiusSq_nonneg {d:ℕ} (x:HeatSpace d) : 0≤ radiusSq x :=
  Finset.sum_nonneg fun i _=>sq_nonneg _

/-- Actual one-dimensional probability-normalized heat kernel, in
Lebesgue coordinates. -/
def heat1 (t x y:ℝ) : ℝ :=
  (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(y-x)^2/(4*t))

lemma heat1_nonneg (t x y:ℝ) : 0≤ heat1 t x y := by unfold heat1; positivity

lemma heat1_pdf (t x y:ℝ) (ht:0< t) :
    heat1 t x y=gaussianPDFReal x (NNReal.mk (2*t) (by positivity)) y := by
  rw [heat1,gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  congr 1 <;> ring_nf

lemma heat1_integrable (t x:ℝ) (ht:0< t) : Integrable (heat1 t x) := by
  have h : heat1 t x=gaussianPDFReal x (NNReal.mk (2*t) (by positivity)) := funext fun y=>heat1_pdf t x y ht
  rw [h]
  exact integrable_gaussianPDFReal _ _

lemma heat1_mass (t x:ℝ) (ht:0< t) : ∫ y,heat1 t x y=1 := by
  simp_rw [heat1_pdf t x _ ht]
  exact integral_gaussianPDFReal_eq_one _ (by
    intro hz; have hh := congrArg NNReal.toReal hz; change 2*t=0 at hh; linarith)

/-- Actual d-dimensional product heat kernel, equivalent to the Euclidean
Gaussian (4πt)^(-d/2) exp(-|x-y|²/(4t)). -/
def heatKernel (d:ℕ) (t:ℝ) (x y:HeatSpace d) : ℝ :=
  ∏ i,heat1 t (x i) (y i)

lemma heatKernel_nonneg {d:ℕ} (t:ℝ) (x y:HeatSpace d) : 0≤ heatKernel d t x y :=
  Finset.prod_nonneg fun i _=>heat1_nonneg t _ _

lemma heatKernel_measurable {d:ℕ} :
    Measurable (fun z:ℝ×HeatSpace d×HeatSpace d=>heatKernel d z.1 z.2.1 z.2.2) := by
  unfold heatKernel heat1
  fun_prop

lemma heatKernel_integrable {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0< t) :
    Integrable (heatKernel d t x) :=
  by
    exact Integrable.fin_nat_prod (fun i : Fin d => heat1_integrable t (x i) ht)

lemma heatKernel_mass {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0< t) :
    ∫ y,heatKernel d t x y=1 := by
  unfold heatKernel
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [heat1_mass t _ ht]
  simp

lemma heatKernel_exp {d:ℕ} (t:ℝ) (x y:HeatSpace d) (ht:0< t) :
    heatKernel d t x y=(4*Real.pi*t)^(-(d:ℝ)/2)*Real.exp (-radiusSq (y-x)/(4*t)) := by
  unfold heatKernel heat1 radiusSq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · congr 1
    rw [← Finset.sum_div,← Finset.sum_neg_distrib]
    rfl

/-- True heat convolution P_t f. Its t=0 branch is the identity. -/
def heatP {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℂ :=
  if t=0 then f x else ∫ y,(heatKernel d t x y:ℂ)*f y

/-- Kernel derivative in an actual coordinate, not an abstract gradient.
For positive t this is the usual derivative of the heat convolution. -/
def heatGrad {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℂ :=
  ∫ y,(((y i-x i)/(2*t))*heatKernel d t x y:ℝ)*f y

def heatGradSq {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  ∑ i,‖heatGrad t f i x‖^2

lemma heatGradSq_nonneg {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) :
    0≤ heatGradSq t f x := Finset.sum_nonneg fun i _=>sq_nonneg _

def heatPos {d:ℕ} (t:ℝ) (f:HeatSpace d→ℝ≥0∞) (x:HeatSpace d) : ℝ≥0∞ :=
  if t=0 then f x else ∫⁻ y,ENNReal.ofReal (heatKernel d t x y)*f y

def actualQ {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ≥0∞ :=
  heatPos (lam*t) (fun y=>ENNReal.ofReal (heatGradSq t f y)) x

def actualSquare {d:ℕ} (lam:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ≥0∞ :=
  (∫⁻ t in Ioi (0:ℝ), actualQ lam t f x)^(1/2:ℝ)

def complexInputEnergy {d:ℕ} (p:ℝ) (f:HeatSpace d→ℂ) : ℝ≥0∞ :=
  ∫⁻ x,‖f x‖ₑ^p

def squareOutputEnergy {d:ℕ} (p lam:ℝ) (f:HeatSpace d→ℂ) : ℝ≥0∞ :=
  ∫⁻ x,(actualSquare lam f x)^p

def heatAdmissible (d:ℕ) (p lam:ℝ) (C:ℝ≥0∞) : Prop :=
  ∀ f:HeatSpace d→ℂ,MemLp f (ENNReal.ofReal p) volume→
    squareOutputEnergy p lam f ≤ C^p*complexInputEnergy p f

def actualOpNorm (d:ℕ) (p lam:ℝ) : ℝ≥0∞ := sInf {C|heatAdmissible d p lam C}

def gaussInput (d:ℕ) (x:HeatSpace d) : ℂ := Real.exp (-radiusSq x/2)

lemma gaussInput_measurable (d:ℕ) : Measurable (gaussInput d) := by
  unfold gaussInput radiusSq
  fun_prop

lemma gaussInput_norm (d:ℕ) (x:HeatSpace d) :
    ‖gaussInput d x‖=Real.exp (-radiusSq x/2) := by
  unfold gaussInput
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

/-- Scalar completion of the square: actual heat density times a Gaussian
is a mass factor times another actual Gaussian probability density. -/
lemma heat1_gauss_product (t b x y:ℝ) (ht:0< t) (hb:0≤ b) :
    let v:=1+4*b*t
    heat1 t x y*Real.exp (-b*y^2)=
      ((Real.sqrt v)⁻¹*Real.exp (-b*x^2/v))*
      gaussianPDFReal (x/v) (NNReal.mk (2*t/v) (by dsimp [v]; positivity)) y := by
  intro v
  have hv : 0< v := by dsimp [v]; positivity
  have ha : 0<4*Real.pi*t := by positivity
  rw [heat1,gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  have hnorm : Real.sqrt v*Real.sqrt (2*Real.pi*(2*t/v))=Real.sqrt (4*Real.pi*t) := by
    rw [← Real.sqrt_mul hv.le]
    congr 1
    field_simp [ne_of_gt hv] <;> ring
  have hexp : -(y-x)^2/(4*t) + (-b*y^2) =
      -b*x^2/v + (-(y-x/v)^2/(2*(2*t/v))) := by
    dsimp [v]
    field_simp [ne_of_gt ht,ne_of_gt (by positivity : 0<1+4*b*t)]
    <;> ring
  rw [mul_assoc,← Real.exp_add]
  have he : (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)*
      ((Real.sqrt (2*Real.pi*(2*t/v)))⁻¹*Real.exp (-(y-x/v)^2/(2*(2*t/v)))) =
      ((Real.sqrt v*Real.sqrt (2*Real.pi*(2*t/v)))⁻¹)*
        Real.exp (-b*x^2/v + (-(y-x/v)^2/(2*(2*t/v)))) := by
    rw [Real.exp_add,mul_inv]; ring
  rw [he,hnorm,hexp]

lemma heat1_gauss_integral (t b x:ℝ) (ht:0< t) (hb:0≤ b) :
    ∫ y,heat1 t x y*Real.exp (-b*y^2)=
      (Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t)) := by
  simp_rw [heat1_gauss_product t b x _ ht hb]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ (by
    intro hz
    have hh := congrArg NNReal.toReal hz
    change 2*t/(1+4*b*t)=0 at hh
    exact (ne_of_gt (by positivity : 0<2*t/(1+4*b*t))) hh)]
  ring

end
end R245

end

/-! ## R245.ActualGaussianMoments -/

@[expose] public section
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma gaussian_second (μ:ℝ) (v:ℝ≥0) :
    ∫ y:ℝ,y^2 ∂gaussianReal μ v=μ^2+(v:ℝ) := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ:=μ) (v:=v) 2 (by simp))
  rw [variance_id_gaussianReal] at h
  change (v:ℝ)=(∫ y:ℝ,y^2 ∂gaussianReal μ v)-(∫ y:ℝ,y ∂gaussianReal μ v)^2 at h
  rw [integral_id_gaussianReal] at h
  linarith

lemma gaussian_fourth_centered (v:ℝ≥0) :
    ∫ y:ℝ,y^4 ∂gaussianReal 0 v=3*(v:ℝ)^2 := by
  have h := iteratedDeriv_mgf_zero (X:=fun y:ℝ=>y) (μ:=gaussianReal 0 v) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at h
  have h0 : (fun t:ℝ=>Real.exp (0*t+(v:ℝ)*t^2/2))=fun t=>Real.exp ((v:ℝ)*t^2/2) := by
    funext t; simp
  rw [h0] at h
  let F := fun t:ℝ=>Real.exp ((v:ℝ)*t^2/2)
  have hF (t:ℝ) : HasDerivAt F ((v:ℝ)*t*F t) t := by
    unfold F
    convert! (Real.hasDerivAt_exp ((v:ℝ)*t^2/2)).comp t
      ((((hasDerivAt_id t).pow 2).const_mul (v:ℝ)).div_const 2) using 1
    all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring)
  have h1 : deriv F=fun t=>(v:ℝ)*t*F t := funext fun t=>(hF t).deriv
  have h2 : deriv (deriv F)=fun t=>((v:ℝ)+(v:ℝ)^2*t^2)*F t := by
    rw [h1]
    funext t
    convert! (((hasDerivAt_id t).const_mul (v:ℝ)).mul (hF t)).deriv using 1
    all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring)
  have h3 : deriv (deriv (deriv F))=fun t=>(3*(v:ℝ)^2*t+(v:ℝ)^3*t^3)*F t := by
    rw [h2]
    funext t
    convert! (((((hasDerivAt_id t).pow 2).const_mul ((v:ℝ)^2)).const_add (v:ℝ)).mul (hF t)).deriv using 1
    all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring)
  have h4 : deriv (deriv (deriv (deriv F)))=fun t=>(3*(v:ℝ)^2+6*(v:ℝ)^3*t^2+(v:ℝ)^4*t^4)*F t := by
    rw [h3]
    funext t
    convert! (((((hasDerivAt_id t).const_mul (3*(v:ℝ)^2)).add
      (((hasDerivAt_id t).pow 3).const_mul ((v:ℝ)^3)))).mul (hF t)).deriv using 1
    all_goals first | rfl | (simp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring)
  change iteratedDeriv 4 F 0=(∫ y:ℝ,y^4 ∂gaussianReal 0 v) at h
  rw [iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_succ',iteratedDeriv_one,h4] at h
  simpa [F] using h.symm

lemma heat1_gauss_moment_one (t b x:ℝ) (ht:0< t) (hb:0≤ b) :
    ∫ y,y*(heat1 t x y*Real.exp (-b*y^2))=
      ((Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t)))*(x/(1+4*b*t)) := by
  let v := 1+4*b*t
  have hv:0< v := by dsimp [v]; positivity
  let r : ℝ≥0 := (NNReal.mk (2*t/v) (by positivity))
  have hr:r≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [r] at hh; exact ne_of_gt (by positivity : 0<2*t/v) hh
  let c := (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)
  have he (y:ℝ) : y*(heat1 t x y*Real.exp (-b*y^2))=
      c*(gaussianPDFReal (x/v) r y*y) := by
    rw [heat1_gauss_product t b x y ht hb]
    dsimp [c,v,r]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=x/v) (v:=r) (f:=fun y:ℝ=>y) hr
  rw [integral_id_gaussianReal] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh]

lemma heat1_gauss_moment_two (t b x:ℝ) (ht:0< t) (hb:0≤ b) :
    ∫ y,y^2*(heat1 t x y*Real.exp (-b*y^2))=
      ((Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t)))*
      ((x/(1+4*b*t))^2+2*t/(1+4*b*t)) := by
  let v := 1+4*b*t
  have hv:0< v := by dsimp [v]; positivity
  let r : ℝ≥0 := (NNReal.mk (2*t/v) (by positivity))
  have hr:r≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [r] at hh; exact ne_of_gt (by positivity : 0<2*t/v) hh
  let c := (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)
  have he (y:ℝ) : y^2*(heat1 t x y*Real.exp (-b*y^2))=
      c*(gaussianPDFReal (x/v) r y*y^2) := by
    rw [heat1_gauss_product t b x y ht hb]
    dsimp [c,v,r]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=x/v) (v:=r) (f:=fun y:ℝ=>y^2) hr
  rw [gaussian_second] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh]
  rfl

lemma heat1_gauss_poly_integrable (t b x:ℝ) (ht:0< t) (hb:0≤ b) (k:ℕ) :
    Integrable (fun y=>y^k*(heat1 t x y*Real.exp (-b*y^2))) := by
  let v := 1+4*b*t
  have hv:0< v := by dsimp [v]; positivity
  let r : ℝ≥0 := (NNReal.mk (2*t/v) (by positivity))
  have hr:r≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [r] at hh; exact ne_of_gt (by positivity : 0<2*t/v) hh
  let c := (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)
  have he (y:ℝ) : y^k*(heat1 t x y*Real.exp (-b*y^2))=
      c*(gaussianPDFReal (x/v) r y*y^k) := by
    rw [heat1_gauss_product t b x y ht hb]
    dsimp [c,v,r]
    ring
  simp_rw [he]
  apply Integrable.const_mul
  have hi : Integrable (fun y:ℝ=>y^k) (gaussianReal (x/v) r) :=
    integrable_pow_of_mem_interior_integrableExpSet (X:=fun y:ℝ=>y) (μ:=gaussianReal (x/v) r) (by simp) k
  rw [gaussianReal_of_var_ne_zero _ hr] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF (x/v) r)
    (Eventually.of_forall fun _=>gaussianPDF_lt_top)).1 hi
  simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hj

lemma heat1_gauss_grad_integral (t b x:ℝ) (ht:0< t) (hb:0≤ b) :
    ∫ y,((y-x)/(2*t))*(heat1 t x y*Real.exp (-b*y^2))=
      (-2*b*x/(1+4*b*t))*((Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t))) := by
  have he (y:ℝ) : ((y-x)/(2*t))*(heat1 t x y*Real.exp (-b*y^2))=
      (1/(2*t))*(y*(heat1 t x y*Real.exp (-b*y^2))-x*(heat1 t x y*Real.exp (-b*y^2))) := by ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub (heat1_gauss_poly_integrable t b x ht hb 1 |>.congr (Eventually.of_forall fun _=>by simp))
    ((heat1_gauss_poly_integrable t b x ht hb 0 |>.congr (Eventually.of_forall fun _=>by simp)).const_mul x),
    integral_const_mul,heat1_gauss_moment_one t b x ht hb,heat1_gauss_integral t b x ht hb]
  field_simp [ne_of_gt ht,ne_of_gt (by positivity : 0<1+4*b*t)]
  <;> ring

end
end R245

end

/-! ## R245.ActualLowerComplete -/

@[expose] public section

-- FILE ActualGaussianProduct
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def gaussMass1 (t b x:ℝ) : ℝ :=
  (Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t))

def gaussMass {d:ℕ} (t b:ℝ) (x:HeatSpace d) : ℝ :=
  ∏ i,gaussMass1 t b (x i)

lemma gaussMass1_pos (t b x:ℝ) (ht:0< t) (hb:0≤ b) : 0< gaussMass1 t b x := by
  unfold gaussMass1
  positivity

lemma gaussMass_pos {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0< t) (hb:0≤ b) :
    0< gaussMass t b x :=
  Finset.prod_pos fun _ _=>gaussMass1_pos t b _ ht hb

lemma gaussMass_exp {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0< t) (hb:0≤ b) :
    gaussMass t b x=(1+4*b*t)^(-(d:ℝ)/2)*Real.exp (-b*radiusSq x/(1+4*b*t)) := by
  unfold gaussMass gaussMass1 radiusSq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1; ring
  · congr 1
    rw [← Finset.sum_div,← Finset.mul_sum]

lemma heat_gauss_factor {d:ℕ} (t b:ℝ) (x y:HeatSpace d) :
    heatKernel d t x y*Real.exp (-b*radiusSq y)=
      ∏ i,heat1 t (x i) (y i)*Real.exp (-b*(y i)^2) := by
  unfold heatKernel radiusSq
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]

theorem heat_gauss_integral {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0< t) (hb:0≤ b) :
    ∫ y:HeatSpace d,heatKernel d t x y*Real.exp (-b*radiusSq y)=gaussMass t b x := by
  simp_rw [heat_gauss_factor t b x]
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (fun i y=>heat1 t (x i) y*Real.exp (-b*y^2))]
  simp_rw [heat1_gauss_integral t b _ ht hb]
  rfl

lemma heat_gauss_integrable {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0< t) (hb:0≤ b) :
    Integrable (fun y:HeatSpace d=>heatKernel d t x y*Real.exp (-b*radiusSq y)) := by
  simp_rw [heat_gauss_factor t b x]
  have h (i:Fin d) : Integrable (fun y=>heat1 t (x i) y*Real.exp (-b*y^2)) :=
    (heat1_gauss_poly_integrable t b (x i) ht hb 0).congr (Eventually.of_forall fun _=>by simp)
  simpa [volume_pi] using Integrable.fin_nat_prod h

lemma product_single_factor {d:ℕ} (i:Fin d) (a:Fin d→ℝ) (c:ℝ) :
    c*(∏ j,a j)=∏ j,if j=i then c*a j else a j := by
  classical
  have he (j:Fin d) : (if j=i then c*a j else a j)=(if j=i then c else 1)*a j := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

lemma heat_gauss_moment_factor {d:ℕ} (t b:ℝ) (x y:HeatSpace d) (i:Fin d) :
    (y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      ∏ j,if j=i then (y j)^2*(heat1 t (x j) (y j)*Real.exp (-b*(y j)^2))
        else heat1 t (x j) (y j)*Real.exp (-b*(y j)^2) := by
  rw [heat_gauss_factor,product_single_factor i]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij:j=i
  · subst j; simp
  · simp [hij]

lemma heat_gauss_moment_coord_integrable {d:ℕ} (t b:ℝ) (x:HeatSpace d) (i:Fin d)
    (ht:0< t) (hb:0≤ b) :
    Integrable (fun y:HeatSpace d=>(y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y))) := by
  simp_rw [heat_gauss_moment_factor t b x _ i]
  have h (j:Fin d) : Integrable (fun y=>if j=i then y^2*(heat1 t (x j) y*Real.exp (-b*y^2)) else
      heat1 t (x j) y*Real.exp (-b*y^2)) := by
    by_cases hij:j=i
    · simpa [hij] using heat1_gauss_poly_integrable t b (x j) ht hb 2
    · simpa [hij] using (heat1_gauss_poly_integrable t b (x j) ht hb 0)
  simpa [volume_pi] using Integrable.fin_nat_prod h

lemma heat_gauss_moment_coord {d:ℕ} (t b:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0< t) (hb:0≤ b) :
    ∫ y:HeatSpace d,(y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      (((x i)/(1+4*b*t))^2+2*t/(1+4*b*t))*gaussMass t b x := by
  simp_rw [heat_gauss_moment_factor t b x _ i]
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (fun j y=>if j=i then y^2*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2))]
  have he (j:Fin d) : (∫ y:ℝ,if j=i then y^2*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2)) =
      if j=i then (((x i)/(1+4*b*t))^2+2*t/(1+4*b*t))*gaussMass1 t b (x j) else gaussMass1 t b (x j) := by
    by_cases hij:j=i
    · subst j
      simp only [if_pos rfl,if_true]
      rw [heat1_gauss_moment_two t b _ ht hb]
      unfold gaussMass1; ring
    · simp only [if_neg hij]
      exact heat1_gauss_integral t b (x j) ht hb
  simp_rw [he]
  rw [← product_single_factor,gaussMass]

lemma heat_gauss_radius_integrable {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0< t) (hb:0≤ b) :
    Integrable (fun y:HeatSpace d=>radiusSq y*(heatKernel d t x y*Real.exp (-b*radiusSq y))) := by
  simp_rw [radiusSq,Finset.sum_mul]
  exact integrable_finsetSum _ fun i _=>heat_gauss_moment_coord_integrable t b x i ht hb

theorem heat_gauss_radius_integral {d:ℕ} (t b:ℝ) (x:HeatSpace d) (ht:0< t) (hb:0≤ b) :
    ∫ y:HeatSpace d,radiusSq y*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      (radiusSq x/(1+4*b*t)^2+(d:ℝ)*2*t/(1+4*b*t))*gaussMass t b x := by
  have hfun : (fun y:HeatSpace d=>radiusSq y*(heatKernel d t x y*Real.exp (-b*radiusSq y)))=
    fun y=>∑ i,(y i)^2*(heatKernel d t x y*Real.exp (-b*radiusSq y)) := by
      funext y; rw [show radiusSq y=∑ i,(y i)^2 from rfl,Finset.sum_mul]
  rw [hfun,integral_finsetSum _ (fun i _=>heat_gauss_moment_coord_integrable t b x i ht hb)]
  simp_rw [heat_gauss_moment_coord t b x _ ht hb]
  rw [← Finset.sum_mul]
  congr 1
  unfold radiusSq
  simp_rw [div_pow]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  ring

theorem heatP_gauss {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0< t) :
    heatP t (gaussInput d) x=(gaussMass t (1/2) x:ℂ) := by
  unfold heatP
  rw [if_neg (ne_of_gt ht)]
  have he (y:HeatSpace d) : (heatKernel d t x y:ℂ)*gaussInput d y=
    ((heatKernel d t x y*Real.exp (-(1/2:ℝ)*radiusSq y):ℝ):ℂ) := by
      unfold gaussInput
      rw [Complex.ofReal_mul]
      congr 1
      congr 1
      ring
  simp_rw [he,integral_complex_ofReal,heat_gauss_integral t (1/2) x ht (by norm_num)]

lemma heat_gauss_grad_factor {d:ℕ} (t b:ℝ) (x y:HeatSpace d) (i:Fin d) :
    ((y i-x i)/(2*t))*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      ∏ j,if j=i then ((y j-x j)/(2*t))*(heat1 t (x j) (y j)*Real.exp (-b*(y j)^2))
        else heat1 t (x j) (y j)*Real.exp (-b*(y j)^2) := by
  rw [heat_gauss_factor,product_single_factor i]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij:j=i
  · subst j; simp
  · simp [hij]

theorem heat_gauss_grad_integral {d:ℕ} (t b:ℝ) (x:HeatSpace d) (i:Fin d)
    (ht:0< t) (hb:0≤ b) :
    ∫ y:HeatSpace d,((y i-x i)/(2*t))*(heatKernel d t x y*Real.exp (-b*radiusSq y))=
      (-2*b*x i/(1+4*b*t))*gaussMass t b x := by
  simp_rw [heat_gauss_grad_factor t b x _ i]
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (fun j y=>if j=i then ((y-x j)/(2*t))*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2))]
  have he (j:Fin d) : (∫ y:ℝ,if j=i then ((y-x j)/(2*t))*(heat1 t (x j) y*Real.exp (-b*y^2)) else heat1 t (x j) y*Real.exp (-b*y^2)) =
      if j=i then (-2*b*x i/(1+4*b*t))*gaussMass1 t b (x j) else gaussMass1 t b (x j) := by
    by_cases hij:j=i
    · subst j
      simp only [if_pos rfl,if_true]
      exact heat1_gauss_grad_integral t b (x i) ht hb
    · simp only [if_neg hij]
      exact heat1_gauss_integral t b (x j) ht hb
  simp_rw [he]
  rw [← product_single_factor,gaussMass]

theorem heatGrad_gauss {d:ℕ} (t:ℝ) (x:HeatSpace d) (i:Fin d) (ht:0< t) :
    heatGrad t (gaussInput d) i x=((-x i/(1+2*t))*gaussMass t (1/2) x:ℝ) := by
  unfold heatGrad
  have he (y:HeatSpace d) : (((y i-x i)/(2*t))*heatKernel d t x y:ℝ)*gaussInput d y =
      ((((y i-x i)/(2*t))*(heatKernel d t x y*Real.exp (-(1/2:ℝ)*radiusSq y)):ℝ):ℂ) := by
    unfold gaussInput
    push_cast
    have he' : -(radiusSq y:ℂ)/2=-(1/2:ℂ)*(radiusSq y:ℂ) := by ring
    rw [he']
    ring
  simp_rw [he,integral_complex_ofReal,heat_gauss_grad_integral t (1/2) x i ht (by norm_num)]
  congr 1
  ring_nf

theorem heatGradSq_gauss {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0< t) :
    heatGradSq t (gaussInput d) x=(1+2*t)^(-(d:ℝ)-2)*radiusSq x*Real.exp (-radiusSq x/(1+2*t)) := by
  unfold heatGradSq
  simp_rw [heatGrad_gauss t x _ ht,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,div_pow,neg_sq]
  rw [← Finset.sum_mul,← Finset.sum_div]
  change radiusSq x/(1+2*t)^2*gaussMass t (1/2) x^2=_
  have hmass : gaussMass t (1/2) x^2=(1+2*t)^(-(d:ℝ))*Real.exp (-radiusSq x/(1+2*t)) := by
    rw [gaussMass_exp t (1/2) x ht (by norm_num)]
    have hu : 1+4*(1/2:ℝ)*t=1+2*t := by ring
    rw [hu,mul_pow,← Real.rpow_natCast ((1+2*t)^(-(d:ℝ)/2)) (2:ℕ),← Real.rpow_mul (by positivity),← Real.exp_nat_mul]
    push_cast
    congr 1 <;> ring
  rw [hmass]

  have hk : (1+2*t)^(-(d:ℝ)-2)=(1+2*t)^(-(d:ℝ))*((1+2*t)^2)⁻¹ := by
    rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_neg (by positivity : 0≤1+2*t) (2:ℝ),Real.rpow_two]
  rw [hk]
  ring

end
end R245

-- FILE ActualGaussianQ
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Literal formula (7) for the real Euclidean heat kernel, actual Gaussian
input and actual second heat averaging, with every coefficient explicit. -/
theorem actualQ_gauss_exact {d:ℕ} (p lam t:ℝ) (x:HeatSpace d) (ht:0< t) (hlam:0< lam) :
    actualQ lam t (gaussInput d) x=
      ENNReal.ofReal (Real.exp (-radiusSq x) *
       (Real.exp (exponent d p lam t (radiusSq x)) *
        (radiusSq x/(1+cParam lam*t)^2+2*(d:ℝ)*lam*t/((1+2*t)*(1+cParam lam*t))))) := by
  let u:=1+2*t
  let v:=1+cParam lam*t
  let b:=u⁻¹
  let w:=1+4*b*(lam*t)
  have hu:0< u := by dsimp [u]; positivity
  have hv:0< v := by dsimp [v,cParam]; positivity
  have hb:0< b := by dsimp [b]; positivity
  have hlt:0< lam*t := mul_pos hlam ht
  have hw:0< w := by dsimp [w]; positivity
  have hwu:w=v/u := by dsimp [w,b,u,v,cParam]; field_simp <;> ring
  have hbdiv:b/w=v⁻¹ := by rw [hwu]; dsimp [b]; field_simp [ne_of_gt hu,ne_of_gt hv]
  unfold actualQ heatPos
  rw [if_neg (ne_of_gt hlt)]
  simp_rw [heatGradSq_gauss t _ ht]
  change (∫⁻ y:HeatSpace d,ENNReal.ofReal (heatKernel d (lam*t) x y)*
    ENNReal.ofReal (u^(-(d:ℝ)-2)*radiusSq y*Real.exp (-radiusSq y/u)))=_
  have he (y:HeatSpace d) : -radiusSq y/u=-b*radiusSq y := by dsimp [b]; ring
  have hterm (y:HeatSpace d) : ENNReal.ofReal (heatKernel d (lam*t) x y)*
    ENNReal.ofReal (u^(-(d:ℝ)-2)*radiusSq y*Real.exp (-radiusSq y/u))=
      ENNReal.ofReal (u^(-(d:ℝ)-2))*ENNReal.ofReal (radiusSq y*(heatKernel d (lam*t) x y*Real.exp (-b*radiusSq y))) := by
    rw [he,← ENNReal.ofReal_mul (heatKernel_nonneg _ _ _),← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hterm]
  have hm : Measurable (fun y=>ENNReal.ofReal (radiusSq y*(heatKernel d (lam*t) x y*Real.exp (-b*radiusSq y)))) := by
    unfold heatKernel heat1 radiusSq
    fun_prop
  rw [lintegral_const_mul _ hm]
  have hi := heat_gauss_radius_integrable (lam*t) b x hlt hb.le
  have hp (y:HeatSpace d):0≤ radiusSq y*(heatKernel d (lam*t) x y*Real.exp (-b*radiusSq y)) :=
    mul_nonneg (radiusSq_nonneg _) (mul_nonneg (heatKernel_nonneg _ _ _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
    heat_gauss_radius_integral (lam*t) b x hlt hb.le,← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (u^(-(d:ℝ)-2)*((radiusSq x/w^2+(d:ℝ)*2*(lam*t)/w)*gaussMass (lam*t) b x))=_
  rw [gaussMass_exp (lam*t) b x hlt hb.le]
  change ENNReal.ofReal (u^(-(d:ℝ)-2)*((radiusSq x/w^2+(d:ℝ)*2*(lam*t)/w)*
    (w^(-(d:ℝ)/2)*Real.exp (-b*radiusSq x/w))))=_
  congr 1
  have hbr : radiusSq x/w^2+(d:ℝ)*2*(lam*t)/w =
      u^2*(radiusSq x/v^2+2*(d:ℝ)*lam*t/(u*v)) := by
    rw [hwu]
    field_simp [ne_of_gt hu,ne_of_gt hv]
    <;> ring
  have hpow : u^(-(d:ℝ)-2)*u^2*w^(-(d:ℝ)/2)=
      u^(-(d:ℝ)/2)*v^(-(d:ℝ)/2) := by
    rw [← Real.rpow_two u,← Real.rpow_add hu,show -(d:ℝ)-2+2=-(d:ℝ) by ring,
      hwu,Real.div_rpow hv.le hu.le,div_eq_mul_inv,← Real.rpow_neg hu.le]
    calc
      _ = (u^(-(d:ℝ))*u^(-(-(d:ℝ)/2)))*v^(-(d:ℝ)/2) := by ring
      _ = _ := by rw [← Real.rpow_add hu]; congr 2; ring
  have he2 : -b*radiusSq x/w= -radiusSq x/v := by
    calc _ = -(b/w)*radiusSq x := by ring
      _ = _ := by rw [hbdiv]; ring
  have hexp : Real.exp (-radiusSq x)*Real.exp (exponent d p lam t (radiusSq x)) =
      u^(-(d:ℝ)/2)*v^(-(d:ℝ)/2)*Real.exp (-radiusSq x/v) := by
    unfold exponent
    change Real.exp (-radiusSq x)*Real.exp (-(d/2:ℝ)*(Real.log u+Real.log v)+radiusSq x*(1-1/v))=_
    rw [Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hv,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (u^(-(d:ℝ)-2)*u^2*w^(-(d:ℝ)/2)*Real.exp (-radiusSq x/v))*
        (radiusSq x/v^2+2*(d:ℝ)*lam*t/(u*v)) := by rw [hbr,he2]; ring
    _ = _ := by rw [hpow,← hexp]; dsimp [u,v]; ring


/-- Direct lower comparison against the precise integrand used by the
already checked endpoint and supercritical scalar Taylor estimates. -/
theorem actualQ_gauss_lower {d:ℕ} (p lam t:ℝ) (x:HeatSpace d) (ht:0< t) (hlam:0< lam) :
    ENNReal.ofReal (Real.exp (-radiusSq x)) *
      ENNReal.ofReal (Real.exp (exponent d p lam t (radiusSq x)) *
        (radiusSq x/(1+cParam lam*t)^2)) ≤ actualQ lam t (gaussInput d) x := by
  rw [actualQ_gauss_exact p lam t x ht hlam,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hs := radiusSq_nonneg x
  have hc := cParam_pos hlam.le
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end
end R245

-- FILE ActualGaussianShell
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

def gaussWeight1 (p z:ℝ) : ℝ := Real.exp (-p*z^2/2)
def gaussWeightMass1 (p:ℝ) : ℝ := Real.sqrt (2*Real.pi/p)
def gaussWeight {d:ℕ} (p:ℝ) (x:HeatSpace d) : ℝ := Real.exp (-p*radiusSq x/2)
def gaussWeightMass (p:ℝ) (d:ℕ) : ℝ := gaussWeightMass1 p ^ d

lemma gaussWeightMass_pos {p:ℝ} (hp:0< p) (d:ℕ) : 0< gaussWeightMass p d := by
  unfold gaussWeightMass gaussWeightMass1
  positivity

lemma gaussWeight1_pdf {p:ℝ} (hp:0< p) (z:ℝ) :
    gaussWeight1 p z=gaussWeightMass1 p*gaussianPDFReal 0 (NNReal.mk (p⁻¹) (by positivity)) z := by
  rw [gaussWeight1,gaussWeightMass1,gaussianPDFReal_def]
  simp only [NNReal.coe_mk,sub_zero]
  have hs : Real.sqrt (2*Real.pi/p)=Real.sqrt (2*Real.pi*p⁻¹) := by rw [div_eq_mul_inv]
  rw [hs,← mul_assoc,mul_inv_cancel₀ (by positivity : Real.sqrt (2*Real.pi*p⁻¹)≠0),one_mul]
  congr 1
  field_simp [ne_of_gt hp] <;> ring

lemma gaussWeight1_integrable {p:ℝ} (hp:0< p) (k:ℕ) :
    Integrable (fun z:ℝ=>z^k*gaussWeight1 p z) := by
  let v : ℝ≥0 := (NNReal.mk (p⁻¹) (by positivity))
  have hv:v≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [v] at hh; exact inv_ne_zero (ne_of_gt hp) hh
  have he (z:ℝ): z^k*gaussWeight1 p z=gaussWeightMass1 p*(gaussianPDFReal 0 v z*z^k) := by
    rw [gaussWeight1_pdf hp z]; dsimp [v]; ring
  simp_rw [he]
  apply Integrable.const_mul
  have hi : Integrable (fun z:ℝ=>z^k) (gaussianReal 0 v) :=
    integrable_pow_of_mem_interior_integrableExpSet (X:=fun z:ℝ=>z) (μ:=gaussianReal 0 v) (by simp) k
  rw [gaussianReal_of_var_ne_zero _ hv] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (Eventually.of_forall fun _=>gaussianPDF_lt_top)).1 hi
  simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hj

lemma gaussWeight1_mass {p:ℝ} (hp:0< p) : ∫ z,gaussWeight1 p z=gaussWeightMass1 p := by
  simp_rw [gaussWeight1_pdf hp]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ (by
    intro h; have hh:=congrArg NNReal.toReal h; change p⁻¹=0 at hh; exact inv_ne_zero (ne_of_gt hp) hh),mul_one]

lemma gaussWeight1_second {p:ℝ} (hp:0< p) :
    ∫ z,z^2*gaussWeight1 p z=gaussWeightMass1 p*p⁻¹ := by
  let v : ℝ≥0 := (NNReal.mk (p⁻¹) (by positivity))
  have hv:v≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [v] at hh; exact inv_ne_zero (ne_of_gt hp) hh
  have he (z:ℝ): z^2*gaussWeight1 p z=gaussWeightMass1 p*(gaussianPDFReal 0 v z*z^2) := by
    rw [gaussWeight1_pdf hp z]; dsimp [v]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=0) (v:=v) (f:=fun z:ℝ=>z^2) hv
  rw [gaussian_second] at hh
  simp only [smul_eq_mul,zero_pow (by norm_num:2≠0),zero_add] at hh
  rw [← hh]
  rfl

lemma gaussWeight1_fourth {p:ℝ} (hp:0< p) :
    ∫ z,z^4*gaussWeight1 p z=gaussWeightMass1 p*(3*(p⁻¹)^2) := by
  let v : ℝ≥0 := (NNReal.mk (p⁻¹) (by positivity))
  have hv:v≠0 := by intro h; have hh:=congrArg NNReal.toReal h; dsimp [v] at hh; exact inv_ne_zero (ne_of_gt hp) hh
  have he (z:ℝ): z^4*gaussWeight1 p z=gaussWeightMass1 p*(gaussianPDFReal 0 v z*z^4) := by
    rw [gaussWeight1_pdf hp z]; dsimp [v]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := integral_gaussianReal_eq_integral_smul (μ:=0) (v:=v) (f:=fun z:ℝ=>z^4) hv
  rw [gaussian_fourth_centered] at hh
  simp only [smul_eq_mul] at hh
  rw [← hh]
  rfl

lemma gaussWeight_factor {d:ℕ} (p:ℝ) (x:HeatSpace d) :
    gaussWeight p x=∏ i,gaussWeight1 p (x i) := by
  unfold gaussWeight gaussWeight1 radiusSq
  rw [← Real.exp_sum,← Finset.sum_div,← Finset.mul_sum]

lemma gaussWeight_integrable {d:ℕ} {p:ℝ} (hp:0< p) :
    Integrable (gaussWeight (d:=d) p) := by
  have he : gaussWeight (d:=d) p = (fun x=>∏ i,gaussWeight1 p (x i)) := funext (gaussWeight_factor p)
  rw [he]
  have h : Integrable (gaussWeight1 p) := (gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp)
  simpa [volume_pi] using Integrable.fin_nat_prod (fun _i:Fin d=>h)

lemma gaussWeight_mass {d:ℕ} {p:ℝ} (hp:0< p) :
    ∫ x:HeatSpace d,gaussWeight p x=gaussWeightMass p d := by
  simp_rw [gaussWeight_factor]
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin d) (gaussWeight1 p),gaussWeight1_mass hp,Fintype.card_fin]
  rfl

def centerSquare (p z:ℝ) : ℝ := z^2-p⁻¹

lemma centerSquare_integrable {p:ℝ} (hp:0< p) :
    Integrable (fun z=>centerSquare p z*gaussWeight1 p z) := by
  unfold centerSquare
  simp_rw [sub_mul]
  exact (gaussWeight1_integrable hp 2).sub
    ((gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp) |>.const_mul _)

lemma centerSquare_mean_zero {p:ℝ} (hp:0< p) :
    ∫ z,centerSquare p z*gaussWeight1 p z=0 := by
  unfold centerSquare
  simp_rw [sub_mul]
  rw [integral_sub (gaussWeight1_integrable hp 2)
    ((gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp) |>.const_mul _),
    integral_const_mul,gaussWeight1_second hp,gaussWeight1_mass hp]
  ring

lemma centerSquare_sq_integrable {p:ℝ} (hp:0< p) :
    Integrable (fun z=>centerSquare p z^2*gaussWeight1 p z) := by
  have he (z:ℝ) : centerSquare p z^2*gaussWeight1 p z=
      z^4*gaussWeight1 p z-(2*p⁻¹)*(z^2*gaussWeight1 p z)+(p⁻¹)^2*gaussWeight1 p z := by
    unfold centerSquare; ring
  simp_rw [he]
  exact ((gaussWeight1_integrable hp 4).sub ((gaussWeight1_integrable hp 2).const_mul _)).add
    ((gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp) |>.const_mul _)

lemma centerSquare_sq_mean {p:ℝ} (hp:0< p) :
    ∫ z,centerSquare p z^2*gaussWeight1 p z=2*(p⁻¹)^2*gaussWeightMass1 p := by
  have he (z:ℝ) : centerSquare p z^2*gaussWeight1 p z=
      z^4*gaussWeight1 p z-(2*p⁻¹)*(z^2*gaussWeight1 p z)+(p⁻¹)^2*gaussWeight1 p z := by
    unfold centerSquare; ring
  simp_rw [he]
  have h0 : Integrable (gaussWeight1 p) := (gaussWeight1_integrable hp 0).congr (Eventually.of_forall fun _=>by simp)
  let F : ℝ→ℝ := fun z=>z^4*gaussWeight1 p z
  let G : ℝ→ℝ := fun z=>(2*p⁻¹)*(z^2*gaussWeight1 p z)
  let H : ℝ→ℝ := fun z=>(p⁻¹)^2*gaussWeight1 p z
  have hF : Integrable F := gaussWeight1_integrable hp 4
  have hG : Integrable G := (gaussWeight1_integrable hp 2).const_mul _
  have hH : Integrable H := h0.const_mul _
  change (∫ z:ℝ,F z-G z+H z)=_
  calc
    _ = (∫ z:ℝ,(F-G) z+H z) := rfl
    _ = (∫ z:ℝ,(F-G) z)+(∫ z:ℝ,H z) := integral_add (hF.sub hG) hH
    _ = (∫ z:ℝ,F z)-(∫ z:ℝ,G z)+(∫ z:ℝ,H z) := by rw [show (∫ z:ℝ,(F-G) z)=(∫ z:ℝ,F z-G z) from rfl,integral_sub hF hG]
    _ = _ := by
      dsimp [F,G,H]
      rw [integral_const_mul,integral_const_mul,gaussWeight1_fourth hp,gaussWeight1_second hp,gaussWeight1_mass hp]
      ring

lemma centeredCross_factor {d:ℕ} (p:ℝ) (i j:Fin d) (x:HeatSpace d) :
    centerSquare p (x i)*centerSquare p (x j)*gaussWeight p x=
      ∏ k,(if k=i then centerSquare p (x k) else 1)*
        (if k=j then centerSquare p (x k) else 1)*gaussWeight1 p (x k) := by
  rw [gaussWeight_factor,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp

lemma centeredCross_integrable {d:ℕ} {p:ℝ} (hp:0< p) (i j:Fin d) :
    Integrable (fun x:HeatSpace d=>centerSquare p (x i)*centerSquare p (x j)*gaussWeight p x) := by
  simp_rw [centeredCross_factor]
  have hh (k:Fin d) : Integrable (fun z=>(if k=i then centerSquare p z else 1)*
    (if k=j then centerSquare p z else 1)*gaussWeight1 p z) := by
    by_cases hki:k=i <;> by_cases hkj:k=j
    · simp only [if_pos hki,if_pos hkj,← pow_two]
      exact centerSquare_sq_integrable hp
    · simp only [if_pos hki,if_neg hkj,mul_one]
      exact centerSquare_integrable hp
    · simp only [if_neg hki,if_pos hkj,one_mul]
      exact centerSquare_integrable hp
    · simp only [if_neg hki,if_neg hkj,one_mul]
      simpa using gaussWeight1_integrable hp 0
  simpa [volume_pi] using Integrable.fin_nat_prod hh

lemma centeredCross_integral {d:ℕ} {p:ℝ} (hp:0< p) (i j:Fin d) :
    ∫ x:HeatSpace d,centerSquare p (x i)*centerSquare p (x j)*gaussWeight p x=
      if i=j then 2*(p⁻¹)^2*gaussWeightMass p d else 0 := by
  simp_rw [centeredCross_factor]
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (fun k z=>(if k=i then centerSquare p z else 1)*
    (if k=j then centerSquare p z else 1)*gaussWeight1 p z)]
  by_cases hij:i=j
  · subst j
    simp only [if_pos rfl,if_true]
    have he (k:Fin d) : (∫ z:ℝ,(if k=i then centerSquare p z else 1)*(if k=i then centerSquare p z else 1)*gaussWeight1 p z)=
        if k=i then 2*(p⁻¹)^2*gaussWeightMass1 p else gaussWeightMass1 p := by
      by_cases hki:k=i
      · simp only [if_pos hki,← pow_two]
        exact centerSquare_sq_mean hp
      · simp [hki,gaussWeight1_mass hp]
    simp_rw [he]
    rw [← product_single_factor i,Finset.prod_const,Finset.card_univ,Fintype.card_fin,gaussWeightMass]
  · rw [if_neg hij]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hij,centerSquare_mean_zero hp]

lemma center_radius_sum {d:ℕ} (p:ℝ) (x:HeatSpace d) :
    radiusSq x-(d:ℝ)/p=∑ i,centerSquare p (x i) := by
  unfold radiusSq centerSquare
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]

lemma radius_variance_integrable {d:ℕ} {p:ℝ} (hp:0< p) :
    Integrable (fun x:HeatSpace d=>(radiusSq x-(d:ℝ)/p)^2*gaussWeight p x) := by
  simp_rw [center_radius_sum,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  exact integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>centeredCross_integrable hp i j

theorem radius_variance_integral {d:ℕ} {p:ℝ} (hp:0< p) :
    ∫ x:HeatSpace d,(radiusSq x-(d:ℝ)/p)^2*gaussWeight p x=
      2*(d:ℝ)/p^2*gaussWeightMass p d := by
  simp_rw [center_radius_sum,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>centeredCross_integrable hp i j)]
  simp_rw [integral_finsetSum _ (fun j _=>centeredCross_integrable hp _ j),centeredCross_integral hp]
  have he (i:Fin d) : (∑ j:Fin d,if i=j then 2*(p⁻¹)^2*gaussWeightMass p d else 0)=
      2*(p⁻¹)^2*gaussWeightMass p d := by simp [eq_comm]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow]
  ring

end
end R245

-- FILE ActualGaussianLower
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000

def gaussianShell (d:ℕ) (p:ℝ) : Set (HeatSpace d) :=
  {x | abs (radiusSq x-(d:ℝ)/p) ≤ (4/p)*Real.sqrt d}

lemma gaussianShell_measurable (d:ℕ) (p:ℝ) :
    MeasurableSet (gaussianShell d p) := by
  unfold gaussianShell radiusSq
  exact measurableSet_le (by fun_prop) (by fun_prop)

def gaussEnergyMeasure (d:ℕ) (p:ℝ) : Measure (HeatSpace d) :=
  volume.withDensity (fun x=>ENNReal.ofReal (gaussWeight p x))

lemma gaussWeight_measurable {d:ℕ} (p:ℝ) : Measurable (gaussWeight (d:=d) p) := by
  unfold gaussWeight radiusSq
  fun_prop

lemma gaussEnergyMeasure_mass (d:ℕ) {p:ℝ} (hp:0< p) :
    gaussEnergyMeasure d p univ=ENNReal.ofReal (gaussWeightMass p d) := by
  rw [gaussEnergyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussWeight_integrable hp) (Eventually.of_forall fun _=>(Real.exp_pos _).le),
    gaussWeight_mass hp]

lemma gaussEnergyMeasure_bad (d:ℕ) (hd:0< d) {p:ℝ} (hp:0< p) :
    gaussEnergyMeasure d p (gaussianShell d p)ᶜ≤
      ENNReal.ofReal (gaussWeightMass p d/8) := by
  let S:=gaussianShell d p
  let K:=p^2/(16*(d:ℝ))
  have hK : 0≤ K := by dsimp [K]; positivity
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  rw [gaussEnergyMeasure,withDensity_apply _ (gaussianShell_measurable d p).compl,
    ← lintegral_indicator (gaussianShell_measurable d p).compl]
  have hmono : (∫⁻ x:HeatSpace d,Sᶜ.indicator (fun x=>ENNReal.ofReal (gaussWeight p x)) x) ≤
    ∫⁻ x:HeatSpace d,ENNReal.ofReal (K*((radiusSq x-(d:ℝ)/p)^2*gaussWeight p x)) := by
    apply lintegral_mono
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_notMem (show x∉Sᶜ from by simpa using hx)]; exact bot_le
    · rw [indicator_of_mem (mem_compl hx)]
      have hdev : (4/p)*Real.sqrt d < abs (radiusSq x-(d:ℝ)/p) := lt_of_not_ge hx
      have hsq := pow_le_pow_left₀ (by positivity : 0≤(4/p)*Real.sqrt d) hdev.le 2
      rw [mul_pow,Real.sq_sqrt hdR.le,sq_abs] at hsq
      have h1 : 1≤ K*(radiusSq x-(d:ℝ)/p)^2 := by
        dsimp [K]
        have he : (4/p)^2*(d:ℝ)=16*d/p^2 := by ring
        rw [he] at hsq
        have hn : 0<16*(d:ℝ) := by positivity
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hn).2
        have hs := (div_le_iff₀ (sq_pos_of_pos hp)).1 hsq
        ring_nf at hs ⊢
        linarith
      apply ENNReal.ofReal_le_ofReal
      simpa [mul_assoc] using! mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  change _≤_ at hmono
  refine hmono.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((radius_variance_integrable (d:=d) hp).const_mul K)
    (Eventually.of_forall fun x=>mul_nonneg hK (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)),integral_const_mul,radius_variance_integral hp]
  congr 1
  dsimp [K]
  field_simp [ne_of_gt hp,ne_of_gt hdR]
  <;> ring

theorem gaussEnergyMeasure_shell (d:ℕ) (hd:0< d) {p:ℝ} (hp:0< p) :
    ENNReal.ofReal ((7/8:ℝ)*gaussWeightMass p d)≤ gaussEnergyMeasure d p (gaussianShell d p) := by
  let μ:=gaussEnergyMeasure d p
  let S:=gaussianShell d p
  have hmass:=gaussEnergyMeasure_mass d hp
  have hbad:=gaussEnergyMeasure_bad d hd hp
  have hsum : μ S+μ Sᶜ=μ univ:=measure_add_measure_compl (gaussianShell_measurable d p)
  have htop : μ univ≠⊤ := by change gaussEnergyMeasure d p univ≠⊤; rw [hmass]; exact ENNReal.ofReal_ne_top
  have hSfin := ne_top_of_le_ne_top htop (measure_mono (subset_univ S))
  have hBfin := ne_top_of_le_ne_top htop (measure_mono (subset_univ Sᶜ))
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hSfin hBfin,hmass,ENNReal.toReal_ofReal (gaussWeightMass_pos hp d).le] at hr
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  rw [ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity)] at hb
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hSfin).1
  rw [ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity)]
  change (μ Sᶜ).toReal≤_ at hb
  linarith

lemma gaussInput_energy (d:ℕ) {p:ℝ} (hp:0< p) :
    complexInputEnergy p (gaussInput d)=ENNReal.ofReal (gaussWeightMass p d) := by
  unfold complexInputEnergy
  have he (x:HeatSpace d) : ‖gaussInput d x‖ₑ^p=ENNReal.ofReal (gaussWeight p x) := by
    rw [← ofReal_norm,gaussInput_norm,ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le,← Real.exp_mul]
    unfold gaussWeight
    congr 1
    ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (gaussWeight_integrable hp)
    (Eventually.of_forall fun _=>(Real.exp_pos _).le),gaussWeight_mass hp]

lemma gaussInput_memLp (d:ℕ) {p:ℝ} (hp:0< p) :
    MemLp (gaussInput d) (ENNReal.ofReal p) volume := by
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (gaussInput_measurable d).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  change (complexInputEnergy p (gaussInput d))^(1/p:ℝ)<⊤
  rw [gaussInput_energy d hp]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

def ratioIntegrand (d:ℕ) (p lam R t:ℝ) : ℝ :=
  Real.exp (exponent d p lam t R)*(R/(1+cParam lam*t)^2)

lemma ratioIntegrand_nonneg (d:ℕ) (p lam R t:ℝ) (hR:0≤ R) :
    0≤ ratioIntegrand d p lam R t := by unfold ratioIntegrand; positivity

lemma ratioIntegrand_intervalIntegrable (d:ℕ) (p lam R a b:ℝ) (hlam:0≤ lam) (ha:0≤ a) (hab:a≤ b) :
    IntervalIntegrable (ratioIntegrand d p lam R) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  have htn:0≤ t:=ha.trans ht.1
  have hc:=cParam_pos hlam
  have h1:0<1+2*t := by positivity
  have h2:0<1+cParam lam*t := by positivity
  have hE := (hasDerivAt_exponent (d:=(d:ℝ)) (p:=p) (lam:=lam) (t:=t) (R:=R) h1 h2).continuousAt
  exact ((Real.continuous_exp.continuousAt.comp hE).mul
    (continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2) (pow_ne_zero 2 (ne_of_gt h2)))).continuousWithinAt

/-- Transfer a real actual Gaussian time-integral lower bound over a
positive-length subinterval to the actual L^p square density. -/
theorem square_gauss_from_ratio {d:ℕ} (p lam:ℝ) (x:HeatSpace d) (hp:0< p)
    (hlam:0< lam) {a b L:ℝ} (ha:0≤ a) (hab:a≤ b) (hL0:0≤ L)
    (hL:L≤∫ t in a..b,ratioIntegrand d p lam (radiusSq x) t) :
    ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
  have hi := ratioIntegrand_intervalIntegrable d p lam (radiusSq x) a b hlam.le ha hab
  have hI : IntervalIntegrable (ratioIntegrand d p lam (radiusSq x)) volume a b := hi
  have hR := radiusSq_nonneg x
  have hSet : Ioc a b⊆Ioi (0:ℝ) := fun t ht=>ha.trans_lt ht.1
  have hlow : ENNReal.ofReal (Real.exp (-radiusSq x))*ENNReal.ofReal L ≤
      ∫⁻ t in Ioi (0:ℝ),actualQ lam t (gaussInput d) x := by
    have hli : ENNReal.ofReal L ≤ ∫⁻ t in Ioc a b,ENNReal.ofReal (ratioIntegrand d p lam (radiusSq x) t) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.1 hI)
        (Eventually.of_forall fun t=>ratioIntegrand_nonneg d p lam _ t hR)]
      apply ENNReal.ofReal_le_ofReal
      rwa [← intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-radiusSq x))*
        (∫⁻ t in Ioc a b,ENNReal.ofReal (ratioIntegrand d p lam (radiusSq x) t)) := mul_le_mul_right hli _
      _ = ∫⁻ t in Ioc a b,ENNReal.ofReal (Real.exp (-radiusSq x))*ENNReal.ofReal (ratioIntegrand d p lam (radiusSq x) t) := by
        rw [lintegral_const_mul _ (by unfold ratioIntegrand exponent; fun_prop)]
      _ ≤ ∫⁻ t in Ioc a b,actualQ lam t (gaussInput d) x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact actualQ_gauss_lower p lam t x (ha.trans_lt ht.1) hlam
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hSet le_rfl) le_rfl
  unfold actualSquare
  rw [← ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
  have hh := ENNReal.rpow_le_rpow hlow (by positivity : 0≤ p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hL0 (by positivity),← Real.exp_mul] at hh
  have he : (-radiusSq x)*(p/2)= -p*radiusSq x/2 := by ring
  rw [he,mul_comm] at hh
  exact hh

/-- Gaussian shell integration and cancellation of its actual positive
Lp mass furnish the lower bound for every admissible operator constant. -/
theorem lower_of_shell_ratio {d:ℕ} (hd:0< d) {p lam L:ℝ} (hp:0< p) (hL0:0≤ L)
    (hpoint:∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p)
    {C:ℝ≥0∞} (hC:heatAdmissible d p lam C) (hfin:C≠⊤) :
    (7/8:ℝ)*L^(p/2)≤ C.toReal^p := by
  have htest := hC (gaussInput d) (gaussInput_memLp d hp)
  unfold squareOutputEnergy at htest
  rw [gaussInput_energy d hp] at htest
  let S:=gaussianShell d p
  have hmeas:=gaussianShell_measurable d p
  have hh : ENNReal.ofReal (L^(p/2))*gaussEnergyMeasure d p S≤
      ∫⁻ x:HeatSpace d,(actualSquare lam (gaussInput d) x)^p := by
    rw [gaussEnergyMeasure,withDensity_apply _ hmeas,← lintegral_const_mul _ ((gaussWeight_measurable p).ennreal_ofReal),
      ← lintegral_indicator hmeas]
    apply lintegral_mono
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]; exact hpoint x hx
    · rw [indicator_of_notMem hx]; exact bot_le
  have hs := mul_le_mul_right (gaussEnergyMeasure_shell d hd hp) (ENNReal.ofReal (L^(p/2)))
  have hfull := hs.trans (hh.trans htest)
  have htop : C^p*ENNReal.ofReal (gaussWeightMass p d)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hfin) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono htop hfull
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hL0 _),
    ENNReal.toReal_ofReal (by have := gaussWeightMass_pos hp d; positivity),
    ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (gaussWeightMass_pos hp d).le] at hr
  apply le_of_mul_le_mul_right (a:=gaussWeightMass p d) _ (gaussWeightMass_pos hp d)
  simpa [mul_assoc,mul_comm,mul_left_comm] using hr

/-- Critical actual Gaussian lower theorem, not a shell-data premise. -/
theorem actual_critical_lower {p:ℝ} (hp1:1< p) (hp2:p<2) :
    ∃ c:ℝ,0< c∧∀ d:ℕ,64≤ d→
      ENNReal.ofReal (c*(d:ℝ)^(1/4:ℝ))≤ actualOpNorm d p (lambdaStar p) := by
  let lam:=lambdaStar p
  let c:=cParam lam
  let Cp:=c*(4/p)+c^2*(2/p)
  let ci:=Real.exp (-Cp)/(2*p*(1+c)^2)
  let co:=(7/8:ℝ)^(1/p)*Real.sqrt ci
  have hp:0< p:=by linarith
  have hla:=lambdaStar_pos hp1 hp2
  have hc:0< c:=cParam_pos hla.le
  have hci:0< ci:=by dsimp [ci]; positivity
  have hco:0< co:=by dsimp [co]; positivity
  refine ⟨co,hco,?_⟩
  intro d hd
  have hdR : (64:ℝ)≤ d := by exact_mod_cast hd
  have hdpos : 0< d:=by omega
  have hdp : (0:ℝ)< d:=by exact_mod_cast hdpos
  let L:=ci*Real.sqrt d
  have hL:0≤ L:=by dsimp [L]; positivity
  have hpoint : ∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
    intro x hx
    apply square_gauss_from_ratio p lam x hp hla (a:=0) (b:=(d:ℝ)^(-(1/2:ℝ))) (by norm_num)
      (by positivity) hL
    exact critical_integral_lower hp1 hp2 hdR hx
  apply le_sInf
  intro C hC
  by_cases hfin:C=⊤
  · rw [hfin]; exact le_top
  · have h := lower_of_shell_ratio hdpos hp hL hpoint hC hfin
    have hreal := critical_ratio_lower hp hdp hci ENNReal.toReal_nonneg h
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal

theorem actual_supercritical_lower {p lam:ℝ} (hp1:1< p) (hp2:p<2) (hlam:lambdaStar p< lam) :
    ∃ c c':ℝ,0< c∧0< c'∧∃ D:ℕ,∀ d≥ D,
      ENNReal.ofReal (c*Real.exp (c'*(d:ℝ)))≤ actualOpNorm d p lam := by
  have hp:0< p:=by linarith
  have hla : 0< lam := (lambdaStar_pos hp1 hp2).trans hlam
  obtain ⟨t0,t1,α,D0,ht0,ht01,hα,hD0,hi⟩ := supercritical_integral_lower hp1 hp2 hlam
  let K:=(t1-t0)/(2*p*(1+cParam lam*t1)^2)
  have hcparam:=cParam_pos hla.le
  have hK:0< K:=by
    have ht1:=ht0.trans ht01
    dsimp [K]
    apply div_pos (sub_pos.mpr ht01)
    positivity
  let c:=(7/8:ℝ)^(1/p)*Real.sqrt K
  let c':=α/4
  refine ⟨c,c',by dsimp [c]; positivity,by dsimp [c']; positivity, Nat.ceil D0,?_⟩
  intro d hd
  have hD : D0≤(d:ℝ):=(Nat.le_ceil D0).trans (by exact_mod_cast hd)
  have hdpos : 0< d:=by have : (64:ℝ)≤ d:=hD0.trans hD; exact_mod_cast (show (0:ℝ)< d by linarith)
  have hd1 : (1:ℝ)≤ d:=by exact_mod_cast hdpos
  let L:=K*Real.exp ((α/2)*(d:ℝ))
  have hL:0≤ L:=by dsimp [L]; positivity
  have hpoint : ∀ x∈gaussianShell d p,ENNReal.ofReal (L^(p/2))*ENNReal.ofReal (gaussWeight p x)≤
      (actualSquare lam (gaussInput d) x)^p := by
    intro x hx
    apply square_gauss_from_ratio p lam x hp hla ht0.le ht01.le hL
    apply le_trans _ (hi d (radiusSq x) hD hx)
    have hh : (t1-t0)*(d:ℝ)/(2*p*(1+cParam lam*t1)^2)=K*d:=by dsimp [K]; ring
    rw [hh]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa [L] using le_mul_of_one_le_right hK.le hd1
  apply le_sInf
  intro C hC
  by_cases hf:C=⊤
  · rw [hf]; exact le_top
  · have h := lower_of_shell_ratio hdpos hp hL hpoint hC hf
    have hh := Real.rpow_le_rpow (by positivity : 0≤(7/8:ℝ)*L^(p/2)) h (by positivity : 0≤1/p)
    have he : ((7/8:ℝ)*L^(p/2))^(1/p)=c*Real.exp (c'*(d:ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL _),← Real.rpow_mul hL,
        show p/2*(1/p)=(1/2:ℝ) by field_simp [ne_of_gt hp] <;> ring]
      dsimp [L,c,c']
      rw [Real.mul_rpow hK.le (Real.exp_pos _).le,← Real.exp_mul]
      rw [← Real.sqrt_eq_rpow]
      rw [show α/2*(d:ℝ)*(1/2)=α/4*(d:ℝ) by ring]
      ring
    rw [he,← Real.rpow_mul ENNReal.toReal_nonneg,mul_one_div_cancel (ne_of_gt hp),Real.rpow_one] at hh
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hh

end
end R245
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json

end
