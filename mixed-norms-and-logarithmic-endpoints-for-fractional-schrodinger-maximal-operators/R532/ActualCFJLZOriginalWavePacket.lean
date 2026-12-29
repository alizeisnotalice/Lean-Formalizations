module
public import R532.ActualCFJLZSingleWavePacket
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def twoPi:ℝ:=2*Real.pi

theorem twoPi_pos:0 < twoPi:=by unfold twoPi; positivity

theorem twoPi_one_le:1 ≤ twoPi:=by unfold twoPi; linarith [Real.pi_gt_three]

def originalSingleWavePacket (q:LinePacket)(φ:ℝ→ℝ)(ν H y:ℝ)(z:Plane):ℂ:=
  (↑(twoPi*H)⁻¹:ℂ)*∫s,Complex.exp ((↑((z 0-y)*(ν+s/H)+z 1*φ (ν+s/H)):ℂ)*Complex.I)*q s

/-- Literal original convention, not an implicitly changed Fourier
normalization. -/
theorem originalSingleWavePacket_rescale (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain){ν H y:ℝ}(hν:|ν| ≤ 2)(hH:8 ≤ H)(z:Plane):
    originalSingleWavePacket q φ ν H y z=(↑twoPi⁻¹:ℂ)*
      singleWavePacket q hq φ hf ν H (y/twoPi) (planePair (z 0/twoPi) (z 1/twoPi)):=by
  rw [singleWavePacket_integral q hq hS φ hf hν hH]
  simp only [planePair_zero,planePair_one,originalSingleWavePacket,mul_inv_rev,Complex.ofReal_mul]
  rw [←mul_assoc,mul_comm (↑H⁻¹:ℂ) (↑twoPi⁻¹:ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  rw [linePhase_add]
  congr 2
  unfold twoPi
  push_cast
  field_simp [Real.pi_pos.ne']

theorem original_tube_scale_compare {W c:ℝ}(hW:0 < W)(hc:1 ≤ c)(v b:ℝ)(N:ℕ)(z:Plane):
    tubeWeight W v (b/c) N (planePair (z 0/c) (z 1/c)) ≤ c^N*tubeWeight W v b N z:=by
  have hcp:0 < c:=zero_lt_one.trans_le hc
  unfold tubeWeight
  simp only [planePair_zero,planePair_one]
  rw [show z 0/c+v*(z 1/c)-b/c=(z 0+v*z 1-b)/c by ring,abs_div,abs_of_pos hcp]
  have hh:1+|z 0+v*z 1-b|/W ≤ c*(1+|z 0+v*z 1-b|/c/W):=by
    rw [show c*(1+|z 0+v*z 1-b|/c/W)=c+|z 0+v*z 1-b|/W by field_simp [hcp.ne']]
    linarith
  have hpow:=pow_le_pow_left₀ (show 0 ≤ 1+|z 0+v*z 1-b|/W by positivity) hh N
  rw [mul_pow] at hpow
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa using hpow

theorem original_singleWavePacket_decay (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(N:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(ν H K W y b:ℝ),
      8 ≤ H → H ≤ K → W=K^2/H → |ν| ≤ 2 →
      (∀x∈phaseDomain,∀j:ℕ,2 ≤ j → j ≤ max 2 N → |iteratedDeriv j φ x| ≤ M) →
      b ≤ y → y ≤ b+W → ∀z:Plane,
      ‖originalSingleWavePacket q φ ν H y z‖ ≤ C/H*(1+|z 1|/K^2)^N*tubeWeight W (deriv φ ν) b N z:=by
  obtain ⟨C,hC,h⟩:=singleWavePacket_decay q hq hS hM N
  refine ⟨C*twoPi^N,mul_nonneg hC (pow_nonneg twoPi_pos.le _),?_⟩
  intro φ hf ν H K W y b hH hHK hWdef hν hDer hylo hyhi z
  have hHp:0 < H:=by linarith
  have hK:0 < K:=hHp.trans_le hHK
  have hW:0 < W:=by rw [hWdef]; positivity
  have hylo':b/twoPi ≤ y/twoPi:=div_le_div_of_nonneg_right hylo twoPi_pos.le
  have hyhi':y/twoPi ≤ b/twoPi+W:=by
    have hh:=div_le_div_of_nonneg_right hyhi twoPi_pos.le
    rw [add_div] at hh
    have hh':W/twoPi ≤ W:=(div_le_iff₀ twoPi_pos).2 (by nlinarith [mul_le_mul_of_nonneg_left twoPi_one_le hW.le])
    linarith
  let Z:=planePair (z 0/twoPi) (z 1/twoPi)
  have hh:=h φ hf ν H K W (y/twoPi) (b/twoPi) hH hHK hWdef hν hDer hylo' hyhi' Z
  have ht:1+|Z 1|/K^2 ≤ 1+|z 1|/K^2:=by
    unfold Z
    rw [planePair_one,abs_div,abs_of_pos twoPi_pos]
    have hz:|z 1|/twoPi ≤ |z 1|:=(div_le_iff₀ twoPi_pos).2 (by nlinarith [mul_le_mul_of_nonneg_left twoPi_one_le (abs_nonneg (z 1))])
    exact add_le_add_right (div_le_div_of_nonneg_right hz (sq_nonneg K)) _
  have hw:=original_tube_scale_compare hW twoPi_one_le (deriv φ ν) b N z
  rw [originalSingleWavePacket_rescale q hq hS φ hf hν hH]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr twoPi_pos.le)]
  have hsc:twoPi⁻¹ ≤ 1:= (inv_le_one₀ twoPi_pos).2 twoPi_one_le
  calc
    _ ≤ 1*‖singleWavePacket q hq φ hf ν H (y/twoPi) Z‖:=mul_le_mul_of_nonneg_right hsc (norm_nonneg _)
    _ ≤ _:=by
      rw [one_mul]
      apply hh.trans
      have hpow:=pow_le_pow_left₀ (show 0 ≤ 1+|Z 1|/K^2 by positivity) ht N
      calc
        _ ≤ (C/H*(1+|z 1|/K^2)^N)*(twoPi^N*tubeWeight W (deriv φ ν) b N z):=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (div_nonneg hC hHp.le)) hw
            (tubeWeight_pos hW _ _ _ _).le (by positivity)
        _ = _:=by ring

end
end R532.Decoupling
