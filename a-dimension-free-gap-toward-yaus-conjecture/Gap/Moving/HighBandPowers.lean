module

public import Gap.Moving.Scale
public import Mathlib.Tactic

@[expose] public noncomputable section

namespace YauGap.Moving

/-- High levels beyond the localization threshold have this logarithmic
separation from any fixed central endpoint. -/
theorem high_band_log_gap {s t C v : ℝ} (hs : 0 < s) (ht : 0 < t) (hC : 0 < C)
    (hv : (t^18)⁻¹ ≤ v/s) :
    18*(-Real.log t)-Real.log C ≤ Real.log v-Real.log (C*s) := by
  have hl : 0 < (t^18)⁻¹ := inv_pos.mpr (pow_pos ht _)
  have hr := hl.trans_le hv
  have hV : 0 < v := by simpa using (lt_div_iff₀ hs).mp hr
  have h := Real.log_le_log hl hv
  rw [Real.log_inv,Real.log_pow,Real.log_div hV.ne' hs.ne'] at h
  rw [Real.log_mul hC.ne' hs.ne']
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

/-- For a high source the short-time Gaussian has any prescribed
power of t, plus the two powers of l/t needed at the zero endpoint. -/
theorem short_high_band_power {t l B : ℝ} {N : ℕ}
    (ht : 0 < t) (hl : 0 < l) (hlt : l ≤ t)
    (hN : (10^9 : ℝ)*((N : ℝ)+1) ≤ -Real.log t) (hB : 15*(-Real.log t) ≤ B) :
    Real.exp (-(B^2*t/(245760000*l))) ≤ t^N*(l/t)^2 := by
  let L := -Real.log t
  let z := t/l
  let c : ℝ := 245760000
  have hNz : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hL : 1 ≤ L := by change _ ≤ L at hN; linarith only [hN,hNz]
  change 15*L ≤ B at hB
  have hZ : 1 ≤ z := (one_le_div hl).mpr hlt
  have hZ₀ := zero_lt_one.trans_le hZ
  have h₁ : (N:ℝ)*L+2 ≤ B^2/c := by
    have hBs := pow_le_pow_left₀ (show 0 ≤ 15*L by positivity) hB 2
    apply (le_div_iff₀ (by dsimp [c]; norm_num : 0 < c)).mpr
    have h₂ := mul_le_mul_of_nonneg_right hN (show 0 ≤ L from zero_le_one.trans hL)
    dsimp only [c]
    nlinarith only [h₂,hBs,hL,mul_nonneg hNz (zero_le_one.trans hL : 0 ≤ L)]
  have hlog : Real.log z ≤ z-1 := Real.log_le_sub_one_of_pos hZ₀
  have hNL := mul_nonneg hNz (zero_le_one.trans hL)
  have h₂ : (N:ℝ)*L+2*Real.log z ≤ (B^2/c)*z := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ hZ₀.le
    nlinarith only [h₃,hlog,mul_nonneg hNL (show 0 ≤ z-1 from sub_nonneg.mpr hZ)]
  have hzEq : z⁻¹ = l/t := by dsimp only [z]; rw [inv_div]
  have hR : t^N*(l/t)^2 = Real.exp (-((N:ℝ)*L+2*Real.log z)) := by
    rw [show -((N:ℝ)*L+2*Real.log z) = (N:ℝ)*Real.log t+2*(-Real.log z) by dsimp [L]; ring,
      Real.exp_add,Real.exp_natCast_mul,Real.exp_log ht,
      show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_neg,Real.exp_log hZ₀,hzEq]
  rw [hR]
  apply Real.exp_le_exp.mpr
  have hE : B^2*t/(245760000*l) = (B^2/c)*z := by dsimp only [c,z]; ring
  rw [hE]
  exact neg_le_neg h₂

/-- The moving upper heat cutoff loses at most 12 logarithmic units
per unit of -log t. The remaining three units suffice for any power. -/
theorem middle_high_band_power {t l B : ℝ} {N : ℕ}
    (ht : 0 < t) (hl : 0 < l) (hlT : l ≤ cutoffTime t)
    (hN : (10^9 : ℝ)*((N : ℝ)+1) ≤ -Real.log t) (hB : 15*(-Real.log t) ≤ B) :
    Real.exp (-(max 0 (B-144*Real.log (l/t))^2/983040000)) ≤ t^N := by
  let L := -Real.log t
  have hNz : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hL : 1 ≤ L := by change _ ≤ L at hN; linarith only [hN,hNz]
  have hlog := Real.log_le_log hl hlT
  rw [cutoffTime,Real.log_rpow ht] at hlog
  have h₁ : 144*Real.log (l/t) ≤ 12*L := by
    rw [Real.log_div hl.ne' ht.ne']
    dsimp only [L]
    linarith only [hlog]
  let d := max 0 (B-144*Real.log (l/t))
  have hd : 3*L ≤ d := by
    have h := le_max_right 0 (B-144*Real.log (l/t))
    change 15*L ≤ B at hB
    linarith only [h,h₁,hB]
  have hd₂ := pow_le_pow_left₀ (show 0 ≤ 3*L by positivity) hd 2
  have hN' := mul_le_mul_of_nonneg_right hN (show 0 ≤ L from zero_le_one.trans hL)
  have hE : (N:ℝ)*L ≤ d^2/983040000 :=
    (le_div_iff₀ (by norm_num : (0:ℝ)<983040000)).mpr
      (by nlinarith only [hd₂,hN',mul_nonneg hNz (zero_le_one.trans hL : 0 ≤ L)])
  have hR : t^N = Real.exp (-((N:ℝ)*L)) := by
    rw [show -((N:ℝ)*L) = (N:ℝ)*Real.log t by dsimp only [L]; ring,Real.exp_natCast_mul,Real.exp_log ht]
  rw [hR]
  exact Real.exp_le_exp.mpr (neg_le_neg hE)

end YauGap.Moving
