module
public import R604.ActualGroupDimensionOne
public import R604.ActualTwoDimensionalTelescope
public import R604.ActualPreparedTwoDimensionalTelescope

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def groupScaleSquared (k N:ℕ):ℝ≥0∞:=
  if k=0 then 1 else if k=1 then (ENNReal.ofReal (Real.log (2+(N:ℝ))))^2
  else (N:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ))

theorem groupScaleSquared_mono_labels (k N N':ℕ)(h:N≤N'):
    groupScaleSquared k N≤groupScaleSquared k N':=by
  unfold groupScaleSquared
  split
  · rfl
  split
  · apply pow_le_pow_left' (ENNReal.ofReal_le_ofReal _) 2
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left h 2)
  · apply ENNReal.rpow_le_rpow (by exact_mod_cast h)
    have hk:2≤k:=by omega
    have hk':(2:ℝ)≤k:=by exact_mod_cast hk
    exact div_nonneg (by linarith) (by positivity)

theorem groupScaleSquared_dim_mono {k j N:ℕ}(hj:j≤k)(hN:1≤N):
    groupScaleSquared j N≤196*groupScaleSquared k N:=by
  have hN':1≤(N:ℝ):=by exact_mod_cast hN
  have hLog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith)
  have hLog2:1/2≤Real.log 2:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  by_cases hk0:k=0
  · have hj0:j=0:=by omega
    simp [groupScaleSquared,hk0,hj0]
  by_cases hk1:k=1
  · have hj0:j=0∨j=1:=by omega
    rcases hj0 with rfl|rfl
    · have hL:ENNReal.ofReal (1/2:ℝ)≤ENNReal.ofReal (Real.log (2+(N:ℝ))):=
        ENNReal.ofReal_le_ofReal (hLog2.trans (Real.log_le_log (by norm_num) (by linarith)))
      have hSq:=pow_le_pow_left' hL 2
      have H:(1:ℝ≥0∞)≤196*(ENNReal.ofReal (Real.log (2+(N:ℝ))))^2:=by
        calc
          (1:ℝ≥0∞)≤196*(ENNReal.ofReal (1/2:ℝ))^2:=by
            rw [←ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ)),
              ←ENNReal.ofReal_ofNat (n:=196),←ENNReal.ofReal_mul (by norm_num:0≤(196:ℝ))]
            simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)≤196*(1/2)^2)
          _≤_:=mul_le_mul' le_rfl hSq
      simpa [groupScaleSquared,hk1] using H
    · simp [groupScaleSquared,hk1]
      exact le_mul_of_one_le_left' (by norm_num)
  have hk:2≤k:=by omega
  have hk':(2:ℝ)≤k:=by exact_mod_cast hk
  have hExp:0≤((k:ℝ)-1)/(k:ℝ):=div_nonneg (by linarith) (by positivity)
  have hPow:1≤(N:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ)):=by
    exact ENNReal.one_rpow _ ▸ ENNReal.rpow_le_rpow (by exact_mod_cast hN) hExp
  by_cases hj0:j=0
  · rw [hj0]
    simp only [groupScaleSquared,hk0,hk1,if_false,if_true]
    exact hPow.trans (le_mul_of_one_le_left' (by norm_num))
  by_cases hj1:j=1
  · rw [hj1]
    have H:=pow_le_pow_left₀ hLog (twoDimensional_log_cost hN) 2
    have hPower:((N:ℝ)^(1/4:ℝ))^2=(N:ℝ)^(1/2:ℝ):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      norm_num
    rw [mul_pow,hPower] at H
    have hH:=ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_pow hLog,ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num:0≤(1/2:ℝ)),
      ENNReal.ofReal_natCast] at hH
    have hE:(1/2:ℝ)≤((k:ℝ)-1)/(k:ℝ):=(le_div_iff₀ (by positivity)).mpr (by linarith)
    simp only [groupScaleSquared,hk0,hk1,if_false,if_true,one_ne_zero]
    exact hH.trans (by norm_num only [ENNReal.ofReal_pow (by norm_num:0≤(14:ℝ)),ENNReal.ofReal_ofNat,pow_succ,pow_zero,one_mul];exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hE))
  have hj':(2:ℝ)≤j:=by exact_mod_cast (show 2≤j by omega)
  have hJ:(j:ℝ)≤k:=by exact_mod_cast hj
  have hE:((j:ℝ)-1)/(j:ℝ)≤((k:ℝ)-1)/(k:ℝ):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  simp only [groupScaleSquared,hk0,hk1,hj0,hj1,if_false]
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hE).trans (le_mul_of_one_le_left' (by norm_num))

end
end R604
