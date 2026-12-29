module
public import R532.ActualOSWQuantitativeFailure

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Explicit polynomial bounds for every numerical condition from
the two actual heavy-tube alternatives. All varying measure
constants are bounded by one common B ≥ 2. -/
theorem osw_numeric_of_master (n:ℕ){s t η e K C κ B g:ℝ}
    (hs:0 ≤ s) (hs1:s ≤ 1) (hst:s < t) (ht2:t ≤ 2) (hη:0 < η)
    (hK:0 < K) (hC:0 < C) (hκ:0 < κ) (hB:2 ≤ B)
    (hKB:K ≤ B) (hCB:C ≤ B) (hκB:1/κ ≤ B)
    (hg:0 < g) (hg1:g ≤ 14*η/(t-s)) (hg2:g ≤ t-s-3*η)
    (hg3:g ≤ 5*η/2) (hg4:g ≤ η) (hg5:g ≤ e-η) (hg6:g ≤ e-5*η)
    (hg7:g ≤ e-6*η-14*η/(t-s))
    (hLog:((n:ℝ)+3)^2*(rwScale 2 n)^(5*η/2) ≤ 1)
    (hMaster:(10^12:ℝ)*B^4*(rwScale 2 n)^g < 1):
    OSWCutoffNumeric n s t η e K C κ:=by
  let d:=rwScale 2 n
  have hd:=rwScale_pos (by norm_num : 0 < 2) n
  have hd1:=rwScale_le_one (by norm_num : 1 ≤ 2) n
  have hB1:1 ≤ B:=by linarith
  have hB0:0 < B:=by linarith
  have hpow (u:ℝ) (hu:g ≤ u):d^u ≤ d^g:=Real.rpow_le_rpow_of_exponent_ge hd hd1 hu
  have hP (a u:ℝ) (ha:0 ≤ a) (haB:a ≤ (10^12:ℝ)*B^4) (hu:g ≤ u):a*d^u < 1:=
    (mul_le_mul haB (hpow u hu) (Real.rpow_nonneg hd.le _) (by positivity)).trans_lt hMaster
  have hB4:∀k:ℕ,k ≤ 4 → B^k ≤ B^4:=fun k hk=>pow_le_pow_right₀ hB1 hk
  have hB' : B ≤ B^4:=by simpa using hB4 1 (by norm_num)
  have h3:(3:ℝ)^s ≤ 3:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hs1
  have h8:(8:ℝ)^s ≤ 8:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs1
  have h2:(2:ℝ)^t ≤ 4:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht2).trans_eq (by norm_num [Real.rpow_two])
  have h6:(6:ℝ)^(t-s) ≤ 36:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6) (by linarith : t-s ≤ 2)).trans_eq (by norm_num [Real.rpow_two])
  have hSep:24/κ+1 ≤ 25*B:=by
    rw [show (24:ℝ)/κ=24*(1/κ) by ring]
    linarith
  have hD:(12*K*3^s*(14*(24/κ+1))) ≤ 12600*B^2:=by
    calc
      _ ≤ 12*B*3*(14*(25*B)):=by
        gcongr
      _ = _:=by ring
  have hE:(102*K*8^s*C*2^t*6^(t-s)) ≤ 117504*B^2:=by
    calc
      _ ≤ 102*B*8*B*4*36:=by
        gcongr
      _ = _:=by ring
  have hDE:6*(12*K*3^s*(14*(24/κ+1)))*(102*K*8^s*C*2^t*6^(t-s)) ≤ (10^12:ℝ)*B^4:=by
    calc
      _ ≤ 6*(12600*B^2)*(117504*B^2):=by
        gcongr
      _ ≤ _:=by nlinarith [show 0 ≤ B^4 by positivity]
  have hDT:(4*K*3^s*(7*(24/κ+1))*K*8^s) ≤ 16800*B^3:=by
    calc
      _ ≤ 4*B*3*(7*(25*B))*B*8:=by
        gcongr
      _ = _:=by ring
  have hDT':(4*K*3^s*(7*(24/κ+1))*K*8^s) ≤ (10^12:ℝ)*B^4:=
    hDT.trans ((mul_le_mul_of_nonneg_left (hB4 3 (by norm_num)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  have hC':6*C ≤ (10^12:ℝ)*B^4:=by
    exact (mul_le_mul_of_nonneg_left (hCB.trans hB') (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hPrune:1+14*(24/κ+1) ≤ (10^12:ℝ)*B^4:=by
    have H:1+14*(24/κ+1) ≤ 351*B:=by linarith
    exact H.trans ((mul_le_mul_of_nonneg_left hB' (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  have hPoint:12600*C ≤ (10^12:ℝ)*B^4:=
    (mul_le_mul_of_nonneg_left (hCB.trans hB') (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have H:=hP 12 _ (by norm_num) (by nlinarith [show 1 ≤ B^4 from one_le_pow₀ hB1]) hg1
    linarith
  · have H:=hP (6*C) _ (by positivity) hC' hg2
    nlinarith
  · have hEq:((n:ℝ)+3)^2*d^(5*η)=(((n:ℝ)+3)^2*d^(5*η/2))*d^(5*η/2):=by
      rw [mul_assoc,←Real.rpow_add hd]
      congr 1 <;> congr 1 <;> ring
    change 6*(12*K*3^s*(14*(24/κ+1)))*(102*K*8^s*C*2^t*6^(t-s))*
      (((n:ℝ)+3)^2*d^(5*η)) < 1
    rw [hEq]
    have hcoef:0 ≤ 6*(12*K*3^s*(14*(24/κ+1)))*(102*K*8^s*C*2^t*6^(t-s)):=by positivity
    exact (mul_le_mul_of_nonneg_left (show (((n:ℝ)+3)^2*d^(5*η/2))*d^(5*η/2) ≤ d^(5*η/2) from
      (mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hd.le _)).trans_eq (one_mul _)) hcoef).trans_lt (hP _ _ hcoef hDE hg3)
  · exact (hP _ _ (by positivity) hPrune hg4).le
  · exact hP _ _ (by positivity) hPoint hg5
  · exact hP _ _ (by positivity) hDT' hg6
  · exact hP _ _ (by norm_num) (by nlinarith [show 1 ≤ B^4 from one_le_pow₀ hB1]) hg7

end
end R532
