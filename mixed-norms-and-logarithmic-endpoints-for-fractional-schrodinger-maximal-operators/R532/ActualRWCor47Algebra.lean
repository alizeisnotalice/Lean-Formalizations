module
public import R532.ActualRWMaxSplit

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwCor47_minimum {δ η s t A B P M c:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hs:0≤ s)(hst:s≤ t)(ht:t≤2-s)
    (hA:1≤ A)(hB:1≤ B)(hP:0≤ P)(hM:0≤ M)(hc:0≤ c)
    (hc₁:c≤1/A)(hc₂:c≤ Real.sqrt (1/A)*Real.sqrt (1/B))(hc₃:c≤1)
    (hp:(1/A)*δ^(-t)≤ P)(hm:(1/B)*δ^(η^2-s)≤ M):
    c*δ^(-(s+t)/2+η^2/2)*M≤ rwProp46Minimum P M δ:= by
  have hA0:0< A:= zero_lt_one.trans_le hA
  have hB0:0< B:= zero_lt_one.trans_le hB
  unfold rwProp46Minimum
  apply le_min
  · have hExp: -t≤-(s+t)/2+η^2/2:= by nlinarith [sq_nonneg η]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hc₁
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (Real.rpow_nonneg hδ.le _) (by positivity)).trans hp) hM
  · apply le_min
    · have hPs:Real.sqrt (1/A)*δ^(-t/2)≤ Real.sqrt P:= by
        have H:= Real.sqrt_le_sqrt hp
        rwa [Real.sqrt_mul (by positivity : 0≤1/A),Real.sqrt_eq_rpow (δ^(-t)),←Real.rpow_mul hδ.le,
          show -t*(1/2)=-t/2 by ring] at H
      have hMs:Real.sqrt (1/B)*δ^((η^2-s)/2)≤ Real.sqrt M:= by
        have H:= Real.sqrt_le_sqrt hm
        rwa [Real.sqrt_mul (by positivity : 0≤1/B),Real.sqrt_eq_rpow (δ^(η^2-s)),←Real.rpow_mul hδ.le,
          show (η^2-s)*(1/2)=(η^2-s)/2 by ring] at H
      calc
        _≤(Real.sqrt (1/A)*Real.sqrt (1/B))*δ^(-(s+t)/2+η^2/2)*M:= mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₂ (Real.rpow_nonneg hδ.le _)) hM
        _=(Real.sqrt (1/A)*δ^(-t/2))*M*(Real.sqrt (1/B)*δ^((η^2-s)/2)):= by
          rw [show -(s+t)/2+η^2/2=-t/2+(η^2-s)/2 by ring,Real.rpow_add hδ];ring
        _≤ _:= mul_le_mul (mul_le_mul_of_nonneg_right hPs hM) hMs (by positivity) (by positivity)
    · have hExp: -1≤-(s+t)/2+η^2/2:= by nlinarith [sq_nonneg η]
      calc
        _≤1*δ^(-1:ℝ)*M:= mul_le_mul_of_nonneg_right
          (mul_le_mul hc₃ (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (Real.rpow_nonneg hδ.le _) zero_le_one) hM
        _= M/δ:= by rw [one_mul,Real.rpow_neg_one];ring

theorem rwCor47_rowmass {δ s C M η B:ℝ}(hδ:0<δ)(hC:0≤ C)(hM:0≤ M)(hB:0< B)
    (hCb:C≤ B*δ^(-η^2))(hm:1≤ C*δ^s*M):
    (1/B)*δ^(η^2-s)≤ M:= by
  have H:= hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb (Real.rpow_nonneg hδ.le _)) hM)
  rw [mul_assoc B,←Real.rpow_add hδ] at H
  have HH:(1:ℝ)/(B*δ^(-η^2+s))≤M:=(div_le_iff₀ (show 0<B*δ^(-η^2+s) by positivity)).2 (H.trans_eq (by ring))
  have he:(1:ℝ)/(B*δ^(-η^2+s))=(1/B)*δ^(η^2-s):= by
    rw [show η^2-s=-(-η^2+s) by ring,Real.rpow_neg hδ.le]
    field_simp [hB.ne', (Real.rpow_pos_of_pos hδ (-η^2+s)).ne']
  rwa [he] at HH

end
end R532
