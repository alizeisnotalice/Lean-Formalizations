module
public import R604.ActualConflictExpectedGroup
public import R604.ActualSamplingConcavity

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

/-- No measurability of a chosen grouping is needed: a pointwise
dominating scalar depends only on the measurable physical moment. -/
theorem conflict_group_pointwise_majorant {α γ:Type*}[DecidableEq γ]
    (G:Finset α)(C:Finset γ)(g:α→γ)(p:γ→ℝ≥0∞)(J:γ→ℕ)(m:α→ℕ)(K N:ℕ)
    (hMaps:∀i∈G,g i∈C)
    (hCount:∀c∈C,(comparisonGroup g G c).card≤K*J c)
    (hm:∀i∈G,1≤m i)(hMass:∑i∈G,m i≤N):
    (∑i∈G,p (g i)*(ENNReal.ofReal (Real.log (2+(m i:ℝ))))^2)≤
     192*(N:ℝ≥0∞)^(1/4:ℝ)*(K:ℝ≥0∞)^(3/4:ℝ)*
        (∑c∈C,(J c:ℝ≥0∞)*p c^(4/3:ℝ))^(3/4:ℝ):=by
  apply (conflict_log_holder G m (fun i=>p (g i)) hm).trans
  have hm':(∑i∈G,(m i:ℝ≥0∞))≤N:=by exact_mod_cast hMass
  have HP:=conflict_group_weight_sum G C g p J K (4/3:ℝ) hMaps hCount
  have HF:=mul_le_mul' (mul_le_mul' (le_rfl:(192:ℝ≥0∞)≤_) (ENNReal.rpow_le_rpow hm' (by norm_num:0≤(1/4:ℝ))))
    (ENNReal.rpow_le_rpow HP (by norm_num:0≤(3/4:ℝ)))
  apply HF.trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(3/4:ℝ))]
  ac_rfl

end
end R604
