module
public import R604.ActualConflictHolder

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem conflict_group_weight_sum {α γ:Type*}[DecidableEq γ]
    (G:Finset α)(C:Finset γ)(g:α→γ)(p:γ→ℝ≥0∞)(J:γ→ℕ)(K:ℕ)(a:ℝ)
    (hMaps:∀i∈G,g i∈C)(hCount:∀c∈C,(comparisonGroup g G c).card≤K*J c):
    ∑i∈G,(p (g i))^a≤(K:ℝ≥0∞)*∑c∈C,(J c:ℝ≥0∞)*p c^a:=by
  have H:∑i∈G,p (g i)^a=∑c∈C,(∑i∈comparisonGroup g G c,p (g i)^a):=
    (Finset.sum_fiberwise_of_maps_to hMaps (fun i=>p (g i)^a)).symm
  rw [H,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  have h:∀i∈comparisonGroup g G c,p (g i)^a=p c^a:=fun i hi=>by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul' _ le_rfl
  exact_mod_cast hCount c hc

/-- The original Hölder/Jensen group cost with the old conflict
probabilities and actual subdivision counts. This is a pointwise
finite grouping followed by expectation, not a presumed maximal
difference estimate. -/
theorem actual_conflict_expected_group_cost {Ω α γ:Type*}[MeasurableSpace Ω][DecidableEq γ]
    (μ:Measure Ω)[IsProbabilityMeasure μ]
    (G:Ω→Finset α)(C:Ω→Finset γ)(g:Ω→α→γ)(p:Ω→γ→ℝ≥0∞)
    (J:Ω→γ→ℕ)(m:Ω→α→ℕ)(K N r:ℕ)(B:ℝ≥0∞)(hB:B≠⊤)
    (hMaps:∀x,∀i∈G x,g x i∈C x)
    (hCount:∀x,∀c∈C x,(comparisonGroup (g x) (G x) c).card≤K*J x c)
    (hm:∀x,∀i∈G x,1≤m x i)
    (hMass:∀x,∑i∈G x,m x i≤N)
    (hQ:AEMeasurable (fun x=>∑c∈C x,(J x c:ℝ≥0∞)*p x c^(4/3:ℝ)) μ)
    (hMoment:(∫⁻x,∑c∈C x,(J x c:ℝ≥0∞)*p x c^(4/3:ℝ)∂μ)≤B*(r:ℝ≥0∞)^(2/3:ℝ)):
    (∫⁻x,∑i∈G x,p x (g x i)*(ENNReal.ofReal (Real.log (2+(m x i:ℝ))))^2∂μ)≤
      192*((K:ℝ≥0∞)*B)^(3/4:ℝ)*(N:ℝ≥0∞)^(1/4:ℝ)*(r:ℝ≥0∞)^(1/2:ℝ):=by
  let Q:=fun x=>∑c∈C x,(J x c:ℝ≥0∞)*p x c^(4/3:ℝ)
  let A:ℝ≥0∞:=192*(N:ℝ≥0∞)^(1/4:ℝ)*(K:ℝ≥0∞)^(3/4:ℝ)
  have H:∀x,(∑i∈G x,p x (g x i)*(ENNReal.ofReal (Real.log (2+(m x i:ℝ))))^2)≤A*(Q x)^(3/4:ℝ):=by
    intro x
    apply (conflict_log_holder (G x) (m x) (fun i=>p x (g x i)) (hm x)).trans
    have hm':(∑i∈G x,(m x i:ℝ≥0∞))≤N:=by exact_mod_cast hMass x
    have HP:=conflict_group_weight_sum (G x) (C x) (g x) (p x) (J x) K (4/3:ℝ) (hMaps x) (hCount x)
    have HF:=mul_le_mul' (mul_le_mul' (le_rfl:(192:ℝ≥0∞)≤_) (ENNReal.rpow_le_rpow hm' (by norm_num:0≤(1/4:ℝ))))
      (ENNReal.rpow_le_rpow HP (by norm_num:0≤(3/4:ℝ)))
    apply HF.trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(3/4:ℝ))]
    unfold A Q;ac_rfl
  apply (lintegral_mono H).trans
  rw [lintegral_const_mul' _ _ (by dsimp [A];finiteness)]
  have HJ:=conflict_three_quarter_jensen μ Q hQ
  apply (mul_le_mul' le_rfl (HJ.trans (ENNReal.rpow_le_rpow hMoment (by norm_num:0≤(3/4:ℝ))))).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(3/4:ℝ)),←ENNReal.rpow_mul,show (2/3:ℝ)*(3/4)=1/2 by norm_num,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(3/4:ℝ))]
  unfold A
  ac_rfl

end
end R604
