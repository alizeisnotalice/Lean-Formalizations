module
public import R532.ActualLorentzContinuous

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualRank_power {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p a:ℝ}(hp:0<p)(ha:0<a)(hf:MemLp f (ENNReal.ofReal p) μ)(hm:Measurable f):
    (∫⁻x,‖f x‖ₑ^a∂μ)≤∑'j:ℤ,actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^a):=by
  let H:Set X:={x|actualRankValue μ f 0<‖f x‖}
  have hH:MeasurableSet H:=measurableSet_lt measurable_const hm.norm
  have hEq:Hᶜ={x|‖f x‖≤actualRankValue μ f 0}:=by ext x;simp [H,not_lt]
  rw [←lintegral_add_compl _ hH,hEq]
  refine (add_le_add (actualRank_high_power hp ha hf hm 0) (actualRank_low_power hp ha hf hm 0)).trans_eq ?_
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro j
  by_cases hj:j<0
  · simp [hj,not_le_of_gt hj]
  · simp [hj,le_of_not_gt hj]

def actualLorentzRankEquiv:ℤ×Bool≃ℤ where
  toFun x:=if x.2 then 2-2*x.1 else 1-2*x.1
  invFun j:=((2-j)/2, if j%2=0 then true else false)
  left_inv x:=by
    cases x with
    | mk k b =>
      cases b <;> simp <;> omega
  right_inv j:=by
    dsimp
    by_cases h:j%2=0
    · simp [h];omega
    · simp [h];omega

theorem actualLorentzRankWeight_odd(k:ℤ): (2:ℝ)^(1-2*k)=2*actualLorentzRank k:=by
  unfold actualLorentzRank
  rw [sub_eq_add_neg,zpow_add₀ (by norm_num: (2:ℝ)≠0),zpow_one]
  congr 1
  congr 1
  omega

theorem actualLorentzRankWeight_even(k:ℤ): (2:ℝ)^(2-2*k)=4*actualLorentzRank k:=by
  rw [show 2-2*k=(1-2*k)+1 by omega,zpow_add₀ (by norm_num: (2:ℝ)≠0),
    actualLorentzRankWeight_odd,zpow_one]
  ring

theorem actualLorentzStrong_rank_sum {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hv:ActualTailVanishing μ f){p q:ℝ}(hp:1<p)(hq:0<q)(hqp:p≤q)
    (hRel:actualCrossingOutputInv p*q=1):
    (∑'j:ℤ,actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^q))≤
      16*(actualLorentzDiscrete μ f p)^(q/p):=by
  let w:ℤ→ℝ≥0∞:=fun k=>actualLorentzOutWeight p k*ENNReal.ofReal
      (actualQuantile μ f (2*actualLorentzRank k))
  have hp0:0<p:=zero_lt_one.trans hp
  have hW(k:ℤ):w k^q=ENNReal.ofReal (actualLorentzRank k)*ENNReal.ofReal
      ((actualQuantile μ f (2*actualLorentzRank k))^q):=by
    unfold w
    rw [actualLorentzOutWeight_eq,ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (actualLorentzRank_pos k).le _) hq.le,
      ENNReal.ofReal_rpow_of_nonneg (actualQuantile_nonneg hv (by have H:=actualLorentzRank_pos k;positivity)) hq.le,
      ←Real.rpow_mul (actualLorentzRank_pos k).le]
    unfold actualCrossingOutputInv at hRel
    rw [hRel,Real.rpow_one]
  have hOdd(k:ℤ):actualDyadicWeight ((1-2*k)+1)*ENNReal.ofReal
      ((actualRankValue μ f (1-2*k))^q)≤8*w k^q:=by
    rw [hW,actualRankValue,actualLorentzRankWeight_odd]
    unfold actualDyadicWeight
    rw [show (1-2*k+1)=(2-2*k) by omega,actualLorentzRankWeight_even,ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rw [mul_assoc]
    exact mul_le_mul_left (by norm_num : (4:ℝ≥0∞)≤8) _
  have hEven(k:ℤ):actualDyadicWeight ((2-2*k)+1)*ENNReal.ofReal
      ((actualRankValue μ f (2-2*k))^q)≤8*w k^q:=by
    rw [hW]
    have hQ:actualRankValue μ f (2-2*k)≤actualQuantile μ f (2*actualLorentzRank k):=by
      rw [actualRankValue,actualLorentzRankWeight_even]
      exact actualQuantile_antitone hv (by have H:=actualLorentzRank_pos k;positivity) (by have H:=actualLorentzRank_pos k;linarith)
    have hPower:ENNReal.ofReal ((actualRankValue μ f (2-2*k))^q)≤ENNReal.ofReal
        ((actualQuantile μ f (2*actualLorentzRank k))^q):=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (actualQuantile_nonneg hv (by positivity)) hQ hq.le)
    unfold actualDyadicWeight
    rw [zpow_add₀ (by norm_num: (2:ℝ)≠0),actualLorentzRankWeight_even,zpow_one,
      show 4*actualLorentzRank k*2=8*actualLorentzRank k by ring,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rw [mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right hPower _) _
  calc
    _ = ∑'j:ℤ×Bool,actualDyadicWeight ((actualLorentzRankEquiv j)+1)*
      ENNReal.ofReal ((actualRankValue μ f (actualLorentzRankEquiv j))^q):=
      (actualLorentzRankEquiv.tsum_eq _).symm
    _≤∑'j:ℤ×Bool,8*w j.1^q:=by
      apply ENNReal.tsum_le_tsum
      rintro ⟨k,j⟩
      cases j
      · exact hOdd k
      · exact hEven k
    _=16*(∑'k:ℤ,w k^q):=by
      rw [ENNReal.tsum_prod (f:=fun (k:ℤ) (_:Bool)=>8*w k^q)]
      simp only [tsum_fintype,Fintype.sum_bool,←two_mul,←mul_assoc]
      norm_num
      rw [ENNReal.tsum_mul_left]
    _≤_:=by
      have hP:0<p/q:=div_pos hp0 hq
      have hP1:p/q≤1:=(div_le_one hq).2 hqp
      have H:=actual_rpow_tsum_le (fun k=>w k^q) hP hP1
      have hEq(k:ℤ):(w k^q)^(p/q)=w k^p:=by
        rw [←ENNReal.rpow_mul,show q*(p/q)=p by field_simp]
      simp_rw [hEq] at H
      have HH:=ENNReal.rpow_le_rpow H (div_nonneg hq.le hp0.le)
      rw [←ENNReal.rpow_mul,show p/q*(q/p)=1 by field_simp,ENNReal.rpow_one] at HH
      exact mul_le_mul_right HH 16

theorem actualLorentzStrong {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p q:ℝ}(hp:1<p)(hq:0<q)(hqp:p≤q)(hRel:actualCrossingOutputInv p*q=1)
    (hf:MemLp f 2 μ)(hm:Measurable f):
    (∫⁻x,‖f x‖ₑ^q∂μ)≤16*(actualLorentzDiscrete μ f p)^(q/p):=by
  have hf':MemLp f (ENNReal.ofReal (2:ℝ)) μ:=by simpa using hf
  exact (actualRank_power (by norm_num:0<(2:ℝ)) hq hf' hm).trans
    (actualLorentzStrong_rank_sum (actualTailVanishing_of_memLp μ (by norm_num) hf') hp hq hqp hRel)

end
end R532
