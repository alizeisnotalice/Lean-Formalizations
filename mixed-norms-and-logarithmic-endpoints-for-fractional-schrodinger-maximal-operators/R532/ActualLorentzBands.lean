module
public import R532.ActualLorentzRankSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualRankValue {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(j:ℤ):ℝ:=
  actualQuantile μ f ((2:ℝ)^j)

def actualRankBand {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(j:ℤ):Set X:=
  {x|actualRankValue μ f (j+1)<‖f x‖∧‖f x‖≤actualRankValue μ f j}

theorem actualRankValue_antitone {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f):Antitone (actualRankValue μ f):=
  fun i j hij=>actualQuantile_antitone hf (by positivity) (zpow_le_zpow_right₀ (by norm_num) hij)

theorem actualRankBand_measurable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:Measurable f)(j:ℤ):MeasurableSet (actualRankBand μ f j):=
  (measurableSet_lt measurable_const hf.norm).inter (measurableSet_le hf.norm measurable_const)

theorem actualRankBand_mass {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f)(j:ℤ):μ (actualRankBand μ f j)≤actualDyadicWeight (j+1):=
  (measure_mono (show actualRankBand μ f j⊆{x|actualRankValue μ f (j+1)<‖f x‖} from fun x hx=>hx.1)).trans (actualQuantile_tail hf (by positivity))

theorem actualRankBand_unique {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f){x:X}{j k:ℤ}(hj:x∈actualRankBand μ f j)
    (hk:x∈actualRankBand μ f k):j=k:=by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact not_lt_of_ge (hk.2.trans (actualRankValue_antitone hf (show j+1≤k by omega))) hj.1
  · exact not_lt_of_ge (hj.2.trans (actualRankValue_antitone hf (show k+1≤j by omega))) hk.1

theorem actualTail_finite_of_memLp {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℂ}{p:ℝ}(hp:0<p)(hf:MemLp f (ENNReal.ofReal p) μ){t:ℝ}(ht:0<t):
    actualTail μ f t≠⊤:=by
  let e:ℝ≥0:=⟨t,ht.le⟩
  have he:e≠0:=ne_of_gt (show 0<e from ht)
  apply ne_top_of_le_ne_top (hf.meas_ge_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top he).ne
  exact measure_mono fun x hx=>hx.le

theorem actualRankValue_small {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p:ℝ}(hp:0<p)(hf:MemLp f (ENNReal.ofReal p) μ){t:ℝ}(ht:0<t):
    ∃j:ℤ,actualRankValue μ f j<t:=by
  have hF:=actualTail_finite_of_memLp hp hf (show 0<t/2 by positivity)
  obtain ⟨n,hn⟩:=((tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℝ) by norm_num)).eventually (eventually_gt_atTop ((actualTail μ f (t/2)).toReal))).exists
  have hB:actualTail μ f (t/2)≤ENNReal.ofReal ((2:ℝ)^(n:ℤ)):=by
    rw [←ENNReal.ofReal_toReal hF,zpow_natCast]
    exact ENNReal.ofReal_le_ofReal hn.le
  exact ⟨n,(actualQuantile_le (by positivity) hB).trans_lt (by linarith)⟩

theorem actualRankValue_ae_large {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f):∀ᵐx∂μ,∃j:ℤ,‖f x‖≤actualRankValue μ f j:=by
  rw [ae_iff]
  let E:Set X:={x|¬∃j:ℤ,‖f x‖≤actualRankValue μ f j}
  change μ E=0
  have hB(j:ℤ):μ E≤actualDyadicWeight j:=by
    refine (measure_mono (show E⊆{x|actualRankValue μ f j<‖f x‖} from ?_)).trans (actualQuantile_tail hf (by positivity))
    exact fun x hx=>lt_of_not_ge (fun h=>hx ⟨j,h⟩)
  by_contra hz
  have hfin:μ E≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB 0)
  have hP:0<(μ E).toReal:=ENNReal.toReal_pos hz hfin
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hP (show (1/2:ℝ)<1 by norm_num)
  have hC:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB (-(n:ℤ)))
  unfold actualDyadicWeight at hC
  rw [ENNReal.toReal_ofReal (by positivity),zpow_neg,zpow_natCast,←inv_pow] at hC
  exact (not_lt_of_ge hC) (by simpa [one_div] using hn)

theorem actualRankBand_ae_cover {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p:ℝ}(hp:0<p)(hf:MemLp f (ENNReal.ofReal p) μ):
    ∀ᵐx∂μ,0<‖f x‖→∃j:ℤ,x∈actualRankBand μ f j:=by
  have hv:=actualTailVanishing_of_memLp μ hp hf
  filter_upwards [actualRankValue_ae_large hv] with x hx ht
  obtain ⟨k,hk⟩:=actualRankValue_small hp hf ht
  have hB:∃k:ℤ,∀j,‖f x‖≤actualRankValue μ f j→j≤k:=by
    refine ⟨k,fun j hj=>le_of_not_gt fun H=>?_⟩
    exact not_lt_of_ge (hj.trans (actualRankValue_antitone hv H.le)) hk
  obtain ⟨j,hj,hmax⟩:=Int.exists_greatest_of_bdd hB hx
  refine ⟨j,lt_of_not_ge (fun H=>?_ ),hj⟩
  have HH:=hmax (j+1) H
  omega

/-- On all ranks to the left or right of k, the actual restricted power
integral is bounded by the corresponding geometric sum of sampled
rearrangement powers. These are inequalities for the actual measurable
input, not for an asserted model distribution. -/
theorem actualRank_high_power {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p a:ℝ}(hp:0<p)(ha:0<a)(hf:MemLp f (ENNReal.ofReal p) μ)(hm:Measurable f)(k:ℤ):
    ∫⁻x in {x|actualRankValue μ f k<‖f x‖},‖f x‖ₑ^a∂μ≤
      ∑'j:ℤ,if j<k then actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^a) else 0:=by
  have hv:=actualTailVanishing_of_memLp μ hp hf
  let H:Set X:={x|actualRankValue μ f k<‖f x‖}
  have hH:MeasurableSet H:=measurableSet_lt measurable_const hm.norm
  let F:ℤ→X→ℝ≥0∞:=fun j=>if j<k then (actualRankBand μ f j).indicator
    (fun x=>‖f x‖ₑ^a) else 0
  have hF:∀j,Measurable (F j):=by
    intro j
    unfold F
    split
    · exact (hm.enorm.pow_const _).indicator (actualRankBand_measurable hm j)
    · exact measurable_const
  have hcover:∀ᵐx∂μ,H.indicator (fun x=>‖f x‖ₑ^a) x≤∑'j,F j x:=by
    filter_upwards [actualRankBand_ae_cover hp hf] with x hx
    by_cases h:x∈H
    · rw [indicator_of_mem h]
      have hn:0<‖f x‖:=(actualQuantile_nonneg hv (by positivity : 0<(2:ℝ)^k)).trans_lt h
      obtain ⟨j,hj⟩:=hx hn
      have hjk:j<k:=lt_of_not_ge fun H=>not_lt_of_ge (hj.2.trans (actualRankValue_antitone hv H)) h
      have hEq:F j x=‖f x‖ₑ^a:=by simp [F,hjk,indicator_of_mem hj]
      rw [←hEq]
      exact le_tsum (fun j=>F j x) j
    · rw [indicator_of_notMem h];exact bot_le
  rw [←lintegral_indicator hH]
  refine (lintegral_mono_ae hcover).trans ?_
  rw [lintegral_tsum (fun j=>(hF j).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases h:j<k
  · simp only [F,h,if_true]
    rw [lintegral_indicator (actualRankBand_measurable hm j)]
    have he:(∫⁻x in actualRankBand μ f j,‖f x‖ₑ^a∂μ)≤
        ∫⁻_x in actualRankBand μ f j,ENNReal.ofReal ((actualRankValue μ f j)^a)∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (actualRankBand_measurable hm j)] with x hx
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx.2 ha.le)
    refine he.trans ?_
    rw [setLIntegral_const,mul_comm]
    exact mul_le_mul_left (actualRankBand_mass hv j) _
  · simp [F,h]

theorem actualRank_low_power {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p a:ℝ}(hp:0<p)(ha:0<a)(hf:MemLp f (ENNReal.ofReal p) μ)(hm:Measurable f)(k:ℤ):
    ∫⁻x in {x|‖f x‖≤actualRankValue μ f k},‖f x‖ₑ^a∂μ≤
      ∑'j:ℤ,if k≤j then actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^a) else 0:=by
  have hv:=actualTailVanishing_of_memLp μ hp hf
  let H:Set X:={x|‖f x‖≤actualRankValue μ f k}
  have hH:MeasurableSet H:=measurableSet_le hm.norm measurable_const
  let F:ℤ→X→ℝ≥0∞:=fun j=>if k≤j then (actualRankBand μ f j).indicator
    (fun x=>‖f x‖ₑ^a) else 0
  have hF:∀j,Measurable (F j):=by
    intro j
    unfold F
    split
    · exact (hm.enorm.pow_const _).indicator (actualRankBand_measurable hm j)
    · exact measurable_const
  have hcover:∀ᵐx∂μ,H.indicator (fun x=>‖f x‖ₑ^a) x≤∑'j,F j x:=by
    filter_upwards [actualRankBand_ae_cover hp hf] with x hx
    by_cases h:x∈H
    · rw [indicator_of_mem h]
      by_cases hn:0<‖f x‖
      · obtain ⟨j,hj⟩:=hx hn
        have hjk:k≤j:=le_of_not_gt fun H=>not_lt_of_ge (h.trans (actualRankValue_antitone hv (show j+1≤k by omega))) hj.1
        have hEq:F j x=‖f x‖ₑ^a:=by simp [F,hjk,indicator_of_mem hj]
        rw [←hEq]
        exact le_tsum (fun j=>F j x) j
      · have hz:f x=0:=norm_eq_zero.mp (le_antisymm (not_lt.mp hn) (norm_nonneg _))
        simp [hz,ENNReal.zero_rpow_of_pos ha]
    · rw [indicator_of_notMem h];exact bot_le
  rw [←lintegral_indicator hH]
  refine (lintegral_mono_ae hcover).trans ?_
  rw [lintegral_tsum (fun j=>(hF j).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases h:k≤j
  · simp only [F,h,if_true]
    rw [lintegral_indicator (actualRankBand_measurable hm j)]
    have he:(∫⁻x in actualRankBand μ f j,‖f x‖ₑ^a∂μ)≤
        ∫⁻_x in actualRankBand μ f j,ENNReal.ofReal ((actualRankValue μ f j)^a)∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (actualRankBand_measurable hm j)] with x hx
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx.2 ha.le)
    refine he.trans ?_
    rw [setLIntegral_const,mul_comm]
    exact mul_le_mul_left (actualRankBand_mass hv j) _
  · simp [F,h]

end
end R532
