module
public import R532.ActualLorentzQuantile
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualDyadicWeight (j:ℤ):ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^j)

theorem actualDyadicWeight_pos (j:ℤ):0<actualDyadicWeight j:=ENNReal.ofReal_pos.mpr (by positivity)

theorem actualDyadicWeight_le {j k:ℤ}(h:j≤k):actualDyadicWeight j≤actualDyadicWeight k:=
  ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) h)

theorem actualDyadicWeight_sub_nat (k:ℤ)(n:ℕ):
    actualDyadicWeight (k-(n:ℤ))=actualDyadicWeight k*(2⁻¹:ℝ≥0∞)^n:=by
  unfold actualDyadicWeight
  rw [zpow_sub₀ (by norm_num: (2:ℝ)≠0),zpow_natCast,div_eq_mul_inv,←inv_pow,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ))]
  norm_num

def actualDyadicBelowEquiv (k:ℤ):ℕ≃{j:ℤ//j≤k} where
  toFun n:=⟨k-(n:ℤ),by omega⟩
  invFun j:=(k-j.val).toNat
  left_inv n:=by simp
  right_inv j:=by apply Subtype.ext;dsimp;omega

theorem actualDyadicBelow_sum (k:ℤ):(∑'j:{j:ℤ//j≤k},actualDyadicWeight j.val)=2*actualDyadicWeight k:=by
  rw [←(actualDyadicBelowEquiv k).tsum_eq]
  simp only [actualDyadicBelowEquiv,Equiv.coe_fn_mk,actualDyadicWeight_sub_nat]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_comm]

theorem actualDyadicFinite_sum_le (s:Finset ℤ)(m:ℝ≥0∞)(h:∀j∈s,actualDyadicWeight j≤m):
    (∑j∈s,actualDyadicWeight j)≤2*m:=by
  by_cases hs:s.Nonempty
  · let k:=s.max' hs
    have hk: k∈s:=Finset.max'_mem s hs
    have hsub:∀j∈s,j≤k:=fun j hj=>Finset.le_max' s j hj
    let e: {j:ℤ//j∈s} → {j:ℤ//j≤k}:=fun j=>⟨j.val,hsub j.val j.property⟩
    have he:Function.Injective e:=fun j l hj=>Subtype.ext (congrArg (fun z:{j:ℤ//j≤k}=>z.val) hj)
    rw [←Finset.tsum_subtype]
    refine (ENNReal.tsum_comp_le_tsum_of_injective he (fun z:{j:ℤ//j≤k}=>actualDyadicWeight z.val)).trans ?_
    rw [actualDyadicBelow_sum]
    exact mul_le_mul_right (h k hk) 2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem actualDyadicIndicator_sum_le (P:ℤ→Prop)[DecidablePred P](m:ℝ≥0∞)
    (h:∀j,P j→actualDyadicWeight j≤m):
    (∑'j:ℤ,if P j then actualDyadicWeight j else 0)≤2*m:=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [←Finset.sum_filter]
  exact actualDyadicFinite_sum_le _ m (fun j hj=>h j (Finset.mem_filter.mp hj).2)

/-- The sampled genuine decreasing rearrangement has its exact Lp power
sum controlled by the original power integral. This proof uses layer cake,
not abstract interpolation. -/
theorem actualDyadicQuantile_power_sum {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℂ}(hf:Measurable f)(hv:ActualTailVanishing μ f){p:ℝ}(hp:0<p):
    (∑'j:ℤ,actualDyadicWeight j*ENNReal.ofReal ((actualQuantile μ f ((2:ℝ)^j))^p))
      ≤2*∫⁻ x,‖f x‖ₑ^p∂μ:=by
  let d:ℤ→ℝ:=fun j=>actualQuantile μ f ((2:ℝ)^j)
  have hd j:0≤d j:=actualQuantile_nonneg hv (by positivity)
  let H:ℤ→ℝ→ℝ≥0∞:=fun j=> (Iio ((d j)^p)).indicator (fun _=>actualDyadicWeight j)
  have hH:∀j,Measurable (H j):=fun j=>measurable_const.indicator measurableSet_Iio
  have hI(j):∫⁻t in Ioi (0:ℝ),H j t=actualDyadicWeight j*ENNReal.ofReal (d j^p):=by
    dsimp[H]
    rw [lintegral_indicator measurableSet_Iio]
    rw [Measure.restrict_restrict measurableSet_Iio,lintegral_const]
    rw [Measure.restrict_apply_univ]
    rw [show Iio (d j^p)∩Ioi 0=Ioo 0 (d j^p) by ext x; simp [and_comm],Real.volume_Ioo,sub_zero]
  calc
    (∑'j:ℤ,actualDyadicWeight j*ENNReal.ofReal (d j^p))=∫⁻t in Ioi (0:ℝ),∑'j,H j t:=by
      rw [lintegral_tsum (fun j=>(hH j).aemeasurable)]
      simp_rw [hI]
    _≤∫⁻t in Ioi (0:ℝ),2*μ {x|t<‖f x‖^p}:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0<t at ht
      have hP(j:ℤ)(hj:t<d j^p):actualDyadicWeight j≤μ {x|t<‖f x‖^p}:=by
        have ha:0≤t^(1/p):=Real.rpow_nonneg ht.le _
        have hq:t^(1/p)<d j:=by
          rw [one_div]
          exact (Real.rpow_lt_rpow ht.le hj (inv_pos.mpr hp)).trans_eq (Real.rpow_rpow_inv (hd j) hp.ne')
        have hq':actualDyadicWeight j<actualTail μ f (t^(1/p)):=actualQuantile_pos_threshold ha hq
        have he:{x|t^(1/p)<‖f x‖}⊆{x|t<‖f x‖^p}:=by
          intro x hx
          change t^(1/p)<‖f x‖ at hx
          change t<‖f x‖^p
          have hM:=Real.rpow_lt_rpow ha hx hp
          rwa [one_div,Real.rpow_inv_rpow ht.le hp.ne'] at hM
        exact hq'.le.trans (measure_mono he)
      exact actualDyadicIndicator_sum_le (fun j=>t<d j^p) _ hP
    _=2*∫⁻x,‖f x‖ₑ^p∂μ:=by
      have hMeas:Measurable (fun t:ℝ=>μ {x|t<‖f x‖^p}):=
        (show Antitone (fun t:ℝ=>μ {x|t<‖f x‖^p}) from fun a b hab=>measure_mono fun x hx=>lt_of_le_of_lt hab hx).measurable
      rw [lintegral_const_mul _ hMeas]
      congr 1
      rw [←lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) p)
        (hf.norm.pow_const p).aemeasurable]
      apply lintegral_congr
      intro x
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

end
end R532
