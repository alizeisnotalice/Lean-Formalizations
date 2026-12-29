module
public import R532.ActualLorentzConvolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualLorentzAtom {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(p:ℝ)(j:ℤ):ℝ≥0∞:=
  (actualDyadicWeight j)^(1/p)*ENNReal.ofReal (actualRankValue μ f j)

def actualLorentzWeight (p a:ℝ)(l:ℤ):ℝ≥0∞:=
  ENNReal.ofReal ((2:ℝ)^((l:ℝ)*(1/a-1/p)))

def actualLorentzScale (p a:ℝ)(k:ℤ):ℝ≥0∞:=
  ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)*(1/a-1/p)))

def actualLorentzHighWeight (p a:ℝ)(l:ℤ):ℝ≥0∞:=
  if l<0 then actualLorentzWeight p a l else 0

def actualLorentzLowWeight (p a:ℝ)(l:ℤ):ℝ≥0∞:=
  if 0≤l then actualLorentzWeight p a l else 0

theorem actualLorentzAtom_power {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:Measurable f)(hv:ActualTailVanishing μ f){p:ℝ}(hp:0<p):
    (∑'j:ℤ,(actualLorentzAtom μ f p j)^p)≤2*∫⁻x,‖f x‖ₑ^p∂μ:=by
  refine le_trans ?_ (actualDyadicQuantile_power_sum hf hv hp)
  apply ENNReal.tsum_le_tsum
  intro j
  unfold actualLorentzAtom actualRankValue
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp,
    ENNReal.rpow_one,ENNReal.ofReal_rpow_of_nonneg (actualQuantile_nonneg hv (by positivity)) hp.le]

theorem actualLorentzScale_atom {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hv:ActualTailVanishing μ f){p a:ℝ}(hp:0<p)(ha:0<a)(j k:ℤ):
    actualLorentzScale p a k*
      (actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^a))^(1/a)=
      ENNReal.ofReal ((2:ℝ)^(1/a))*actualLorentzWeight p a (j-k)*actualLorentzAtom μ f p j:=by
  have hR:0≤actualRankValue μ f j:=actualQuantile_nonneg hv (by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ha.le),
    ←ENNReal.ofReal_rpow_of_nonneg hR ha.le,←ENNReal.rpow_mul,
    show a*(1/a)=1 by field_simp,ENNReal.rpow_one]
  unfold actualLorentzScale actualLorentzWeight actualLorentzAtom actualDyadicWeight
  rw [ENNReal.ofReal_rpow_of_nonneg (show 0≤(2:ℝ)^(j+1) by positivity) (one_div_nonneg.mpr ha.le),
    ENNReal.ofReal_rpow_of_nonneg (show 0≤(2:ℝ)^j by positivity) (one_div_nonneg.mpr hp.le)]
  have he:((2:ℝ)^(j+1))^(1/a)=(2:ℝ)^(((j:ℝ)+1)*(1/a)):=by
    rw [←Real.rpow_intCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),Int.cast_add,Int.cast_one]
  have he':((2:ℝ)^j)^(1/p)=(2:ℝ)^((j:ℝ)*(1/p)):=by
    rw [←Real.rpow_intCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
  rw [he,he']
  have heq:ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)*(1/a-1/p)))*
      ENNReal.ofReal ((2:ℝ)^(((j:ℝ)+1)*(1/a)))=
      ENNReal.ofReal ((2:ℝ)^(1/a))*ENNReal.ofReal ((2:ℝ)^((↑(j-k):ℝ)*(1/a-1/p)))*
        ENNReal.ofReal ((2:ℝ)^((j:ℝ)*(1/p))):=by
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp_rw [←Real.rpow_add (by norm_num:0<(2:ℝ))]
    congr 1
    push_cast
    ring
  rw [←mul_assoc,heq,mul_assoc _ (ENNReal.ofReal ((2:ℝ)^((j:ℝ)*(1/p)))) _]

theorem actualLorentz_high_norm {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p a:ℝ}(hp:0<p)(ha:1<a)(hf:MemLp f (ENNReal.ofReal p) μ)(hm:Measurable f)(k:ℤ):
    actualLorentzScale p a k*
      (∫⁻x in {x|actualRankValue μ f k<‖f x‖},‖f x‖ₑ^a∂μ)^(1/a)≤
      ENNReal.ofReal ((2:ℝ)^(1/a))*(∑'j:ℤ,actualLorentzHighWeight p a (j-k)*actualLorentzAtom μ f p j):=by
  let b:ℤ→ℝ≥0∞:=fun j=>if j<k then actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^a) else 0
  have hA:0<a:=zero_lt_one.trans ha
  have H:=ENNReal.rpow_le_rpow (actualRank_high_power hp hA hf hm k) (one_div_nonneg.mpr hA.le)
  refine mul_le_mul_right (H.trans (actual_rpow_tsum_le b (one_div_pos.mpr hA) ((div_le_one hA).2 ha.le))) _ |>.trans_eq ?_
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hj:j<k
  · simp only [b,hj,ite_true,actualLorentzHighWeight,show j-k<0 by omega]
    exact (actualLorentzScale_atom (actualTailVanishing_of_memLp μ hp hf) hp hA j k).trans (by rw [mul_assoc])
  · simp [b,hj,actualLorentzHighWeight,show ¬j-k<0 by omega,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hA),hA]

theorem actualLorentz_low_norm {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p a:ℝ}(hp:0<p)(ha:1<a)(hf:MemLp f (ENNReal.ofReal p) μ)(hm:Measurable f)(k:ℤ):
    actualLorentzScale p a k*
      (∫⁻x in {x|‖f x‖≤actualRankValue μ f k},‖f x‖ₑ^a∂μ)^(1/a)≤
      ENNReal.ofReal ((2:ℝ)^(1/a))*(∑'j:ℤ,actualLorentzLowWeight p a (j-k)*actualLorentzAtom μ f p j):=by
  let b:ℤ→ℝ≥0∞:=fun j=>if k≤j then actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue μ f j)^a) else 0
  have hA:0<a:=zero_lt_one.trans ha
  have H:=ENNReal.rpow_le_rpow (actualRank_low_power hp hA hf hm k) (one_div_nonneg.mpr hA.le)
  refine mul_le_mul_right (H.trans (actual_rpow_tsum_le b (one_div_pos.mpr hA) ((div_le_one hA).2 ha.le))) _ |>.trans_eq ?_
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hj:k≤j
  · simp only [b,hj,ite_true,actualLorentzLowWeight,show 0≤j-k by omega]
    exact (actualLorentzScale_atom (actualTailVanishing_of_memLp μ hp hf) hp hA j k).trans (by rw [mul_assoc])
  · simp [b,hj,actualLorentzLowWeight,show ¬0≤j-k by omega,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hA),hA]

end
end R532
