module
public import R532.MixedNecessitySignMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
namespace R532
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessitySign_choose_countable {ι:Type*}[Fintype ι][DecidableEq ι]
    {E:Set ℝ}(hE:MeasurableSet E)(hEfin:volume E<⊤)
    {T:Type*}[Countable T](v:ι→T→ℝ→ℂ)(hv:∀i t,Continuous (v i t))(L:ℝ)
    (hHit:∀x∈E,∃i t,L≤‖v i t x‖):
    ∃b:ι→Bool,∃G:Set ℝ,MeasurableSet G ∧ G⊆E ∧ volume.real E≤2*volume.real G ∧
      ∀x∈G,∃t,L≤‖mixedNecessityResponse (fun i=>v i t x) b‖:=by
  classical
  let Good:=fun b:ι→Bool=>E∩(⋃t:T,{x|L≤‖mixedNecessityResponse (fun i=>v i t x) b‖})
  let ind:=fun b:ι→Bool=>(Good b).indicator (fun _=>(1:ℝ≥0∞))
  let K:ℝ≥0∞:=Fintype.card (ι→Bool)
  have hGood:∀b,MeasurableSet (Good b):=by
    intro b
    apply hE.inter
    apply MeasurableSet.iUnion
    intro t
    have HC:Continuous (fun x=>mixedNecessityResponse (fun i=>v i t x) b):=by
      unfold mixedNecessityResponse
      exact continuous_finsetSum _ fun i _=>continuous_const.mul (hv i t)
    exact (isClosed_le continuous_const HC.norm).measurableSet
  have hSub:∀b,Good b⊆E:=fun _=>inter_subset_left
  have hI:∀b,Measurable (ind b):=fun b=>measurable_const.indicator (hGood b)
  have hPt:∀x,K*E.indicator (fun _=>(1:ℝ≥0∞)) x≤2*(∑b:ι→Bool,ind b x):=by
    intro x
    by_cases hx:x∈E
    · obtain ⟨i,t,hi⟩:=hHit x hx
      rw [Set.indicator_of_mem hx,mul_one]
      have hLe:∀b,(if L≤‖mixedNecessityResponse (fun j=>v j t x) b‖ then (1:ℝ≥0∞) else 0)≤ ind b x:=by
        intro b
        by_cases h:L≤‖mixedNecessityResponse (fun j=>v j t x) b‖
        · have H:x∈Good b:=⟨hx,mem_iUnion.mpr ⟨t,h⟩⟩
          simp [h,ind,H]
        · simp [h]
      exact (mixedNecessitySign_average (fun j=>v j t x) i hi).trans
        (mul_le_mul_right (Finset.sum_le_sum fun b _=>hLe b) (2:ℝ≥0∞))
    · rw [Set.indicator_of_notMem hx,mul_zero]
      exact bot_le
  have hSum:K*volume E≤2*(∑b:ι→Bool,volume (Good b)):=by
    calc
      _=(∫⁻x,K*E.indicator (fun _=>(1:ℝ≥0∞)) x):=by
        rw [lintegral_const_mul _ (measurable_const.indicator hE),lintegral_indicator_fun_one hE]
      _≤∫⁻x,2*(∑b:ι→Bool,ind b x):=lintegral_mono hPt
      _=_:=by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun b _=>hI b),
          lintegral_finsetSum _ (fun b _=>hI b)]
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        exact lintegral_indicator_fun_one (hGood b)
  obtain ⟨b,hbu,hmax⟩:=Finset.exists_max_image (Finset.univ:Finset (ι→Bool)) (fun b=>volume (Good b)) Finset.univ_nonempty
  refine ⟨b,Good b,hGood b,hSub b,?_,fun x hx=>mem_iUnion.mp hx.2⟩
  have hBound:∑b':ι→Bool,volume (Good b')≤K*volume (Good b):=by
    calc
      _≤∑b':ι→Bool,volume (Good b):=Finset.sum_le_sum fun b' hb'=>hmax b' hb'
      _=_:=by simp [K,nsmul_eq_mul]
  have hGfin:volume (Good b)<⊤:=(measure_mono (hSub b)).trans_lt hEfin
  have hKfin:K<⊤:=ENNReal.natCast_lt_top _
  have HK:K*volume E≤K*(2*volume (Good b)):=
    hSum.trans ((mul_le_mul_right hBound (2:ℝ≥0∞)).trans_eq (by ring))
  have Hr:=ENNReal.toReal_mono (ENNReal.mul_lt_top hKfin (ENNReal.mul_lt_top (by norm_num) hGfin)).ne HK
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at Hr
  have hK0:0<K.toReal:=by unfold K;simp
  exact (le_of_mul_le_mul_left Hr hK0)

end
end R532
