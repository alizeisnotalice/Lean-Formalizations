module
public import R532.MixedNecessitySigns
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
namespace R532
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def mixedNecessityGood {ι:Type*}[Fintype ι](E:Set ℝ)(v:ι→ℝ→ℂ)(L:ℝ)(b:ι→Bool):Set ℝ:=
  E∩{x|L≤‖mixedNecessityResponse (fun i=>v i x) b‖}

theorem mixedNecessityGood_measurable {ι:Type*}[Fintype ι]
    {E:Set ℝ}(hE:MeasurableSet E)(v:ι→ℝ→ℂ)(hv:∀i,Continuous (v i))(L:ℝ)(b:ι→Bool):
    MeasurableSet (mixedNecessityGood E v L b):=by
  unfold mixedNecessityGood
  apply hE.inter
  have h:Continuous (fun x=>mixedNecessityResponse (fun i=>v i x) b):=by
    unfold mixedNecessityResponse
    exact continuous_finsetSum _ fun i _=>continuous_const.mul (hv i)
  exact isClosed_le continuous_const h.norm |>.measurableSet

theorem mixedNecessitySign_choose {ι:Type*}[Fintype ι][DecidableEq ι]
    {E:Set ℝ}(hE:MeasurableSet E)(hEfin:volume E<⊤)
    (v:ι→ℝ→ℂ)(hv:∀i,Continuous (v i))(L:ℝ)
    (hHit:∀x∈E,∃i,L≤‖v i x‖):
    ∃b:ι→Bool,∃G:Set ℝ,MeasurableSet G ∧ G⊆E ∧ volume.real E≤2*volume.real G ∧
      ∀x∈G,L≤‖mixedNecessityResponse (fun i=>v i x) b‖:=by
  classical
  let Good:=mixedNecessityGood E v L
  let ind:=fun b:ι→Bool=>(Good b).indicator (fun _=>(1:ℝ≥0∞))
  let K:ℝ≥0∞:=Fintype.card (ι→Bool)
  have hGood:∀b,MeasurableSet (Good b):=mixedNecessityGood_measurable hE v hv L
  have hSub:∀b,Good b⊆E:=fun _=>inter_subset_left
  have hI:∀b,Measurable (ind b):=fun b=>measurable_const.indicator (hGood b)
  have hPt:∀x,K*E.indicator (fun _=>(1:ℝ≥0∞)) x≤2*(∑b:ι→Bool,ind b x):=by
    intro x
    by_cases hx:x∈E
    · obtain ⟨i,hi⟩:=hHit x hx
      rw [Set.indicator_of_mem hx,mul_one]
      have hEq:∀b,ind b x=(if L≤‖mixedNecessityResponse (fun j=>v j x) b‖ then 1 else 0):=by
        intro b
        unfold ind Good mixedNecessityGood
        by_cases h:L≤‖mixedNecessityResponse (fun j=>v j x) b‖
        · simp [hx,h]
        · simp [hx,h]
      simp_rw [hEq]
      exact mixedNecessitySign_average (fun j=>v j x) i hi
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
  refine ⟨b,Good b,hGood b,hSub b,?_,fun x hx=>hx.2⟩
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
