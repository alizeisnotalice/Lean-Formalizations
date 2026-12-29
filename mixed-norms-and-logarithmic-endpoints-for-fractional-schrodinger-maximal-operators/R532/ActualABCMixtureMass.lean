module
public import R532.ActualABCMixture

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem abcMixture_real {ι Ω:Type*}[MeasurableSpace Ω](S:Finset ι)(m:ι→Measure Ω)
    (hm:∀i∈S,IsProbabilityMeasure (m i))(G:Set Ω):
    (abcMixture S m).real G=(∑i∈S,(m i).real G)/(S.card:ℝ):=by
  unfold abcMixture Measure.real
  rw [smul_apply,Measure.finsetSum_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  have hfin:∀i∈S,m i G≠∞:=by
    intro i hi
    letI:=hm i hi
    exact (measure_lt_top _ _).ne
  rw [ENNReal.toReal_sum hfin,div_eq_mul_inv,mul_comm]

theorem abcMixture_component_le_one {ι Ω:Type*}[MeasurableSpace Ω](m:ι→Measure Ω)
    (hm:∀i,IsProbabilityMeasure (m i))(G:Set Ω)(i:ι):(m i).real G≤1:=by
  letI:=hm i
  exact (ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠∞) ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq (by norm_num)

theorem abcMixture_good_count {ι Ω:Type*}[MeasurableSpace Ω](S:Finset ι)(hS:S.Nonempty)(m:ι→Measure Ω)
    (hm:∀i,IsProbabilityMeasure (m i))(G:Set Ω){ε:ℝ}
    (hMass:1-ε≤(abcMixture S m).real G):
    ∃U⊆S,((S\U).card:ℝ)≤2*ε*S.card ∧ ∀i∈U,(1:ℝ)/2≤(m i).real G:=by
  let U:=S.filter (fun i=>(1:ℝ)/2≤(m i).real G)
  let F:=S.filter (fun i=>¬(1:ℝ)/2≤(m i).real G)
  have hEq: S\U=F:=by ext i;simp only [U,F,Finset.mem_sdiff,Finset.mem_filter];tauto
  refine ⟨U,Finset.filter_subset _ _,?_,fun i hi=>(Finset.mem_filter.mp hi).2⟩
  rw [hEq]
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  rw [abcMixture_real S m (fun i _=>hm i) G] at hMass
  have hLower: (1-ε)*S.card≤∑i∈S,(m i).real G:=(le_div_iff₀ hSpos).1 hMass
  have hU:∑i∈U,(m i).real G≤U.card:=by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (fun i (hi:i∈U)=>abcMixture_component_le_one m hm G i)
  have hF:∑i∈F,(m i).real G≤(F.card:ℝ)/2:=by
    have hh:∑i∈F,(m i).real G≤∑i∈F,(1:ℝ)/2:=Finset.sum_le_sum (fun i hi=>(lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one_div] using hh
  have hSum:∑i∈U,(m i).real G+∑i∈F,(m i).real G=∑i∈S,(m i).real G:=
    Finset.sum_filter_add_sum_filter_not S (fun i=>(1:ℝ)/2≤(m i).real G) (fun i=>(m i).real G)
  have hCard:U.card+F.card=S.card:=Finset.card_filter_add_card_filter_not (s:=S) _
  have hCard':(U.card:ℝ)+F.card=S.card:=by exact_mod_cast hCard
  linarith only [hU,hF,hSum,hCard',hLower]

/-- A uniform upper mass bound on any tested event controls the
number of selected component probabilities assigning at least 1/2
to that same event. -/
theorem abcMixture_count_le {ι Ω:Type*}[MeasurableSpace Ω](S:Finset ι)(hS:S.Nonempty)(m:ι→Measure Ω)
    (hm:∀i,IsProbabilityMeasure (m i))(G:Set Ω)(U:Finset ι)(hU:U⊆S)
    (hGood:∀i∈U,(1:ℝ)/2≤(m i).real G):
    (U.card:ℝ)≤2*(abcMixture S m).real G*S.card:=by
  have h:=Finset.sum_le_sum (fun i hi=>hGood i hi)
  have h2:∑i∈U,(m i).real G≤∑i∈S,(m i).real G:=
    Finset.sum_le_sum_of_subset_of_nonneg hU (fun i hi _=>ENNReal.toReal_nonneg)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div] at h
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  rw [abcMixture_real S m (fun i _=>hm i) G]
  have he:2*((∑i∈S,(m i).real G)/(S.card:ℝ))*(S.card:ℝ)=2*∑i∈S,(m i).real G:=by field_simp
  rw [he]
  linarith only [h,h2]

end
end R532.OS29
