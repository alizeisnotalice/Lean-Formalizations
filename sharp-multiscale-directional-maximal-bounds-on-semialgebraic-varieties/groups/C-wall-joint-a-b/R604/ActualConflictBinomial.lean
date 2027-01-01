module
public import R604.ActualConflictExpMoment

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

def conflictCount {Ω:Type*}{r:ℕ}(S:Set Ω)(R:Fin r→Ω):ℕ:=by
  classical
  exact (Finset.univ.filter (fun i=>R i∈S)).card

theorem conflictCount_sum_indicator {Ω:Type*}{r:ℕ}(S:Set Ω)(R:Fin r→Ω):
    (conflictCount S R:ℝ≥0∞)=∑i:Fin r, if R i∈S then 1 else 0:=by
  classical
  unfold conflictCount
  rw [←Finset.sum_filter,Finset.sum_const]
  simp [nsmul_eq_mul]

theorem conflict_indicator_integral {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {r:ℕ}(S:Set Ω)(hS:MeasurableSet S)(i:Fin r):
    (∫⁻R:Fin r→Ω,(if R i∈S then (1:ℝ≥0∞) else 0)∂Measure.pi (fun _=>μ))=μ S:=by
  classical
  let A:Set (Fin r→Ω):=(fun R=>R i)⁻¹' S
  have hA:MeasurableSet A:=hS.preimage (measurable_pi_apply i)
  have H:(fun R:Fin r→Ω=>if R i∈S then (1:ℝ≥0∞) else 0)=A.indicator (fun _=>1):=by
    funext R
    simp [A,Set.indicator]
  rw [H,lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ]
  have hE:A=((({i}:Finset (Fin r)):Set (Fin r))).pi (fun _=>S):=by ext R;simp [A]
  rw [hE,Measure.pi_pi_finset]
  simp

theorem conflict_pair_integral {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {r:ℕ}(S:Set Ω)(hS:MeasurableSet S)(i j:Fin r):
    (∫⁻R:Fin r→Ω,(if R i∈S then (1:ℝ≥0∞) else 0)*(if R j∈S then (1:ℝ≥0∞) else 0)∂Measure.pi (fun _=>μ))
      =if i=j then μ S else (μ S)^2:=by
  classical
  by_cases h:i=j
  · subst j
    simp only [if_true]
    have H:(fun R:Fin r→Ω=>(if R i∈S then (1:ℝ≥0∞) else 0)*(if R i∈S then (1:ℝ≥0∞) else 0))=
        (fun R:Fin r→Ω=>if R i∈S then 1 else 0):=by funext R;split <;> simp
    rw [H,conflict_indicator_integral μ S hS i]
  · rw [if_neg h]
    let A:Set (Fin r→Ω):=(fun R=>R i)⁻¹' S∩(fun R=>R j)⁻¹' S
    have hA:MeasurableSet A:=(hS.preimage (measurable_pi_apply i)).inter (hS.preimage (measurable_pi_apply j))
    have H:(fun R:Fin r→Ω=>(if R i∈S then (1:ℝ≥0∞) else 0)*(if R j∈S then (1:ℝ≥0∞) else 0))=
        A.indicator (fun _=>1):=by
      funext R
      by_cases hi:R i∈S <;> by_cases hj:R j∈S <;> simp [A,hi,hj,Set.indicator]
    rw [H,lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ]
    have hE:A=((({i,j}:Finset (Fin r)):Set (Fin r))).pi (fun _=>S):=by ext R;simp [A,Set.mem_pi]
    rw [hE,Measure.pi_pi_finset]
    simp [h,pow_two]

/-- Actual expectation and second moment of the number of independent
fresh objects which conflict with a fixed old segment. -/
theorem actual_conflict_binomial_moments {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {r:ℕ}(S:Set Ω)(hS:MeasurableSet S):
    (∫⁻R:Fin r→Ω,(conflictCount S R:ℝ≥0∞)∂Measure.pi (fun _=>μ))=(r:ℝ≥0∞)*μ S∧
    (∫⁻R:Fin r→Ω,(conflictCount S R:ℝ≥0∞)^2∂Measure.pi (fun _=>μ))≤
      (r:ℝ≥0∞)*μ S+((r:ℝ≥0∞)*μ S)^2:=by
  classical
  let I:=fun i:Fin r=>fun R:Fin r→Ω=>if R i∈S then (1:ℝ≥0∞) else 0
  have hI:∀i,Measurable (I i):=fun i=>measurable_const.piecewise (hS.preimage (measurable_pi_apply i)) measurable_const
  constructor
  · simp_rw [conflictCount_sum_indicator]
    change (∫⁻R,∑i:Fin r,I i R∂Measure.pi (fun _=>μ))=_
    rw [lintegral_finsetSum _ (fun i _=>hI i)]
    have HE:∀i:Fin r,(∫⁻R,I i R∂Measure.pi (fun _=>μ))=μ S:=fun i=>conflict_indicator_integral μ S hS i
    simp_rw [HE]
    simp [nsmul_eq_mul]
  · simp_rw [conflictCount_sum_indicator,pow_two,Finset.sum_mul,Finset.mul_sum]
    change (∫⁻R,∑i:Fin r,∑j:Fin r,I i R*I j R∂Measure.pi (fun _=>μ))≤_
    have Hmeas:∀i j:Fin r,Measurable (fun R=>I i R*I j R):=fun i j=>(hI i).mul (hI j)
    have HM:∀i:Fin r,Measurable (fun R=>∑j:Fin r,I i R*I j R):=fun i=>Finset.measurable_sum _ (fun j _=>Hmeas i j)
    rw [lintegral_finsetSum _ (fun i _=>HM i)]
    have HJ:∀i:Fin r,(∫⁻R,∑j:Fin r,I i R*I j R∂Measure.pi (fun _=>μ))=
        ∑j:Fin r,if i=j then μ S else (μ S)^2:=by
      intro i
      rw [lintegral_finsetSum _ (fun j _=>Hmeas i j)]
      exact Finset.sum_congr rfl (fun j _=>conflict_pair_integral μ S hS i j)
    simp_rw [HJ]
    have H:∀i:Fin r,(∑j:Fin r,if i=j then μ S else (μ S)^2)≤μ S+(r:ℝ≥0∞)*(μ S)^2:=by
      intro i
      calc
        _≤∑j:Fin r,((if i=j then μ S else 0)+(μ S)^2):=Finset.sum_le_sum (fun j _=>by split <;> simp)
        _=_:=by simp [Finset.sum_add_distrib,nsmul_eq_mul,eq_comm]
    apply (Finset.sum_le_sum (fun i _=>H i)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,pow_two]
    congr 1
    ac_rfl

end
end R604
