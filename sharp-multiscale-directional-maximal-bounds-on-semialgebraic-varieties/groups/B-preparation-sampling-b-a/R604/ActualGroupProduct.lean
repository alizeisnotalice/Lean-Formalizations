module
public import R604.ActualGroupLineBox

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal
noncomputable section

def groupIntervalMeasure:Measure ℝ:=volume.restrict (Icc (-1:ℝ) 1)
instance: IsFiniteMeasure groupIntervalMeasure := ⟨by unfold groupIntervalMeasure;rw [Measure.restrict_apply_univ];exact measure_Icc_lt_top⟩

def groupBoxMeasure (s:ℕ):Measure (Fin s→ℝ):=Measure.pi (fun _=>groupIntervalMeasure)
instance groupBoxMeasure_finite (s:ℕ):IsFiniteMeasure (groupBoxMeasure s):=by unfold groupBoxMeasure;infer_instance

def groupPositiveBox {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (g:Ambient n→ℝ≥0∞) (x:Ambient n):ℝ≥0∞:=
  (∫⁻t:Fin s→ℝ,g (x-∑i:Fin s,(r i*t i) • v i) ∂groupBoxMeasure s)/(2:ℝ≥0∞)^s

theorem groupBoxMeasure_cube (s:ℕ):
    groupBoxMeasure s=(volume:Measure (Fin s→ℝ)).restrict (Set.pi univ (fun _=>Icc (-1:ℝ) 1)) :=by
  unfold groupBoxMeasure groupIntervalMeasure
  exact (Measure.restrict_pi_pi (μ:=fun _:Fin s=>(volume:Measure ℝ)) (fun _=>Icc (-1:ℝ) 1)).symm

theorem groupPositiveBox_measurable {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    {g:Ambient n→ℝ≥0∞} (hg:Measurable g):Measurable (groupPositiveBox v r g):=by
  unfold groupPositiveBox
  apply Measurable.div_const
  have H:Measurable (fun p:Ambient n×(Fin s→ℝ)=>g (p.1-∑i:Fin s,(r i*p.2 i) • v i)):=
    hg.comp (by fun_prop)
  exact H.lintegral_prod_right' (ν:=groupBoxMeasure s)

theorem groupPositiveBox_empty {n:ℕ} (v:Fin 0→Ambient n) (r:Fin 0→ℝ)
    (g:Ambient n→ℝ≥0∞) (x:Ambient n):groupPositiveBox v r g x=g x:=by
  unfold groupPositiveBox groupBoxMeasure
  simp [Measure.pi_univ]

theorem groupPositiveBox_succ {n s:ℕ} (v:Fin (s+1)→Ambient n) (r:Fin (s+1)→ℝ)
    {g:Ambient n→ℝ≥0∞} (hg:Measurable g) (x:Ambient n):
    groupPositiveBox v r g x=linePositiveBox (v 0) (r 0)
      (groupPositiveBox (fun i:Fin s=>v i.succ) (fun i:Fin s=>r i.succ) g) x:=by
  let e:ℝ×(Fin s→ℝ)≃ᵐ (Fin (s+1)→ℝ):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (s+1)=>ℝ) 0).symm
  have he:MeasurePreserving e (groupIntervalMeasure.prod (groupBoxMeasure s)) (groupBoxMeasure (s+1)):=
    (measurePreserving_piFinSuccAbove (fun _:Fin (s+1)=>groupIntervalMeasure) 0).symm _
  have hHead (p:ℝ×(Fin s→ℝ)):e p 0=p.1:=axisSliceEquiv_zero s p.1 p.2
  have hTail (p:ℝ×(Fin s→ℝ)) (i:Fin s):e p i.succ=p.2 i:=axisSliceEquiv_succ s p.1 p.2 i
  rw [groupPositiveBox,←he.lintegral_comp_emb e.measurableEmbedding]
  have hFg:Measurable (fun p:ℝ×(Fin s→ℝ)=>g (x-∑i:Fin (s+1),(r i*e p i) • v i)):=
    hg.comp (by fun_prop)
  rw [lintegral_prod _ hFg.aemeasurable]
  have hArg:∀t:ℝ,∀z:Fin s→ℝ,x-∑i:Fin (s+1),(r i*e (t,z) i) • v i=
      (x-(r 0*t) • v 0)-∑i:Fin s,(r i.succ*z i) • v i.succ:=by
    intro t z
    rw [Fin.sum_univ_succ,hHead]
    simp_rw [hTail]
    abel
  simp_rw [hArg]
  unfold linePositiveBox
  change (∫⁻t,∫⁻z:Fin s→ℝ,g (x-(r 0*t) • v 0-∑i:Fin s,(r i.succ*z i) • v i.succ)
    ∂groupBoxMeasure s ∂groupIntervalMeasure)/(2:ℝ≥0∞)^(s+1)=_
  let F:ℝ→ℝ≥0∞:=fun t=>∫⁻z:Fin s→ℝ,g (x-(r 0*t) • v 0-∑i:Fin s,(r i.succ*z i) • v i.succ) ∂groupBoxMeasure s
  have hF:Measurable F:=(hg.comp (by fun_prop : Measurable (fun p:ℝ×(Fin s→ℝ)=>
     x-(r 0*p.1) • v 0-∑i:Fin s,(r i.succ*p.2 i) • v i.succ))).lintegral_prod_right'
  simp only [groupPositiveBox]
  change (∫⁻t,F t ∂groupIntervalMeasure)/(2:ℝ≥0∞)^(s+1)=
      (∫⁻t,F t/(2:ℝ≥0∞)^s ∂groupIntervalMeasure)/2
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hF,pow_succ,ENNReal.mul_inv (Or.inr (by norm_num : (2:ℝ≥0∞)≠⊤)) (Or.inr (by norm_num : (2:ℝ≥0∞)≠0)),mul_assoc]

theorem groupPositiveBox_mono {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    {g h:Ambient n→ℝ≥0∞} (hGH:∀x,g x≤h x) (x:Ambient n):
    groupPositiveBox v r g x≤groupPositiveBox v r h x:=by
  unfold groupPositiveBox
  exact ENNReal.div_le_div (lintegral_mono (fun _=>hGH _)) le_rfl

theorem hardGroupAverage_le_positiveBox {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (f:Ambient n→ℂ) (hf:Measurable f) (x:Ambient n):
    ENNReal.ofReal (groupAverage v r f x)≤groupPositiveBox v r (fun x=>ENNReal.ofReal ‖f x‖) x:=by
  let A:Set (Ambient s):={t|∀i:Fin s,t i∈Icc (-1:ℝ) 1}
  let B:Set (Fin s→ℝ):=Set.pi univ (fun _=>Icc (-1:ℝ) 1)
  let e:=MeasurableEquiv.toLp 2 (Fin s→ℝ)
  have hp:=PiLp.volume_preserving_toLp (Fin s)
  have hA:MeasurableSet A:=by
    have hEq:A=⋂i:Fin s,{t:Ambient s|t i∈Icc (-1:ℝ) 1}:=by ext t;simp [A]
    rw [hEq]
    exact MeasurableSet.iInter fun i=>measurableSet_Icc.preimage (by fun_prop)
  have hB:MeasurableSet B:=MeasurableSet.pi countable_univ fun _ _=>measurableSet_Icc
  have hPre:e ⁻¹' A=B:=by
    ext t
    simp only [A,B,mem_preimage,mem_setOf_eq,Set.mem_pi,mem_univ,true_implies]
    rfl
  let g:Ambient s→ℝ:=fun t=>‖f (x-∑i:Fin s,(r i*t i) • v i)‖
  have hg:Measurable g:=(hf.comp (by fun_prop)).norm
  have hInt:(∫⁻t in A,ENNReal.ofReal (g t) ∂volume)=
      ∫⁻t,ENNReal.ofReal (g (e t)) ∂groupBoxMeasure s:=by
    rw [groupBoxMeasure_cube,←lintegral_indicator hA,←hp.lintegral_comp ((hg.ennreal_ofReal).indicator hA),←lintegral_indicator hB]
    apply lintegral_congr
    intro t
    change A.indicator (fun x=>ENNReal.ofReal (g x)) (e t)=B.indicator (fun p=>ENNReal.ofReal (g (e p))) t
    by_cases ht:t∈B
    · have ht':e t∈A:=by rw [←hPre] at ht;exact ht
      rw [indicator_of_mem ht,indicator_of_mem ht']
    · have ht':e t∉A:=by rw [←hPre] at ht;exact ht
      rw [indicator_of_notMem ht,indicator_of_notMem ht']
  have hCompare:ENNReal.ofReal (∫t in A,g t)≤∫⁻t in A,ENNReal.ofReal (g t) ∂volume:=by
    by_cases hI:IntegrableOn g A
    · rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _=>norm_nonneg _))]
    · rw [integral_undef hI,ENNReal.ofReal_zero];exact zero_le
  change ENNReal.ofReal (((2:ℝ)^s)⁻¹*∫t in A,g t)≤_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  unfold groupPositiveBox
  rw [ENNReal.div_eq_inv_mul]
  rw [hInt] at hCompare
  exact mul_le_mul' le_rfl hCompare

end
end R604
