module
public import Gap.Recovery.ActualPhaseP31FisherRotationTime
public import Gap.Recovery.ActualPhaseP31AccumulatedBounds
public import Gap.Recovery.ActualPhaseP31AccumulatedCurrent
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}

theorem P31_measurableSet_forall_continuous_nonneg {Ω E:Type*}[MeasurableSpace Ω]
    [TopologicalSpace E][TopologicalSpace.SeparableSpace E][Nonempty E]
    {F:Ω→E→ℝ}(hm:∀v,Measurable (fun x=>F x v))(hc:∀x,Continuous (F x)):
    MeasurableSet {x|∀v,0≤F x v}:=by
  let q:=TopologicalSpace.denseSeq E
  have he:{x|∀v,0≤F x v}=⋂j:ℕ,{x|0≤F x (q j)}:=by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    refine ⟨fun h j=>h _,?_⟩
    intro h v
    have hC:IsClosed {y|0≤F x y}:=isClosed_le continuous_const (hc x)
    have hR:Set.range q⊆{y|0≤F x y}:=by rintro _ ⟨j,rfl⟩;exact h j
    have hAll:=closure_minimal hR hC
    rw [(TopologicalSpace.denseRange_denseSeq E).closure_eq] at hAll
    exact hAll (mem_univ v)
  rw [he]
  exact MeasurableSet.iInter fun j=>measurableSet_le measurable_const (hm _)

set_option maxHeartbeats 1800000 in
theorem P31_measurable_fisher_predicate {P:ℝ→Amb n→End n}{D:ℝ→Amb n→Amb n}{J:ℝ→Amb n→ℝ}
    (hP:Measurable (Function.uncurry P))(hD:Measurable (Function.uncurry D))(hJ:Measurable (Function.uncurry J)):
    MeasurableSet {z:ℝ×Amb n|(∀v,0≤⟪P z.1 z.2 v,v⟫_ℝ)∧0≤J z.1 z.2∧
      ∀v,⟪D z.1 z.2,v⟫_ℝ^2≤⟪P z.1 z.2 v,v⟫_ℝ*J z.1 z.2}:=by
  have hL(v:Amb n):Measurable (fun z:ℝ×Amb n=>⟪P z.1 z.2 v,v⟫_ℝ):=
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (hP.prodMk measurable_const)).inner measurable_const)
  have hC(z:ℝ×Amb n):Continuous (fun v:Amb n=>⟪P z.1 z.2 v,v⟫_ℝ):=(map_continuous (P z.1 z.2)).inner continuous_id
  have hA:MeasurableSet {z:ℝ×Amb n|∀v,0≤⟪P z.1 z.2 v,v⟫_ℝ}:=
    P31_measurableSet_forall_continuous_nonneg hL hC
  have hB(v:Amb n):Measurable (fun z:ℝ×Amb n=>⟪P z.1 z.2 v,v⟫_ℝ*J z.1 z.2-⟪D z.1 z.2,v⟫_ℝ^2):=
    ((hL v).mul hJ).sub ((hD.inner measurable_const).pow_const 2)
  have hBc(z:ℝ×Amb n):Continuous (fun v:Amb n=>⟪P z.1 z.2 v,v⟫_ℝ*J z.1 z.2-⟪D z.1 z.2,v⟫_ℝ^2):=
    ((hC z).mul continuous_const).sub ((continuous_const.inner continuous_id).pow 2)
  have hK:=P31_measurableSet_forall_continuous_nonneg hB hBc
  have hEq:{z:ℝ×Amb n|(∀v,0≤⟪P z.1 z.2 v,v⟫_ℝ)∧0≤J z.1 z.2∧∀v,⟪D z.1 z.2,v⟫_ℝ^2≤⟪P z.1 z.2 v,v⟫_ℝ*J z.1 z.2}=
      {z|∀v,0≤⟪P z.1 z.2 v,v⟫_ℝ}∩({z|0≤J z.1 z.2}∩{z|∀v,0≤⟪P z.1 z.2 v,v⟫_ℝ*J z.1 z.2-⟪D z.1 z.2,v⟫_ℝ^2}):=by
    ext z
    simp only [mem_setOf_eq, mem_inter_iff,sub_nonneg]
  rw [hEq]
  exact hA.inter ((measurableSet_le measurable_const hJ).inter hK)

variable {ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}
  (W:ActualP31CommonJet B f)

set_option maxHeartbeats 2500000 in
theorem actual_P31_integrated_fisher
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){h:ℝ}(hh:0<h){a:ℝ}(ha:0<a)
    (hGrad:MemLp (fun z:Amb n×ℝ=>W.grad z.2 z.1) 2 ((round n).prod (logTime T)))
    (hFin:(∫⁻t,∫⁻x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)∂weighted ρ∂logTime T)≠⊤):
    let ν:=(logTime T).restrict (Ioi a)
    let P x:=∫t,P31rotatedStress W h t x∂ν
    let D x:=∫t,P31rotatedCurrent W h t x∂ν
    let J x:=∫t,P31rotatedFisher W h t x∂ν
    ActualWeakFisher P D J∧Integrable J (round n)∧
      (∫x,J x∂round n)≤∫t,∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ∂logTime T:=by
  intro ν P D J
  let μ:=round n
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  have hMe:=actual_P31_rotated_fields_measurable W h
  obtain ⟨M,hM,hBound⟩:=actual_P31_rotated_fields_late_bound W hh ha
  have hPL:MemLp (fun z:Amb n×ℝ=>P31rotatedStress W h z.2 z.1) 2 (μ.prod ν):=
    MemLp.of_bound (hMe.2.2.1.comp measurable_swap).aestronglyMeasurable M (hBound.mono fun _ hx=>hx.2.2)
  have hDL:=actual_P31_rotated_current_prod_memLp W h ha hGrad hh
  have hJL:=actual_P31_rotated_fisher_prod_integrable W hf hfC hF hSupp hh hFin
  have hJL':Integrable (fun z:Amb n×ℝ=>P31rotatedFisher W h z.2 z.1) (μ.prod ν):=
    hJL.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hA:∀ᵐz∂ν.prod μ,(∀v,0≤⟪P31rotatedStress W h z.1 z.2 v,v⟫_ℝ)∧
      0≤P31rotatedFisher W h z.1 z.2∧∀v,⟪P31rotatedCurrent W h z.1 z.2,v⟫_ℝ^2≤
      ⟪P31rotatedStress W h z.1 z.2 v,v⟫_ℝ*P31rotatedFisher W h z.1 z.2:=by
    apply (Measure.ae_prod_iff_ae_ae (P31_measurable_fisher_predicate hMe.2.2.1 hMe.2.2.2.1 hMe.2.2.2.2)).mpr
    filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
    have h:= (actual_P31_rotated_fisher_at W hf hfC hF hSupp ht hh).1
    filter_upwards [h.positive,h.nonneg,h.bound] with x hp hj hb
    exact ⟨hp,hj,hb⟩
  have hFisher:ActualWeakFisher P D J:=
    actual_weak_fisher_time_integrate (P31rotatedStress W h) (P31rotatedCurrent W h) (P31rotatedFisher W h)
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hA))
      ((hPL.integrable (by norm_num)).prod_right_ae) ((hDL.integrable (by norm_num)).prod_right_ae) hJL'.prod_right_ae
  refine ⟨hFisher,hJL'.integral_prod_left,?_⟩
  have hI:Integrable (fun t=>∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ) (logTime T):=
    hJL.integral_prod_right.congr (by
      filter_upwards [ae_time T] with t ht
      exact (actual_P31_rotated_fisher_at W hf hfC hF hSupp ht hh).2.2)
  rw [show (∫x,J x∂μ)=∫t,∫x,P31rotatedFisher W h t x∂μ∂ν from
     (integral_prod _ hJL').symm.trans (integral_prod_symm _ hJL')]
  have hEq:(∫t,∫x,P31rotatedFisher W h t x∂μ∂ν)=
    ∫t,∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ∂ν:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
    exact (actual_P31_rotated_fisher_at W hf hfC hF hSupp ht hh).2.2
  rw [hEq]
  apply setIntegral_le_integral hI
  exact ae_of_all _ fun _=>integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun x hx=>div_nonneg (hx.2.2.1 _) (W.bounded _ _).1)
end YauGap.Recovery
