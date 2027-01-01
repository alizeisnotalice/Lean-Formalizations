module
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusFields
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
 {Q:CommonPhysicalSources hn p pair s ι}

def M23LineAngle (v:ℝ→Amb n→ℝ)(b t:ℝ)(x:Amb n)(e:RoundBivector n):ℝ:=
  ∫β in Ioc (b/2) b,weakMovingHeatedAngle n (weighted ρ) A (v t) (β*t) x e

set_option maxHeartbeats 1500000 in
theorem M23LineAngle_measurable (pair:SmoothPair ρ A){v:ℝ→Amb n→ℝ}
    (hv:Measurable (Function.uncurry v))(b:ℝ)(x:Amb n)(e:RoundBivector n):
    Measurable (fun t=>M23LineAngle (A:=A) (ρ:=ρ) v b t x e):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let f(q:(ℝ×ℝ)×Amb n):ℝ:=kernel n (q.1.2*q.1.1) x q.2*v q.1.1 q.2*projectedLineGap n A e q.2
  have hk:Measurable (fun q:(ℝ×ℝ)×Amb n=>kernel n (q.1.2*q.1.1) x q.2):=
    (measurable_round_kernel n).comp ((measurable_fst.snd.mul measurable_fst.fst).prodMk (measurable_const.prodMk measurable_snd))
  have hg:Measurable (fun q:(ℝ×ℝ)×Amb n=>v q.1.1 q.2):=hv.comp (measurable_fst.fst.prodMk measurable_snd)
  have hf:Measurable f:=(hk.mul hg).mul ((continuous_projectedLineGap pair.2.1.continuous e).measurable.comp measurable_snd)
  have hm:Measurable (fun q:ℝ×ℝ=>∫y,f (q,y)∂τ):=hf.stronglyMeasurable.integral_prod_right'.measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem M23LineAngle_integrable (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M)
    {b:ℝ}(hb:b∈Ioc 0 1)(x:Amb n)(hx:‖x‖=Real.sqrt n)(e:RoundBivector n)(he:‖e‖=1):
    Integrable (fun t=>M23LineAngle (A:=A) (ρ:=ρ) J.v b t x e) (logTime T) :=by
  let τ:=weighted ρ
  obtain ⟨a,ha,hcut⟩:=J.early B
  let μ:=(logTime T).restrict (Ioi a)
  let _ : IsFiniteMeasure μ:=actual_P31_late_logtime_finite B.hT ha
  obtain ⟨P,hP,hPB⟩:=J.bound B
  obtain ⟨K,hK,hKB⟩:=weak_scores_uniform_bound_common hn pair (a:=b*a/2) (T:=T) (half_pos (mul_pos hb.1 ha)) (P:=P) hP
  let q(t:ℝ):=M23LineAngle (A:=A) (ρ:=ρ) J.v b t x e
  have hm:Measurable q:=M23LineAngle_measurable pair J.vm b x e
  have hLate:Integrable q μ:=by
    apply Integrable.of_bound hm.aestronglyMeasurable (K*b)
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T),ae_restrict_mem measurableSet_Ioi] with t ht hta
    have hPoint(β:ℝ)(hβ:β∈Ioc (b/2) b):‖weakMovingHeatedAngle n τ A (J.v t) (β*t) x e‖≤K:=by
      have hl:β*t∈Icc (b*a/2) T:=⟨(by nlinarith only [mul_le_mul hβ.1.le hta.le ha.le ((half_pos hb.1).trans hβ.1).le]),
        (mul_le_mul_of_nonneg_right hβ.2 ht.1.le).trans ((mul_le_of_le_one_left ht.1.le hb.2).trans ht.2)⟩
      exact (hKB (Measurable.of_uncurry_left J.vm).aemeasurable ((hPB t).mono fun _ h=>h.2) _ hl x hx).1 e he
    unfold q M23LineAngle
    refine (norm_integral_le_of_norm_le_const ((ae_restrict_mem measurableSet_Ioc).mono hPoint)).trans ?_
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith only [hb.1])]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb.1]) hK
  have hEQ:q=ᵐ[logTime T](Ioi a).indicator q:=by
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · simp [indicator_of_mem hta]
    · rw [indicator_of_notMem hta]
      have hz(β:ℝ):weakMovingHeatedAngle n τ A (J.v t) (β*t) x e=0:=by
        unfold weakMovingHeatedAngle
        rw [←integral_zero (μ:=τ) (G:=ℝ)]
        apply integral_congr_ae
        filter_upwards [(hcut t ht (le_of_not_gt hta)).2] with y hy
        change J.v t y=0 at hy
        simp [hy]
      unfold q M23LineAngle
      change (∫β in Ioc (b/2) b,weakMovingHeatedAngle n τ A (J.v t) (β*t) x e)=0
      simp [hz]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hLate).congr hEQ.symm
end YauGap.Recovery
