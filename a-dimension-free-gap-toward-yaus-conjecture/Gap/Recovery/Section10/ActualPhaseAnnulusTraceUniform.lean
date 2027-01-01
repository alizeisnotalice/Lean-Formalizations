module
public import Gap.Recovery.Section10.ActualPhaseAnnulusTrace
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusCompleteUniform
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusComplete
public import Gap.Recovery.Section10.ActualPhaseBivectorKernel
public import Gap.Moving.WeakScoreUniformBound
public import Mathlib.Data.Int.Log

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Interval
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct

namespace RecoveryRetainedSelection

set_option maxHeartbeats 3000000 in
theorem sec10_phase_annulus_trace_uniform (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ)
      {J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc),
      ∀i∈P.indices,∀t∈Ioc 0 T,2*t≤(P.Q i).U→
      ((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1→
      ∀h∈Ioc (0:ℝ) 1,∀x:Amb (I k).dim,‖x‖=Real.sqrt (I k).dim→
      ∀ z:Amb (I k).dim→ℝ,Measurable z→(∀y,|z y|≤1)→
      let n:=(I k).dim; let A:=(I k).A; let τ:=weighted (I k).ρ
      let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
      let l:=h*t
      let N:=∫ℓ in l/2..l,normalScoreVector n τ A g ℓ x
      roundBivectorStressQuad n A x N≤
        C*(r.s k)*h^(49/100:ℝ)*((∫ℓ in l/2..l,∫y,
          kernel n ℓ x y*P.sec10Psi i t y*roundNormalTraceAngle n A x y∂τ)/l):=by
  obtain ⟨C,hC,hAnn⟩:=sec10_phase_annulus_score_complete_uniform j hj c hc hK
  refine ⟨C,hC,?_⟩
  intro I B r p L Nmin J k T α hJ P
  have hj : j∈Finset.Icc 2 J:=Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hAnn:=hAnn I r p L Nmin hJ P
  intro i hi t ht hTU hsmall h hh x hx z hz hzB n A τ g l N
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:=r.scale_pos k
  let pair:SmoothPair (I k).ρ A:=(I k).pair
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hl:0<l:=mul_pos hh.1 ht.1
  have hle:l/2≤l:=by linarith
  have hv:0<(P.Q i).scale t x:=((P.Q i).temporal hs hx ht.1 (by linarith only [hTU,ht.1])).1
  let b:Int:=Int.log 2 ((P.Q i).scale t x/(r.s k))
  have hband:x∈dyadicBand (r.s k) (P.Q i).scale b t:=by
    exact ⟨Int.zpow_log_le_self (by norm_num:1<(2:ℕ)) (div_pos hv hs),
      Int.lt_zpow_succ_log_self (by norm_num:1<(2:ℕ)) _⟩
  have hExp:Real.exp (-(Real.log 2)^2*(b:ℝ)^2/491520000)≤1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) (by norm_num))
  let X:{x:Amb n//‖x‖=Real.sqrt n}:=⟨x,hx⟩
  obtain ⟨p₀,ν,_,hS⟩:=smoothPair_normal_sampling hn pair
  obtain ⟨hp,hMass,hν,hMom⟩:=hS X
  let e (a:Fin (n+2)):=sphereBivector n x (ν X a)
  have he (a:Fin (n+2)):‖e a‖=1:=norm_sphereBivector hn hx (hν a).1 (hν a).2
  have hg:Measurable g:=((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp
    ((activationWeight_smooth K).continuous.measurable.comp (Measurable.of_uncurry_left (P.ctx_measurable i)))).mul hz
  have hgB (y:Amb n):‖g y‖≤1:=by
    change |activatedFactor K (P.ctx i t y)*z y|≤1
    rw [abs_mul,show |activatedFactor K (P.ctx i t y)|=activatedFactor K (P.ctx i t y) from abs_of_nonneg (risingCutoff_nonneg _ _ _)]
    exact mul_le_one₀ (risingCutoff_le_one _ _ _) (abs_nonneg _) (hzB y)
  let _ : MeasurableSpace (Amb n⊗[ℝ] Amb n):=movingTensorMeasurableSpace n
  let _ : BorelSpace (Amb n⊗[ℝ] Amb n):=movingTensorBorelSpace n
  obtain ⟨_,R,hRm,hRE⟩:=weak_moving_scores_measurable hn pair hg.aemeasurable
  obtain ⟨M,hM,hB⟩:=weak_scores_uniform_bound hn pair (a:=l/2) (T:=l) (P:=1) (half_pos hl)
    hg.aemeasurable (by norm_num) (Eventually.of_forall hgB)
  have hNi:IntervalIntegrable (fun ℓ=>normalScoreVector n τ A g ℓ x) volume (l/2) l:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    let μ:=volume.restrict (Ioc (l/2) l)
    let _ : IsFiniteMeasure μ:=Real.isFiniteMeasure_restrict_Ioc _ _
    have hm:Measurable (fun ℓ=>R (ℓ,x)):=hRm.comp (measurable_id.prodMk measurable_const)
    have heq:(fun ℓ=>R (ℓ,x))=ᵐ[μ]fun ℓ=>normalScoreVector n τ A g ℓ x:=
      (ae_restrict_mem measurableSet_Ioc).mono fun ℓ hℓ=>hRE ℓ ((half_pos hl).trans hℓ.1) x
    refine (Integrable.of_bound hm.aestronglyMeasurable M ?_).congr heq
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with ℓ hℓ
    rw [hRE ℓ ((half_pos hl).trans hℓ.1)]
    exact (hB ℓ ⟨hℓ.1.le,hℓ.2⟩ x hx).2
  let d (a:Fin (n+2)) (ℓ:ℝ):=∫y,kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A (e a) y∂τ
  have hψ:MemLp (P.sec10Psi i t) 2 τ:=MemLp.of_bound (P.sec10Psi_measurable i t).aestronglyMeasurable 1
    (Eventually.of_forall fun y=>by
      change |activationEnlargement K (P.ctx i t y)|≤1
      rw [abs_of_nonneg (activationEnlargement_between K _).1]
      exact (activationEnlargement_between K _).2)
  have hDi (a:Fin (n+2)):IntervalIntegrable (d a) volume (l/2) l:=
    actual_phase_angle_integrable_time hn pair (half_pos hl) hle hψ
  have hD₀ (a:Fin (n+2)):0≤∫ℓ in l/2..l,d a ℓ:=by
    rw [intervalIntegral.integral_of_le hle]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ((half_pos hl).trans hℓ.1) hx hy).le
      (activationEnlargement_between K _).1) (projectedLineGap_and_normal_CS hn pair hy (he a) 0).1
  have hLine (a:Fin (n+2)):‖lineComplement (e a) N‖^2≤C*(r.s k)*h^(49/100:ℝ)*((∫ℓ in l/2..l,d a ℓ)/l):=by
    have hA:=hAnn i hi t ht hTU hsmall h hh x hx b hband (e a) (he a) z hz hzB
    change ‖∫ℓ in l/2..l,lineComplement (e a) (normalScoreVector n τ A g ℓ x)‖^2≤
      C*(r.s k)*h^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(b:ℝ)^2/491520000)*((∫ℓ in l/2..l,d a ℓ)/l) at hA
    rw [intervalIntegral.integral_of_le hle] at hA
    rw [show lineComplement (e a) N=∫ℓ in Ioc (l/2) l,lineComplement (e a) (normalScoreVector n τ A g ℓ x) from by
      unfold N;rw [intervalIntegral.integral_of_le hle,←(lineComplement (e a)).integral_comp_comm hNi.1] ]
    exact hA.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hC hs.le) (Real.rpow_nonneg hh.1.le _)) hExp) (div_nonneg (hD₀ a) hl.le))
  have hAvg (ℓ:ℝ)(hℓ:ℓ∈Ioc (l/2) l):
      (∑a,p₀ X a*d a ℓ)=∫y,kernel n ℓ x y*P.sec10Psi i t y*roundNormalTraceAngle n A x y∂τ:=by
    have hInt (a:Fin (n+2)):Integrable (fun y=>kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A (e a) y) τ:=
      by
        have hK:Continuous (kernel n ℓ x):=(kernel_slice hn ((half_pos hl).trans hℓ.1) x).continuous
        have hG:=continuous_projectedLineGap pair.2.1.continuous (e a)
        obtain ⟨D,hD⟩:=(isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
          (hK.mul hG).continuousOn
        have hm:Measurable (fun y=>kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A (e a) y):=
          (hK.measurable.mul (P.sec10Psi_measurable i t)).mul hG.measurable
        apply Integrable.of_bound hm.aestronglyMeasurable D
        filter_upwards [pair.2.2.1.2.1] with y hy
        have hψB:|P.sec10Psi i t y|≤1:=by
          change |activationEnlargement K (P.ctx i t y)|≤1
          rw [abs_of_nonneg (activationEnlargement_between K _).1]
          exact (activationEnlargement_between K _).2
        rw [show kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A (e a) y=
          (kernel n ℓ x y*projectedLineGap n A (e a) y)*P.sec10Psi i t y by ring,norm_mul,Real.norm_eq_abs (P.sec10Psi i t y)]
        exact (mul_le_of_le_one_right (norm_nonneg _) hψB).trans (hD y (by
          rw [Metric.mem_sphere,dist_zero_right];exact hy))
    simp only [d,←integral_const_mul]
    rw [←integral_finsetSum _ (fun a _=>(hInt a).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      change (∑a,p₀ X a*(kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A (e a) y))=
        kernel n ℓ x y*P.sec10Psi i t y*roundNormalTraceAngle n A x y
      have eq : roundNormalTraceAngle n A x y = ∑a,p₀ X a*projectedLineGap n A (e a) y :=
        Comparison.exterior_avg (p₀ X) (ν X) hMass hMom y
      rw [eq,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a ha;ring
  rw [roundBivectorStressQuad_eq_normal_sum hn hx (p₀ X) (ν X) hν hMass hMom]
  calc
    _≤∑a,p₀ X a*(C*(r.s k)*h^(49/100:ℝ)*((∫ℓ in l/2..l,d a ℓ)/l)):=
      Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hLine a) (hp a)
    _=C*(r.s k)*h^(49/100:ℝ)*((∫ℓ in l/2..l,∑a,p₀ X a*d a ℓ)/l):=by
      rw [intervalIntegral.integral_finsetSum (fun a _=>(hDi a).const_mul _)]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro a ha;ring
    _=_:=by
      congr 2
      rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hAvg)

end RecoveryRetainedSelection

end YauGap.Recovery
