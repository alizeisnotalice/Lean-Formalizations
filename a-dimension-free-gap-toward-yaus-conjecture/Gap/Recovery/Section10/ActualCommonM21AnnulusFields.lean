module
public import Gap.Recovery.Section10.ActualCommonM21PointAngle
public import Gap.Recovery.Section10.ActualCommonM21CompactScores
public import Gap.Recovery.Section10.PhaseNormalTimeCauchy
public import Gap.Recovery.Section10.ActualPhaseMovingNormalBorel
public import Gap.Recovery.ActualPhaseP31PrimitiveLate
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

def commonM21AnnulusAngle (g:ℝ→Amb n→ℝ)(b t:ℝ)(x:Amb n):ℝ:=
  ∫β in Ioc (b/2) b,commonM21AnglePoint (A:=A) (ρ:=ρ) g β t x

theorem commonM21AnnulusAngle_measurable (pair:SmoothPair ρ A){g:ℝ→Amb n→ℝ}
    (hg:Measurable (Function.uncurry g))(b:ℝ):Measurable (Function.uncurry (commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b)):=by
  let M(q:(ℝ×Amb n)×ℝ):((ℝ×ℝ)×Amb n):=((q.2,q.1.1),q.1.2)
  have hm:Measurable M:=(measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd
  exact ((commonM21AnglePoint_measurable pair hg).comp hm).stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 2100000 in
theorem actual_common_M21_annulus_fields (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f)
    {b:ℝ}(hb:b∈Ioc 0 1):
    ∃ N:ℝ×Amb n→RoundBivector n,Measurable N∧
      (∀t>0,∀x,N (t,x)=∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (J.val t) l x)∧
      (∀x,‖x‖=Real.sqrt n→Integrable (fun t=>N (t,x)) (logTime T)∧
        Integrable (fun t=>commonM21AnnulusAngle (A:=A) (ρ:=ρ) J.val b t x) (logTime T)):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let g:=J.val
  obtain ⟨N,hN,hNe⟩:=moving_phase_annulus_normal_borel hn pair J.measurable_val hb.1
  refine ⟨N,hN,hNe,?_⟩
  obtain ⟨a,ha,hcut⟩:=actual_P31_common_late_cutoff B
  let μ:=(logTime T).restrict (Ioi a)
  let _ : IsFiniteMeasure μ:=actual_P31_late_logtime_finite B.hT ha
  obtain ⟨K,hK,hKB⟩:=weak_scores_uniform_bound_common hn pair (a:=b*a/2) (T:=T) (half_pos (mul_pos hb.1 ha)) (P:=2) (by norm_num)
  have hgm(t:ℝ):AEMeasurable (g t) τ:=(Measurable.of_uncurry_left J.measurable_val).aemeasurable
  have hgB(t:ℝ):∀ᵐy∂τ,‖g t y‖≤2:=ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (J.bounded t y).1];exact (J.bounded t y).2
  have hA(i:ℝ×Amb n):Measurable (fun t=>commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t i.2):=
    (commonM21AnnulusAngle_measurable pair J.measurable_val b).comp (measurable_id.prodMk measurable_const)
  intro x hx
  have hN₁:Integrable (fun t=>N (t,x)) μ:=by
    apply Integrable.of_bound (hN.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (K*T)
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T),ae_restrict_mem measurableSet_Ioi] with t ht hta
    change ‖N (t,x)‖≤K*T
    rw [hNe t ht.1 x]
    have hL:b*t/2≤b*t:=by linarith only [mul_nonneg hb.1.le ht.1.le]
    have hBound:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=b*t/2) (b:=b*t) (C:=K) (fun l hl=>by
      rw [uIoc_of_le hL] at hl
      have hl':l∈Icc (b*a/2) T:=⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hta.le hb.1.le) (by norm_num)).trans hl.1.le,
        hl.2.trans ((mul_le_of_le_one_left ht.1.le hb.2).trans ht.2)⟩
      exact (hKB (hgm t) (hgB t) l hl' x hx).2)
    refine hBound.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hL)]
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_of_le_one_left ht.1.le hb.2,ht.2,show 0≤b*t/2 from (half_pos (mul_pos hb.1 ht.1)).le]) hK
  have hQ₁:Integrable (fun t=>commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x) μ:=by
    apply Integrable.of_bound (hA (0,x)).aestronglyMeasurable (K*b)
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T),ae_restrict_mem measurableSet_Ioi] with t ht hta
    let z:{x:Amb n//‖x‖=Real.sqrt n}:=⟨x,hx⟩
    obtain ⟨p₀,ν,_,hS⟩:=smoothPair_normal_sampling hn pair
    obtain ⟨hp,hMass,hν,hMom⟩:=hS z
    have hPoint(β:ℝ)(hβ:β∈Ioc (b/2) b):‖commonM21AnglePoint (A:=A) (ρ:=ρ) g β t x‖≤K:=by
      have hl:β*t∈Icc (b*a/2) T:=⟨(by nlinarith only [mul_le_mul hβ.1.le hta.le ha.le ((half_pos hb.1).trans hβ.1).le]),
        (mul_le_mul_of_nonneg_right hβ.2 ht.1.le).trans ((mul_le_of_le_one_left ht.1.le hb.2).trans ht.2)⟩
      have hEq:commonM21AnglePoint (A:=A) (ρ:=ρ) g β t x=
          ∑j,p₀ z j*weakMovingHeatedAngle n τ A (g t) (β*t) x (sphereBivector n x (ν z j)):=by
        unfold commonM21AnglePoint weakMovingHeatedAngle
        simp_rw [←integral_const_mul]
        rw [←integral_finsetSum _]
        · apply integral_congr_ae
          apply ae_of_all
          intro y
          dsimp only
          change kernel n (β*t) x y*g t y*roundNormalTraceAngle n A (z:Amb n) y = _
          rw [Comparison.exterior_avg (p₀ z) (ν z) hMass hMom y,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj;ring
        · intro j hj
          have hG:=continuous_projectedLineGap pair.2.1.continuous (sphereBivector n x (ν z j))
          have hKc:Continuous (kernel n (β*t) x):=(kernel_slice hn (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) x).continuous
          obtain ⟨M,hM⟩:=(isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn (hKc.mul hG).continuousOn
          apply Integrable.of_bound ((hKc.measurable.aestronglyMeasurable.mul (hgm t).aestronglyMeasurable).mul hG.measurable.aestronglyMeasurable |>.const_mul _) (p₀ z j*(M*2))
          filter_upwards [pair.2.2.1.2.1,hgB t] with y hy hyB
          change ‖p₀ z j*(kernel n (β*t) x y*g t y*projectedLineGap n A (sphereBivector n x (ν z j)) y)‖≤p₀ z j*(M*2)
          rw [show p₀ z j*(kernel n (β*t) x y*g t y*projectedLineGap n A (sphereBivector n x (ν z j)) y)=p₀ z j*((kernel n (β*t) x y*projectedLineGap n A (sphereBivector n x (ν z j)) y)*g t y) by ring,norm_mul,Real.norm_of_nonneg (hp j),norm_mul]
          have hMB:=hM y (mem_sphere_zero_iff_norm.mpr hy)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hMB hyB (norm_nonneg _) ((norm_nonneg _).trans hMB)) (hp j)
      rw [hEq]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul,Real.norm_of_nonneg (hp _)]
      calc
        _≤∑j,p₀ z j*K:=Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left ((hKB (hgm t) (hgB t) (β*t) hl x hx).1 _ (norm_sphereBivector hn hx (hν j).1 (hν j).2)) (hp j)
        _=K:=by rw [←Finset.sum_mul,hMass,one_mul]
    unfold commonM21AnnulusAngle
    refine (norm_integral_le_of_norm_le_const ((ae_restrict_mem measurableSet_Ioc).mono hPoint)).trans ?_
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith only [hb.1])]
    exact mul_le_mul_of_nonneg_left (by linarith only [hb.1]) hK
  have hEarly(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a):g t=ᵐ[τ]0:=
    pair.2.2.1.2.1.mono fun y hy=>(J.support t ht y (hcut t ht hta y hy)).1
  have hEN:(fun t=>N (t,x))=ᵐ[logTime T](Ioi a).indicator (fun t=>N (t,x)):=by
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · simp [indicator_of_mem hta]
    · rw [indicator_of_notMem hta,hNe t ht.1 x]
      have he(l:ℝ):normalScoreVector n τ A (g t) l x=0:=by
        unfold normalScoreVector
        have h:(∫y,g t y • sphereBivector n y (complement A y (gradS (kernel n l x) y))∂τ)=0:=by
          rw [←integral_zero (μ:=τ) (G:=RoundBivector n)]
          apply integral_congr_ae
          filter_upwards [hEarly t ht (le_of_not_gt hta)] with y hy
          simp [hy]
        rw [h,neg_zero]
      change (∫l in b*t/2..b*t,normalScoreVector n τ A (g t) l x)=0
      simp only [he,intervalIntegral.integral_zero]
  have hEQ:(fun t=>commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x)=ᵐ[logTime T]
      (Ioi a).indicator (fun t=>commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x):=by
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · simp [indicator_of_mem hta]
    · rw [indicator_of_notMem hta]
      have he(β:ℝ):commonM21AnglePoint (A:=A) (ρ:=ρ) g β t x=0:=by
        unfold commonM21AnglePoint
        rw [←integral_zero (μ:=τ) (G:=ℝ)]
        apply integral_congr_ae
        filter_upwards [hEarly t ht (le_of_not_gt hta)] with y hy
        simp [hy]
      simp [commonM21AnnulusAngle,he]
  exact ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hN₁).congr hEN.symm,
    ((integrable_indicator_iff measurableSet_Ioi).mpr hQ₁).congr hEQ.symm⟩
end YauGap.Recovery
