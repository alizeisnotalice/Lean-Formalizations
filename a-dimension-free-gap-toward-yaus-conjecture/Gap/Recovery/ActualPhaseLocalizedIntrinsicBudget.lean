module
public import Gap.Recovery.ActualPhaseLocalizedOverlap
public import Gap.Recovery.ActualPhaseLocalizedBounds
public import Gap.Recovery.Section10.ActualPhaseFormCostMeasurable
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def localizedWeightStress (v:Amb (I k).dim→Amb (I k).dim)(i:ℕ)(t:ℝ):ℝ≥0∞:=
  ∫⁻x,ENNReal.ofReal ((S.localizedJointCutoff i t x)^2*
    ⟪(I k).A x ((amplitudeLevel i)⁻¹ • v x),(amplitudeLevel i)⁻¹ • v x⟫_ℝ)∂weighted (I k).ρ

theorem localizedWeightStress_measurable (v:Amb (I k).dim→Amb (I k).dim)(hv:Measurable v)
    (i:ℕ)(hi:i∈P.indices):Measurable (S.localizedWeightStress v i):=by
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  let n:=(I k).dim
  let q:Amb n→Amb n:=(amplitudeLevel i)⁻¹ • v
  have hq:Measurable q:=hv.const_smul _
  have hg:Measurable (fun x=>⟪(I k).A x (q x),q x⟫_ℝ):=
    ((continuous_fst.clm_apply continuous_snd : Continuous (fun z:End n×Amb n=>z.1 z.2)).measurable.comp
      ((I k).pair.2.1.continuous.measurable.prodMk hq)).inner hq
  exact (((S.localizedJointCutoff_measurable i hi).pow_const 2).mul (hg.comp measurable_snd)).ennreal_ofReal.lintegral_prod_right'

/-- A single integrated physical receiver for every derivative field
whose four genuine costs are paid by w, F and two stationary fields.
The dyadic ζ-overlap is used exactly once for each stationary field. -/
theorem localized_intrinsic_budget_receiver {D₀ V:ℝ}(hD:0≤D₀)(hV:0≤V)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
        (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    (hM:(graphClipNorm (p k) (I k).pair (r.s k) (recoverySelectedMajorant I r p k))^2≤V)
    (g:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)
    (hRow:∀i∈P.indices,∀t∈Ioc 0 T,∀ᵐx∂weighted (I k).ρ,
      let A:=(I k).A x
      let ζ:=S.localizedJointCutoff i t x
      let dw:=S.wJets.d i t x
      let dF:=S.second.G i (t,x)
      let dM:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i x
      let df:=gradS (P.list.f i) x
      ⟪A (g i t x),g i t x⟫_ℝ≤D₀*(⟪A dw,dw⟫_ℝ+⟪A dF,dF⟫_ℝ+ζ^2*⟪A dM,dM⟫_ℝ+ζ^2*⟪A df,df⟫_ℝ)):
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal ⟪(I k).A x (g i t x),g i t x⟫_ℝ ∂weighted (I k).ρ)≤
      ENNReal.ofReal D₀*(ENNReal.ofReal C+ENNReal.ofReal phaseExteriorOverlapBound*(ENNReal.ofReal V+4)):=by
  let n:=(I k).dim
  let A:=(I k).A
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let M:=recoverySelectedMajorant I r p k
  let v:=roundH2Gradient M
  let q:=gradS (r.a k)
  let W:=S.wJets.formCost
  let F:=S.second.formCost
  let U:=S.localizedWeightStress v
  let Z:=S.localizedWeightStress q
  have hvm:Measurable v:=(Lp.stronglyMeasurable _).measurable
  have hqm:Measurable q:=(contDiff_gradS (r.smooth k).2.1).continuous.measurable
  have hUm i hi:=S.localizedWeightStress_measurable v hvm i hi
  have hZm i hi:=S.localizedWeightStress_measurable q hqm i hi
  have hWm i hi:Measurable (W i):=(S.phase_formCosts_measurable i hi).1
  have hFm i hi:Measurable (F i):=(S.phase_formCosts_measurable i hi).2
  let E (u:Amb n→Amb n)(x:Amb n):ℝ≥0∞:=ENNReal.ofReal ⟪A x (u x),u x⟫_ℝ
  have hmE (u:Amb n→Amb n)(hu:Measurable u):Measurable (E u):=
    (((continuous_fst.clm_apply continuous_snd : Continuous (fun z:End n×Amb n=>z.1 z.2)).measurable.comp
      ((I k).pair.2.1.continuous.measurable.prodMk hu)).inner hu).ennreal_ofReal
  have hR (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
      (∫⁻x,E (g i t) x∂τ)≤ENNReal.ofReal D₀*(W i t+F i t+U i t+Z i t):=by
    let dw:=S.wJets.d i t
    let dF:=fun x=>S.second.G i (t,x)
    let ζ:=S.localizedJointCutoff i t
    let dM:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i
    let df:=gradS (P.list.f i)
    let H x:=ENNReal.ofReal (ζ x^2*⟪A x (dM x),dM x⟫_ℝ)
    let J x:=ENNReal.ofReal (ζ x^2*⟪A x (df x),df x⟫_ℝ)
    have hζm:Measurable ζ:=Measurable.of_uncurry_left (S.localizedJointCutoff_measurable i hi)
    have hAm:Measurable A:=(I k).pair.2.1.continuous.measurable
    have hEw:=hmE dw (Measurable.of_uncurry_left (S.wJets.hdm i hi))
    have hEF:=hmE dF ((S.second.fields i hi).2.1.comp (measurable_const.prodMk measurable_id))
    have hH:Measurable H:=((hζm.pow_const 2).mul
      (((continuous_fst.clm_apply continuous_snd : Continuous (fun z:End n×Amb n=>z.1 z.2)).measurable.comp
      (hAm.prodMk (hvm.const_smul (amplitudeLevel i)⁻¹))).inner (hvm.const_smul (amplitudeLevel i)⁻¹))).ennreal_ofReal
    have hJ:Measurable J:=((hζm.pow_const 2).mul
      (((continuous_fst.clm_apply continuous_snd : Continuous (fun z:End n×Amb n=>z.1 z.2)).measurable.comp
      (hAm.prodMk (contDiff_gradS (P.list.f_smooth i)).continuous.measurable)).inner
      (contDiff_gradS (P.list.f_smooth i)).continuous.measurable)).ennreal_ofReal
    have hp:∀ᵐ x∂τ,E (g i t) x≤ENNReal.ofReal D₀*(E dw x+E dF x+H x+J x):=by
      filter_upwards [hRow i hi t ht,(I k).pair.2.2.1.2.2.2.1] with x hx hxA
      have hP:=hxA.2.2.1
      unfold E H J
      rw [←ENNReal.ofReal_add (hP _) (hP _),
        ←ENNReal.ofReal_add (add_nonneg (hP _) (hP _)) (mul_nonneg (sq_nonneg _) (hP _)),
        ←ENNReal.ofReal_add (add_nonneg (add_nonneg (hP _) (hP _)) (mul_nonneg (sq_nonneg _) (hP _)))
          (mul_nonneg (sq_nonneg _) (hP _)),←ENNReal.ofReal_mul hD]
      exact ENNReal.ofReal_le_ofReal hx
    refine (lintegral_mono_ae hp).trans ?_
    have hM1:Measurable (fun x=>E dw x+E dF x):=hEw.add hEF
    have hM2:Measurable (fun x=>E dw x+E dF x+H x):=hM1.add hH
    have hM3:Measurable (fun x=>E dw x+E dF x+H x+J x):=hM2.add hJ
    rw [lintegral_const_mul _ hM3,lintegral_add_left hM2,lintegral_add_left hM1,lintegral_add_left hEw]
    apply mul_le_mul' le_rfl
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact le_add_of_nonneg_left bot_le
    · rw [←S.second.domain_stress_lintegral i hi t]
      unfold F ActualPhaseSecondMarkerData.formCost
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _))))
    · rfl
    · apply le_of_eq
      apply lintegral_congr
      intro x
      simp only [J,Z,localizedWeightStress,df,q]
      change ENNReal.ofReal (ζ x^2*⟪A x (gradS ((amplitudeLevel i)⁻¹ • r.a k) x),gradS ((amplitudeLevel i)⁻¹ • r.a k) x⟫_ℝ)=_
      rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply]
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal D₀*(W i t+F i t+U i t+Z i t)) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    exact hR i hi ht
  · have hSumM (i:ℕ)(hi:i∈P.indices):Measurable (fun t=>W i t+F i t+U i t+Z i t):=
      (((hWm i hi).add (hFm i hi)).add (hUm i hi)).add (hZm i hi)
    rw [recoveryBracket_const_mul _ _ _ hSumM,
      recoveryBracket_add _ _ _ (F:=fun i t=>W i t+F i t+U i t) (fun i hi=>(show Measurable (fun t=>W i t+F i t+U i t) from ((hWm i hi).add (hFm i hi)).add (hUm i hi))),
      recoveryBracket_add _ _ _ (F:=fun i t=>W i t+F i t) (fun i hi=>(show Measurable (fun t=>W i t+F i t) from (hWm i hi).add (hFm i hi))),
      recoveryBracket_add _ _ _ (F:=W) hWm]
    apply mul_le_mul' le_rfl
    have hWF:recoveryBracket P.indices P.list.weight T W+recoveryBracket P.indices P.list.weight T F≤ENNReal.ofReal C:=
      (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
        ((le_add_of_nonneg_right bot_le).trans S.combinedBudget))
    have hM₀:recoveryBracket P.indices P.list.weight T U≤ENNReal.ofReal phaseExteriorOverlapBound*ENNReal.ofReal V:=
      (S.localized_stationary_overlap v hvm).trans (mul_le_mul' le_rfl
        ((recovery_graph_intrinsic_cost (p:=p k) (pair:=(I k).pair) (zero_lt_two.trans_le (I k).dim_ge) (r.scale_pos k) M).trans
          (ENNReal.ofReal_le_ofReal hM)))
    have hA₀:recoveryBracket P.indices P.list.weight T Z≤ENNReal.ofReal phaseExteriorOverlapBound*4:=
      (S.localized_stationary_overlap q hqm).trans (mul_le_mul' le_rfl
        ((recovery_smooth_graph_intrinsic_cost (p:=p k) (pair:=(I k).pair) (zero_lt_two.trans_le (I k).dim_ge)
          (r.scale_pos k) (r.a k) (r.smooth k).2.1).trans ((ENNReal.ofReal_le_ofReal hNorm).trans_eq (by norm_num))))
    exact (add_le_add (add_le_add hWF hM₀) hA₀).trans_eq (by rw [add_assoc,mul_add])
end ActualPhaseP18Data
end YauGap.Recovery
