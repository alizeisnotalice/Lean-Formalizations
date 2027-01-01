module
public import Gap.Recovery.Section10.ActualPhaseP32PairIntegrable
public import Gap.Recovery.Section10.ActualPhaseP32ChiPair
public import Gap.Recovery.Section10.PhaseSignedRowLinear
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

def phaseP32RoundAggregate {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h:ℝ):ℝ:=
    ∑i∈P.indices,(amplitudeLevel i)^2*(∫t,r.s k*(∫x,⟪u i t x,
      roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x⟫_ℝ∂round (I k).dim)∂logTime T)

def ActualPhaseP32BaseData.mixedLeadingError {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
    (Y:ActualPhaseP32BaseData P hφ hφB h)(S:ActualPhaseP18Data P δ C hδ)(e:ℝ→ℝ):ℝ:=
    let Z(z:PhaseProduct (I k).dim):=e (r.a k z.1/amplitudeLevel z.2.1) • Y.base S z
    let ν:=dyadicLogTime P.indices T
    (∫z,⟪(I k).A z.1 (gradS (r.a k) z.1),Z z⟫_ℝ∂(weighted (I k).ρ).prod ν)-
      (r.s k/2)*(∫z,⟪gradS (r.a k) z.1,Z z⟫_ℝ∂(round (I k).dim).prod ν)

set_option maxHeartbeats 3500000 in
theorem phaseP32_aggregate_bound (S:ActualPhaseP18Data P δ C hδ)
    {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)(hψ:ContDiff ℝ ∞ ψ)
    {D:ℝ}(hD:0≤D)(hψD:∀v,|deriv ψ v|≤D)
    {h:ℝ}(hh:0≤h)(Y:ActualPhaseP32BaseData P hφ.continuous.measurable hφB h)
    (hBase:MemLp (Y.base S) 2 ((round (I k).dim).prod (dyadicLogTime P.indices T)))
    {A₀ R₀:ℝ≥0∞}(hA₀:A₀<⊤)(hR₀:R₀<⊤)
    (hChiA:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      |⟪(I k).A x (S.second.phaseP32ChiD ψ i t x),roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x⟫_ℝ|
      ∂weighted (I k).ρ)≤A₀)
    (hChiR:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*|⟪S.second.phaseP32ChiD ψ i t x,roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x⟫_ℝ|)
      ∂round (I k).dim)≤R₀):
    ENNReal.ofReal |phaseP32RoundAggregate (P:=P) hφ.continuous.measurable hφB
        (S.second.displacementMarkerGradient ψ) h|≤
      2*phaseRowEnergyBracket (P:=P) hφ.continuous.measurable hφB (S.second.displacementMarkerGradient ψ) h+
        2*A₀+R₀+2*ENNReal.ofReal |Y.mixedLeadingError S (deriv ψ)|:=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let μ:=round n
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let A:=(I k).A
  let u:=S.second.phaseP32ChiD ψ
  let w:=S.second.phaseP32LeadingD ψ
  let d:=S.second.displacementMarkerGradient ψ
  let v i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
  let m i:=(amplitudeLevel i)^2
  have hm (i:ℕ):0<m i:=sq_pos_of_pos (amplitudeLevel_pos i)
  have hWeight:P.list.weight=(fun i=>ENNReal.ofReal (m i)):=by
    funext i
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  let aχ i t:=∫x,⟪A x (u i t x),v i t x⟫_ℝ∂τ
  let rχ i t:=s*(∫x,⟪u i t x,v i t x⟫_ℝ∂μ)
  let aL i t:=∫x,⟪A x (w i t x),v i t x⟫_ℝ∂τ
  let rL i t:=s*(∫x,⟪w i t x,v i t x⟫_ℝ∂μ)
  let aF i t:=∫x,⟪A x (d i t x),v i t x⟫_ℝ∂τ
  let rF i t:=s*(∫x,⟪d i t x,v i t x⟫_ℝ∂μ)
  let sum(g:ℕ→ℝ→ℝ):=∑i∈P.indices,m i*(∫t,g i t∂logTime T)
  have haχm (i:ℕ)(hi:i∈P.indices):AEMeasurable (aχ i) (logTime T):=
    phaseRowPair_aemeasurable hφ.continuous.measurable hφB u h hh i (S.second.phaseP32_fields_borel hψ i hi).1
  have hrχm (i:ℕ)(hi:i∈P.indices):AEMeasurable (rχ i) (logTime T):=by
    obtain ⟨G,H,hG,hH,hGe,hHe⟩:=phaseScaledGraph_borel_jets (P:=P) hφ.continuous.measurable hφB h i
    have hu:Measurable (Function.uncurry (u i)):=(S.second.phaseP32_fields_borel hψ i hi).1
    let F t:=s*(∫x,⟪u i t x,G t x⟫_ℝ∂μ)
    have hF:Measurable F:=(hu.inner hG).stronglyMeasurable.integral_prod_right'.measurable.const_mul s
    refine hF.aemeasurable.congr ?_
    filter_upwards [logTime_ae_pos T] with t ht
    unfold F rχ
    congr 1
    apply integral_congr_ae
    filter_upwards [hGe t (mul_nonneg hh ht.le)] with x hx
    rw [hx]
  have hχA:recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal |aχ i t|)≤A₀:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans hChiA
    intro i hi
    exact ae_of_all _ fun t=>phase_signed_lintegral_abs τ _
  have hχR:recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal |rχ i t|)≤R₀:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans hChiR
    intro i hi
    apply ae_of_all
    intro t
    unfold rχ
    dsimp only
    rw [←integral_const_mul]
    refine (phase_signed_lintegral_abs μ _).trans ?_
    apply lintegral_mono
    intro x
    dsimp only
    rw [abs_mul,abs_of_nonneg hs.le]
  have haχI (i:ℕ)(hi:i∈P.indices):Integrable (aχ i) (logTime T):=
    phase_row_integrable_of_bracket P.indices m (fun i _=>hm i) T aχ haχm ((by rw [←hWeight];exact hχA.trans_lt hA₀):_) i hi
  have hrχI (i:ℕ)(hi:i∈P.indices):Integrable (rχ i) (logTime T):=
    phase_row_integrable_of_bracket P.indices m (fun i _=>hm i) T rχ hrχm ((by rw [←hWeight];exact hχR.trans_lt hR₀):_) i hi
  have hψ' : Continuous (deriv ψ):=(contDiff_infty_iff_deriv.mp hψ).2.continuous
  obtain ⟨haLI,hrLI⟩:=Y.actual_leading_pair_rows_integrable S hψ'.measurable hD hψD hh hBase
  have haLI' (i:ℕ)(hi:i∈P.indices):Integrable (aL i) (logTime T):=haLI i hi
  have hrLI' (i:ℕ)(hi:i∈P.indices):Integrable (rL i) (logTime T):=(hrLI i hi).const_mul s
  have hSlice (i:ℕ)(hi:i∈P.indices)(t:ℝ):
      aF i t=aχ i t+aL i t∧rF i t=rχ i t+rL i t:=by
    have hWm:Measurable (w i t):=Measurable.of_uncurry_left (S.second.phaseP32_fields_borel hψ i hi).2
    have hw:MemLp (w i t) 2 μ:=by
      have hf:MemLp (gradS (P.list.f i)) 2 μ:=memLp_roundSupport (round_support n) (contDiff_gradS (P.list.f_smooth i)).continuous
      refine (hf.norm.const_mul D).mono' hWm.aestronglyMeasurable ?_
      apply ae_of_all
      intro x
      unfold w ActualPhaseSecondMarkerData.phaseP32LeadingD
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (risingCutoff_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (risingCutoff_le_one _ _ _) (hψD _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)) (norm_nonneg _)
    have hd:MemLp (d i t) 2 μ:=(S.second.displacementMarker_jet hψ i hi t).2.1
    have hu:MemLp (u i t) 2 μ:=by
      apply (hd.sub hw).ae_eq
      exact ae_of_all _ fun x=>by
        have he:=S.second.phaseP32_split hψ i t x
        change d i t x=u i t x+w i t x at he
        rw [Pi.sub_apply,he,add_sub_cancel_right]
    have hτ (f:Amb n→Amb n)(hf:MemLp f 2 μ):MemLp f 2 τ:=(hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (p k).weighted_le
    have hUA:=phaseWeakStress_pair_integrable (I k).pair (hτ _ hu) (hτ _ (Lp.memLp (v i t)))
    have hWA:=phaseWeakStress_pair_integrable (I k).pair (hτ _ hw) (hτ _ (Lp.memLp (v i t)))
    have hUR:Integrable (fun x=>⟪u i t x,v i t x⟫_ℝ) μ:=by
      apply (L2.integrable_inner (𝕜:=ℝ) (hu.toLp _) (v i t)).congr
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx]
    have hWR:Integrable (fun x=>⟪w i t x,v i t x⟫_ℝ) μ:=by
      apply (L2.integrable_inner (𝕜:=ℝ) (hw.toLp _) (v i t)).congr
      filter_upwards [hw.coeFn_toLp] with x hx
      rw [hx]
    constructor
    · unfold aF aχ aL
      rw [←integral_add hUA hWA]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by dsimp only;rw [show d i t x=u i t x+w i t x from S.second.phaseP32_split hψ i t x,map_add,inner_add_left]
    · unfold rF rχ rL
      rw [←mul_add,←integral_add hUR hWR]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by dsimp only;rw [show d i t x=u i t x+w i t x from S.second.phaseP32_split hψ i t x,inner_add_left]
  have hSA:sum aF=sum aχ+sum aL:=by
    unfold sum
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←mul_add,←integral_add (haχI i hi) (haLI' i hi)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun t=>(hSlice i hi t).1
  have hSR:sum rF=sum rχ+sum rL:=by
    unfold sum
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←mul_add,←integral_add (hrχI i hi) (hrLI' i hi)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun t=>(hSlice i hi t).2
  obtain ⟨hReA,hReR⟩:=Y.actual_leading_pair_rows S hψ'.measurable hD hψD hh hBase
  have hDiff:Y.mixedLeadingError S (deriv ψ)=sum aL-sum rL/2:=by
    unfold ActualPhaseP32BaseData.mixedLeadingError sum aL rL
    dsimp only
    rw [hReA,hReR]
    congr 1
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul]
    dsimp only [m,s,w,v,μ,n,ActualPhaseSecondMarkerData.phaseP32LeadingD]
    ring
  have hReal:|sum rF|≤2*|sum aF|+2*|sum aχ|+|sum rχ|+2*|Y.mixedLeadingError S (deriv ψ)|:=by
    have he:sum rF=2*sum aF-2*sum aχ+sum rχ-2*Y.mixedLeadingError S (deriv ψ):=by rw [hSA,hSR,hDiff];ring
    rw [he]
    have h1:=abs_sub (2*sum aF-2*sum aχ+sum rχ) (2*Y.mixedLeadingError S (deriv ψ))
    have h2:=abs_add_le (2*sum aF-2*sum aχ) (sum rχ)
    have h3:=abs_sub (2*sum aF) (2*sum aχ)
    simp only [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)] at h1 h3
    linarith
  have hSumA:=phase_signed_row_bracket P.indices m (fun i=>(hm i).le) T aF
  have hSumχA:=phase_signed_row_bracket P.indices m (fun i=>(hm i).le) T aχ
  have hSumχR:=phase_signed_row_bracket P.indices m (fun i=>(hm i).le) T rχ
  rw [←hWeight] at hSumA hSumχA hSumχR
  have hA':ENNReal.ofReal |sum aχ|≤A₀:=hSumχA.trans hχA
  have hR':ENNReal.ofReal |sum rχ|≤R₀:=hSumχR.trans hχR
  change ENNReal.ofReal |sum rF|≤_
  refine (ENNReal.ofReal_le_ofReal hReal).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  simp only [ENNReal.ofReal_ofNat]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl hSumA) (mul_le_mul' le_rfl hA')) hR') le_rfl
end YauGap.Recovery
