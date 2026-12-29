module
public import R532.CFJLZ36AdjointFrequency
public import R532.CFJLZ36.WeightedLayer

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem adjointFrequency_bilinear {α σ:ℝ}(hα:0<α)(hσ:0≤σ)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)(v:GlideSchwartz):
    (∫η,(starRingEnd ℂ (adjointFrequency α σ T g η))*v η)=
      ∫y,(starRingEnd ℂ (g y))*actualEndpointMultiplier α σ 0 0 0 (T y) y (𝓕⁻ v):=by
  let W:=fun η:ℝ=>((actualJapanese (2*Real.pi*η)^(-σ):ℝ):ℂ)
  let P:=fun z:ℝ×ℝ=>Complex.exp ((adjointPhase α T z.1 z.2:ℝ)*Complex.I)
  let A:=fun z:ℝ×ℝ=>W z.2*P z*(starRingEnd ℂ (g z.1))*v z.2
  have hW:Measurable W:=Complex.continuous_ofReal.measurable.comp
    (((actualJapanese_smooth.continuous.measurable.comp (measurable_const.mul measurable_id)).pow_const _))
  have hP:Measurable P:=Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (adjointPhase_measurable α hT)).mul measurable_const)
  have hA:Measurable A:=(((hW.comp measurable_snd).mul hP).mul
    (Complex.continuous_conj.measurable.comp (hg.comp measurable_fst))).mul (v.continuous.measurable.comp measurable_snd)
  have hWA:∀η,‖W η‖≤1:=by
    intro η
    unfold W
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity [actualJapanese_ge_one (2*Real.pi*η)])]
    exact Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (by linarith)
  have hAI:Integrable A ((volume:Measure ℝ).prod volume):=by
    refine ((hI.norm).mul_prod v.integrable.norm).mono' hA.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z=>by
      unfold A P
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_conj,mul_one]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hWA z.2) (norm_nonneg _)).trans_eq (one_mul _)) (norm_nonneg _))
  calc
    _=∫η,∫y,A (y,η):=by
      apply integral_congr_ae
      exact ae_of_all _ (fun η=>by
        dsimp only
        rw [adjointFrequency_conj,←integral_const_mul,←integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ (fun y=>by unfold A W P;ring))
    _=∫y,∫η,A (y,η):=(integral_integral_swap hAI).symm
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by
        dsimp only
        rw [adjointForward_integral,←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun η=>by unfold A W P adjointPhase;ring))

theorem adjointWeak2_lorentzPair_of_restricted {M:ℝ→ℝ≥0∞}(hM:Measurable M){a:ℝ}(ha:0≤a)
    (h:∀D:Set ℝ,MeasurableSet D→0<volume D→volume D<⊤→∀t:ℝ,0<t→
      (∀x∈D,ENNReal.ofReal t≤M x)→t*Real.sqrt (volume.real D)≤a)
    {g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    (∫⁻y,M y*ENNReal.ofReal ‖g y‖)≤ENNReal.ofReal (2*a)*lorentzLayer (fun y=>‖g y‖):=by
  let b:=fun y=>‖g y‖
  have hL:=layerWeighted (b:=b) hg.norm (fun y=>norm_nonneg _) hM (p:=1) zero_lt_one
  simp only [sub_self,Real.rpow_zero,Real.rpow_one,ENNReal.ofReal_one,one_mul,div_self one_ne_zero] at hL
  rw [←hL]
  calc
    _≤∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (2*a)*tailDistribution b u:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      have hE:MeasurableSet {y|u<b y}:=measurableSet_lt measurable_const hg.norm
      have hEfin:volume {y|u<b y}<⊤:=hI.measure_norm_gt_lt_top hu
      exact adjointWeak2_setIntegral hM ha h hE hEfin
    _=_:=by
      rw [lintegral_const_mul _ (tailDistribution_measurable b)]
      rfl

theorem adjointWeak2_frequency_test {α σ:ℝ}(hα:0<α)(hσ:0<σ)
    (hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y,|T y|≤1)→∀{g:ℝ→ℂ},Measurable g→Integrable g→
      ∀v:GlideSchwartz,‖∫η,(starRingEnd ℂ (adjointFrequency α σ T g η))*v η‖ₑ≤
        (ENNReal.ofReal C*lorentzLayer (fun y=>‖g y‖))*eLpNorm v 2 volume:=by
  obtain ⟨C,hC,hTest⟩:=actualMixedWeak_real_test hWeak
  refine ⟨2*C,by positivity,?_⟩
  intro T hT hTime g hg hI v
  let f:GlideSchwartz:=𝓕⁻ v
  let M:=actualEndpointMaximal α σ 0 0 0 f
  let a:=C*(eLpNorm f 2 volume).toReal
  have hM:Measurable M:=actualEndpointMaximal_measurable hα hσ 0 0 0 f
  have ha:0≤a:=by unfold a;positivity
  have hRest:∀D:Set ℝ,MeasurableSet D→0<volume D→volume D<⊤→∀t:ℝ,0<t→
      (∀x∈D,ENNReal.ofReal t≤M x)→t*Real.sqrt (volume.real D)≤a:=by
    intro D hD hD0 hDfin t ht hBig
    have H:=hTest f D hD (subset_univ _) hD0 hDfin t ht hBig
    have hv:((1/(2:ℝ≥0∞)).toReal)=(1/2:ℝ):=by norm_num
    simpa only [hv,Real.sqrt_eq_rpow,a] using H
  have hP: (∫⁻y,M y*ENNReal.ofReal ‖g y‖)≤ENNReal.ofReal (2*a)*lorentzLayer (fun y=>‖g y‖):=
    adjointWeak2_lorentzPair_of_restricted hM ha hRest hg hI
  rw [adjointFrequency_bilinear hα hσ.le hT hg hI]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have H:(∫⁻y,‖(starRingEnd ℂ (g y))*actualEndpointMultiplier α σ 0 0 0 (T y) y f‖ₑ)≤
      ∫⁻y,M y*ENNReal.ofReal ‖g y‖:=by
    apply lintegral_mono
    intro y
    dsimp only
    rw [eNorm_mul,←ofReal_norm,Complex.norm_conj,mul_comm,←ofReal_norm]
    exact mul_le_mul_left (actualEndpoint_maximal_norm_le hα hσ (hTime y) 0 0 0 y f) _
  refine H.trans (hP.trans_eq ?_)
  have hL2:eLpNorm f 2 volume=eLpNorm v 2 volume:=by
    have H:=SchwartzMap.norm_fourier_toL2_eq f
    rw [show (𝓕 f)=v by unfold f;rw [fourier_fourierInv_eq],SchwartzMap.norm_toLp,SchwartzMap.norm_toLp] at H
    exact (ENNReal.toReal_eq_toReal_iff' (v.eLpNorm_lt_top 2 volume).ne (f.eLpNorm_lt_top 2 volume).ne).mp H |>.symm
  unfold a
  rw [mul_assoc,ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)),ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_toReal (f.eLpNorm_lt_top 2 volume).ne,hL2,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  ac_rfl

end
end R532.CFJLZ36
