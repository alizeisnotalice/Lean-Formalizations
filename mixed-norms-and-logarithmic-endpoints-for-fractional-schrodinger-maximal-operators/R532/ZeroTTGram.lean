module
public import R532.ZeroTTKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem zeroTT_frequency_bilinear {α σ:ℝ}(hα:0<α)(hσ:0≤σ)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g){v:ℝ→ℂ}(hv:Measurable v)(hvI:Integrable v):
    (∫η,(starRingEnd ℂ (adjointFrequency α σ T g η))*v η)=
      ∫y,(starRingEnd ℂ (g y))*(∫η,((actualJapanese (2*Real.pi*η)^(-σ):ℝ):ℂ)*
        Complex.exp ((adjointPhase α T y η:ℝ)*Complex.I)*v η):=by
  let W:=fun η:ℝ=>((actualJapanese (2*Real.pi*η)^(-σ):ℝ):ℂ)
  let P:=fun z:ℝ×ℝ=>Complex.exp ((adjointPhase α T z.1 z.2:ℝ)*Complex.I)
  let A:=fun z:ℝ×ℝ=>W z.2*P z*(starRingEnd ℂ (g z.1))*v z.2
  have hW:Measurable W:=Complex.continuous_ofReal.measurable.comp
    (((actualJapanese_smooth.continuous.measurable.comp (measurable_const.mul measurable_id)).pow_const _))
  have hP:Measurable P:=Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (adjointPhase_measurable α hT)).mul measurable_const)
  have hA:Measurable A:=(((hW.comp measurable_snd).mul hP).mul
    (Complex.continuous_conj.measurable.comp (hg.comp measurable_fst))).mul (hv.comp measurable_snd)
  have hWA:∀η,‖W η‖≤1:=by
    intro η
    unfold W
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity [actualJapanese_ge_one (2*Real.pi*η)])]
    exact Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (by linarith)
  have hAI:Integrable A ((volume:Measure ℝ).prod volume):=by
    refine ((hI.norm).mul_prod hvI.norm).mono' hA.aestronglyMeasurable ?_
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
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun η=>by unfold A W P adjointPhase;ring))


def zeroTTFrequencyCut (α s N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  (actualEndpointCutoff (2*Real.pi*η/N):ℂ)*adjointFrequency α s T g η

theorem zeroTT_frequencyCut_continuous {α:ℝ}(hα:0<α)(s N:ℝ)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    Continuous (zeroTTFrequencyCut α s N T g):=
  (Complex.continuous_ofReal.comp (actualEndpointCutoff_smooth.continuous.comp
    ((continuous_const.mul continuous_id).div_const _))).mul (adjointFrequency_continuous hα s hT hg hI)

theorem zeroTT_frequencyCut_compact (α s:ℝ){N:ℝ}(hN:0<N)(T:ℝ→ℝ)(g:ℝ→ℂ):
    HasCompactSupport (zeroTTFrequencyCut α s N T g):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -4*N) (b:=4*N))
  intro η hη
  have h0:η∈Function.support (truncatedAdjointAmplitude actualEndpointCutoff s N):=by
    intro hn
    unfold truncatedAdjointAmplitude at hn
    rcases mul_eq_zero.mp hn with h|h
    · exact hη (by simp [zeroTTFrequencyCut,h])
    · exact (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) _).ne') h
  exact truncatedAdjointAmplitude_support actualEndpointCutoff_zero s hN h0

theorem zeroTT_frequencyCut_mem {α:ℝ}(hα:0<α)(s:ℝ){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    MemLp (zeroTTFrequencyCut α s N T g) 2 volume:=
  (zeroTT_frequencyCut_continuous hα s N hT hg hI).memLp_of_hasCompactSupport
    (zeroTT_frequencyCut_compact α s hN T g)

theorem zeroTT_shift_raw (α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η t:ℝ):
    adjointRaw α (fun y=>T y-t) g η=
      Complex.exp ((t*|2*Real.pi*η|^α:ℝ)*Complex.I)*adjointRaw α T g η:=by
  unfold adjointRaw
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    unfold adjointPhase
    dsimp only
    rw [←mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    ring)

theorem zeroTT_gram_row (α s:ℝ){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)(y:ℝ):
    (∫η,((actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*
      Complex.exp ((adjointPhase α T y η:ℝ)*Complex.I)*
      ((zeroTTChi (2*Real.pi*η/N):ℂ)*adjointFrequency α s T g η))=
      ∫z,actualSmoothTruncatedKernel zeroTTChi 4 N α (2*s) 0 0 0 (T y-T z) (y-z)*g z:=by
  have H:=congrFun (truncatedAdjoint_inverse zeroTTChi_smooth.continuous zeroTTChi_zero α (2*s) (2*s) hN (hT.sub_const (T y)) hg hI) y
  unfold truncatedAdjoint at H
  simp only [sub_self,Real.rpow_zero,Complex.ofReal_one,one_mul,neg_sub] at H
  rw [H,Real.fourierInv_eq']
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by
    dsimp only
    rw [truncatedAdjointSpectrum,zeroTT_shift_raw,sub_self,Real.rpow_zero,Complex.ofReal_one,one_mul]
    unfold truncatedAdjointAmplitude adjointFrequency adjointPhase
    rw [smul_eq_mul,Real.inner_apply]
    have hJ:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
    have hpow:=Real.rpow_add hJ (-s) (-s)
    rw [show -s+(-s)= -(2*s) by ring] at hpow
    rw [hpow,Complex.ofReal_mul]
    have he:Complex.exp ((2*Real.pi*η*y+T y*|2*Real.pi*η|^α:ℝ)*Complex.I)=
        Complex.exp ((2*Real.pi*η*y:ℝ)*Complex.I)*Complex.exp ((T y*|2*Real.pi*η|^α:ℝ)*Complex.I):=by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring

    rw [he]
    push_cast
    ring)

theorem zeroTT_gram_identity {α:ℝ}(hα:0<α){s:ℝ}(hs:0≤ s){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    ((∫η,‖zeroTTFrequencyCut α s N T g η‖^2):ℂ)=
      ∫y,(starRingEnd ℂ (g y))*(∫z,actualSmoothTruncatedKernel zeroTTChi 4 N α (2*s) 0 0 0 (T y-T z) (y-z)*g z):=by
  let Z:=adjointFrequency α s T g
  let V:=fun η:ℝ=>(zeroTTChi (2*Real.pi*η/N):ℂ)*Z η
  have hV:Continuous V:=(Complex.continuous_ofReal.comp
    (zeroTTChi_smooth.continuous.comp ((continuous_const.mul continuous_id).div_const _))).mul
    (adjointFrequency_continuous hα s hT hg hI)
  have hVS:HasCompactSupport V:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -4*N) (b:=4*N))
    intro η hη
    apply truncatedAdjointAmplitude_support zeroTTChi_zero s hN
    intro h
    rcases mul_eq_zero.mp h with h0|h0
    · exact hη (by simp [V,h0])
    · exact (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) _).ne') h0
  have hVI:Integrable V:=hV.integrable_of_hasCompactSupport hVS
  have H:=zeroTT_frequency_bilinear hα hs hT hg hI hV.measurable hVI
  refine Eq.trans ?_ (H.trans ?_)
  · apply integral_congr_ae
    exact ae_of_all _ (fun η=>by
      dsimp only
      unfold zeroTTFrequencyCut V zeroTTChi Z
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (actualEndpointCutoff_nonneg _)]
      push_cast
      let c:ℂ:=actualEndpointCutoff (2*Real.pi*η/N)
      let z:=adjointFrequency α s T g η
      change (c*(‖z‖:ℂ))^2=starRingEnd ℂ z*(c^2*z)
      rw [show starRingEnd ℂ z*(c^2*z)=c^2*(z*starRingEnd ℂ z) by ring,Complex.mul_conj']
      ring)
  · apply integral_congr_ae
    exact ae_of_all _ (fun y=>by dsimp only;rw [show (∫η,((actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*
      Complex.exp ((adjointPhase α T y η:ℝ)*Complex.I)*V η)=
        ∫z,actualSmoothTruncatedKernel zeroTTChi 4 N α (2*s) 0 0 0 (T y-T z) (y-z)*g z from zeroTT_gram_row α s hN hT hg hI y])

end
end R532
