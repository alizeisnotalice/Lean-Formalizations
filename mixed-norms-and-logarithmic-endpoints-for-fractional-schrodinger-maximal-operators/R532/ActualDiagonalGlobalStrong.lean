module
public import R532.ActualDiagonalLowStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def diagonalGlobalOutput (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):ℂ:=∫ξ,diagonalWeightedPhase α s T g x ξ

theorem diagonalGlobal_split (α s:ℝ)(hα:0≤α)(hs:0≤s)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    diagonalGlobalOutput α s T g x=diagonalHighOutput α s T g x+diagonalLowOutput α s T g x:=by
  unfold diagonalGlobalOutput diagonalHighOutput diagonalLowOutput
  let F:=diagonalWeightedPhase α s T g x
  have hF:=diagonalWeightedPhase_integrable α s hα hs T g x
  have hLow:Integrable (fun ξ=>diagonalLow (2*ξ)*F ξ):=by
    apply hF.norm.mono
    · exact ((diagonalLow_smooth.continuous.measurable.comp (measurable_const.mul measurable_id)).mul
        (diagonalWeightedPhase_measurable α s hα T g x)).aestronglyMeasurable
    · exact ae_of_all _ fun ξ=>by rw[norm_mul,norm_norm];exact mul_le_of_le_one_left (norm_nonneg _) (diagonalLow_norm _)
  have hHigh:Integrable (fun ξ=>(1-diagonalLow (2*ξ))*F ξ):=by
    convert hF.sub hLow using 1
    funext ξ
    simp only[Pi.sub_apply]
    ring
  rw[←integral_add hHigh hLow]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by dsimp only;ring

theorem diagonalGlobal_measurable (α s:ℝ)(hα:0≤α)(T:ℝ→ℝ)(hT:Measurable T)(g:LinePacket):
    Measurable (diagonalGlobalOutput α s T g):=by
  have hFour:Measurable (angularFourier g):=by
    rw[show angularFourier g=((𝓕 (diagonalNormalize g):LinePacket):ℝ→ℂ) from funext (fun ξ=>(diagonalNormalize_fourier g ξ).symm)]
    exact (𝓕 (diagonalNormalize g)).continuous.measurable
  have hφ:Measurable (fractionalPhase α):=by unfold fractionalPhase;exact (Real.continuous_rpow_const hα).measurable.comp continuous_abs.measurable
  apply (MeasureTheory.StronglyMeasurable.integral_prod_right (f:=fun x ξ=>diagonalWeightedPhase α s T g x ξ) ?_).measurable
  have H:Measurable (fun z:ℝ×ℝ=>physicalPhaseDensity (fractionalPhase α) (angularFourier g) (z.1,T z.1) z.2):=
    (physicalPhaseDensity_measurable _ _ hφ hFour).comp ((measurable_fst.prodMk (hT.comp measurable_fst)).prodMk measurable_snd)
  exact (((diagonalWeight_smooth (by norm_num) 1 (-s/2)).continuous.measurable.comp measurable_snd).mul H).stronglyMeasurable

theorem diagonalGlobal_strong {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖diagonalGlobalOutput α (α/(2*p)) T g x‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  let s:=α/(2*p)
  have hs:0<s:=div_pos hα (by positivity)
  have hp0:0<p:=by linarith
  obtain ⟨H,hH,hHigh⟩:=diagonalPartition_high_strong hα hα1 hp hp3 hpr hBroad
  obtain ⟨L,hL,hLow⟩:=diagonalLow_strong hα hα1 hs (show 1<p by linarith)
  refine ⟨2^p*(H+L),by positivity,?_⟩
  intro T hT hTb g
  have hHi:Measurable (diagonalHighOutput α s T g):=by
    apply measurable_of_tendsto_metrizable (f:=fun n=>diagonalFiniteOutput α p T diagonalWider n
      (fun j=>diagonalProjectedPacket s j g))
    · intro n;exact diagonalFiniteOutput_measurable α p T hT diagonalWider diagonalWider_smooth.continuous.measurable n _
    · exact tendsto_pi_nhds.mpr fun x=>diagonalPartition_high_limit α p hα.le hp0 T g x
  have hLo:Measurable (diagonalLowOutput α s T g):=by
    have he:diagonalLowOutput α s T g=fun x=>diagonalGlobalOutput α s T g x-diagonalHighOutput α s T g x:=by
      funext x;rw[diagonalGlobal_split α s hα.le hs.le T g];ring
    rw[he];exact (diagonalGlobal_measurable α s hα.le T hT g).sub hHi
  let A:=fun x=>‖diagonalHighOutput α s T g x‖ₑ^p
  let B:=fun x=>‖diagonalLowOutput α s T g x‖ₑ^p
  have hPoint(x:ℝ):‖diagonalGlobalOutput α s T g x‖ₑ^p≤(2:ℝ≥0∞)^p*(A x+B x):=by
    rw[diagonalGlobal_split α s hα.le hs.le T g]
    let a:=‖diagonalHighOutput α s T g x‖ₑ
    let b:=‖diagonalLowOutput α s T g x‖ₑ
    refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le).trans ?_
    change (a+b)^p≤(2:ℝ≥0∞)^p*(a^p+b^p)
    rcases le_total a b with hab|hba
    · have H':a+b≤2*b:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H' hp0.le).trans (by rw[ENNReal.mul_rpow_of_nonneg _ _ hp0.le];gcongr;exact le_add_self)
    · have H':a+b≤2*a:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H' hp0.le).trans (by rw[ENNReal.mul_rpow_of_nonneg _ _ hp0.le];gcongr;exact le_self_add)
  calc
    _≤∫⁻x,(2:ℝ≥0∞)^p*(A x+B x):=lintegral_mono hPoint
    _=(2:ℝ≥0∞)^p*((∫⁻x,A x)+(∫⁻x,B x)):=by
      have hA:Measurable A:=hHi.eNorm.pow_const p
      have hB:Measurable B:=hLo.eNorm.pow_const p
      have hAB:Measurable (fun x=>A x+B x):=hA.add hB
      rw[lintegral_const_mul _ hAB,lintegral_add_left hA]
    _≤(2:ℝ≥0∞)^p*(ENNReal.ofReal (H*(∫x,‖g x‖^p))+ENNReal.ofReal (L*(∫x,‖g x‖^p))):=
      mul_le_mul_right (add_le_add (hHigh T hT hTb g) (hLow T hTb g)) _
    _=_:=by
      rw[←ENNReal.ofReal_add (mul_nonneg hH (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg hL (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)),
        ←add_mul,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
      rw[←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
end
end R532
