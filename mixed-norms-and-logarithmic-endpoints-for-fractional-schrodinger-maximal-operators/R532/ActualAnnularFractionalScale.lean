module
public import R532.ActualAnnularFractionalChart
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

def fractionalPhase (α:ℝ)(ξ:ℝ):ℝ:=|ξ|^α

theorem fractional_chart_amplitude (α:ℝ)(h:ℝ→ℂ)(a b ν:ℝ)(z:Plane):
    ‖actualPhaseEvolution (fractionalChart α ν) (actualScaledFrequency h a b ν 8) (fun _=>1) (z.1/8,z.2)‖=
      physicalIntervalAmplitude (fractionalPhase α) h z a b:=by
  let q:=Complex.exp (-(Complex.I*((z.1*ν:ℝ):ℂ)))
  let F:=fun ξ=>physicalPhaseDensity (fractionalPhase α) ((Ico a b).indicator h) z ξ
  have he:∀η,physicalPhaseDensity (fractionalChart α ν) (actualScaledFrequency h a b ν 8) (z.1/8,z.2) η=
      (q/(8:ℂ))*F (ν+η/8):=by
    intro η
    have hp:z.1/8*η+z.2*fractionalChart α ν η=
      z.1*(ν+η/8)+z.2*fractionalPhase α (ν+η/8)-z.1*ν:=by
      unfold fractionalChart fractionalPhase
      ring
    unfold F physicalPhaseDensity actualScaledFrequency
    dsimp only [Prod.fst,Prod.snd]
    rw[hp]
    push_cast
    rw[mul_sub,Complex.exp_sub]
    unfold q
    rw[Complex.exp_neg]
    push_cast
    ring
  unfold actualPhaseEvolution
  simp only[one_mul]
  simp_rw[he]
  rw[integral_const_mul,real_affine_frequency_integral F ν (by norm_num),Complex.real_smul]
  have hF:(∫ξ,F ξ)=∫ξ in Ico a b,physicalPhaseDensity (fractionalPhase α) h z ξ:=by
    unfold F
    rw[←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      by_cases hx:ξ∈Ico a b <;> simp[physicalPhaseDensity,hx]
  rw[hF]
  change ‖q/8*(8*(∫ξ in Ico a b,physicalPhaseDensity (fractionalPhase α) h z ξ))‖=_
  rw[show q/8*(8*(∫ξ in Ico a b,physicalPhaseDensity (fractionalPhase α) h z ξ))=q*(∫ξ in Ico a b,physicalPhaseDensity (fractionalPhase α) h z ξ) by ring,norm_mul]
  have hq:‖q‖=1:=by unfold q;rw[Complex.norm_exp];simp[Complex.mul_re]
  rw[hq,one_mul]
  rfl

theorem fractional_chart_input (α:ℝ)(f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (a b ν:ℝ)(hOne:∀ξ∈Icc (8*(a-ν)) (8*(b-ν)),localFrequencyCutoff ξ=1)(z:Plane):
    let g:=mixedScaledInput f χ hχ D hD hχD a b ν 8 (by norm_num)
    ‖actualPhaseEvolution (fractionalChart α ν) (physicalFrequencyCutoff g localFrequencyCutoff) (fun _=>1) (z.1/8,z.2)‖=
      physicalIntervalAmplitude (fractionalPhase α) (physicalFrequencyCutoff f χ) z a b:=by
  let g:=mixedScaledInput f χ hχ D hD hχD a b ν 8 (by norm_num)
  let h:=mixedScaledFrequency f χ hχ D hD hχD a b ν 8 (by norm_num)
  let H:=actualScaledFrequency (physicalFrequencyCutoff f χ) a b ν 8
  have he:h=ᵐ[volume]H:=scaledFreqVector_ae _ _ _ _ _ _ _ (by norm_num)
  have hSup:Function.support H⊆Icc (8*(a-ν)) (8*(b-ν)):=actualScaledFrequency_support_general _ _ _ _ _ (by norm_num)
  have hEq:physicalFrequencyCutoff g localFrequencyCutoff=ᵐ[volume]H:=by
    have hFour:(𝓕 g:LineL2)=h:=fourier_fourierInv_eq h
    filter_upwards[he] with ξ hx
    unfold physicalFrequencyCutoff
    rw[hFour,hx]
    by_cases hh:H ξ=0
    · rw[hh,mul_zero]
    · rw[hOne ξ (hSup hh),one_mul]
  change ‖actualPhaseEvolution (fractionalChart α ν) (physicalFrequencyCutoff g localFrequencyCutoff) (fun _=>1) (z.1/8,z.2)‖=_
  rw[actualPhaseEvolution_congr _ _ _ hEq]
  exact fractional_chart_amplitude α _ a b ν z
end
end R532
