module
public import R532.ActualAnnularPhysicalInput

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section

def physicalFrequencyL2 (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D):LineL2:=
  (physicalFrequencyCutoff_mem f χ hχ D hD hχD).toLp _

def physicalSmoothL2 (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D):LineL2:=
  𝓕⁻ (physicalFrequencyL2 f χ hχ D hD hχD)

theorem physicalFrequencyL2_ae (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D):
    (physicalFrequencyL2 f χ hχ D hD hχD:ℝ→ℂ)=ᵐ[volume]physicalFrequencyCutoff f χ:=
  MemLp.coeFn_toLp _

theorem physicalSmoothL2_ae (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    (physicalSmoothL2 f χ hχ D hD hχD:ℝ→ℂ)=ᵐ[volume]𝓕⁻ (physicalFrequencyCutoff f χ):=
  lineInv_toLp _ (physicalFrequencyCutoff_integrable f χ hχ D hD hχD hc)

def physicalCutoffMass (χ:ℝ→ℂ):ℝ≥0∞:=∫⁻x,‖𝓕⁻ χ x‖ₑ

theorem physicalCutoffMass_ne_top (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ):
    physicalCutoffMass χ≠⊤:=by
  let q:LinePacket:=hc.toSchwartzMap hχ
  have hI:Integrable (𝓕⁻ χ):=by
    change Integrable (𝓕⁻ (q:ℝ→ℂ))
    rw[SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).integrable
  rw[physicalCutoffMass,←ofReal_integral_norm_eq_lintegral_eNorm hI]
  exact ENNReal.ofReal_ne_top

theorem physicalSmoothL2_power (f:LineL2)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)
    {p:ℝ}(hp:1<p):
    (∫⁻x,‖physicalSmoothL2 f χ hχ.continuous.measurable D hD hχD x‖ₑ^p)≤
      (physicalCutoffMass χ)^p*(∫⁻x,‖f x‖ₑ^p):=by
  let q:LinePacket:=hc.toSchwartzMap hχ
  have hK:Measurable (𝓕⁻ χ):=by
    change Measurable (𝓕⁻ (q:ℝ→ℂ))
    rw[SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).continuous.measurable
  have hM:=lineConvolution_young _ (f:ℝ→ℂ) hK (Lp.stronglyMeasurable f).measurable hp
  have he: (∫⁻x,‖physicalSmoothL2 f χ hχ.continuous.measurable D hD hχD x‖ₑ^p)=
      ∫⁻x,‖∫y,𝓕⁻ χ (x-y)*f y‖ₑ^p:=by
    apply lintegral_congr_ae
    filter_upwards[physicalSmoothL2_ae f χ hχ.continuous.measurable D hD hχD hBand] with x hx
    rw[hx]
    exact congrArg (fun z:ℂ=>‖z‖ₑ^p) (lineSmooth_convolution χ hc hχ f x)
  rw[he]
  exact hM

theorem physicalSharp_dyadic (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(x:ℝ):
    lineSharpOperator (annularFreqLeft j k+annularFreqWidth j/2) (annularFreqWidth j)
      (physicalSmoothL2 f χ hχ D hD hχD) x=
      𝓕⁻ ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ)) x:=by
  unfold lineSharpOperator
  apply Real.fourierInv_congr_ae
  unfold lineSharpFrequency physicalSmoothL2
  rw[fourier_fourierInv_eq]
  have he:annularFreqLeft j k+annularFreqWidth j/2-annularFreqWidth j/2=annularFreqLeft j k:=by ring
  have he':annularFreqLeft j k+annularFreqWidth j/2+annularFreqWidth j/2=annularFreqLeft j (k+1):=by
    unfold annularFreqLeft
    push_cast;ring
  rw[he,he']
  filter_upwards[physicalFrequencyL2_ae f χ hχ D hD hχD,
    (Ico_ae_eq_Ioc (μ:=volume) (a:=annularFreqLeft j k) (b:=annularFreqLeft j (k+1)))] with ξ hξ hA
  unfold annularFreqCell
  by_cases H:ξ∈Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1))
  · rw[indicator_of_mem H,indicator_of_mem (hA.mpr H),hξ]
  · rw[indicator_of_notMem H,indicator_of_notMem (fun K=>H (hA.mp K))]

theorem physical_dyadic_frequency_sum (f:LineL2)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)
    (j:ℕ){p:ℝ}(hp:2<p)(hp4:p<4):
    (∑k:Fin (2^j),∫⁻x,‖𝓕⁻ ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ)) x‖ₑ^p)≤
      (frequencySumConstant p*(physicalCutoffMass χ)^p)*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=line_frequency_sum (n:=2^j) (fun k:Fin (2^j)=>(k.val:ℤ))
    (by intro a b hab;apply Fin.ext;change (a.val:ℤ)=(b.val:ℤ) at hab;exact_mod_cast hab) (-2+annularFreqWidth j/2)
    (annularFreqWidth_pos j) hp hp4 (physicalSmoothL2 f χ hχ.continuous.measurable D hD hχD)
  have he(k:Fin (2^j)):(-2+annularFreqWidth j/2)+annularFreqWidth j*(k.val:ℤ)=
      annularFreqLeft j k.val+annularFreqWidth j/2:=by
    unfold annularFreqLeft
    push_cast;ring
  simp_rw[he,physicalSharp_dyadic] at H
  exact H.trans (by rw[mul_assoc];gcongr;exact physicalSmoothL2_power f χ hχ hc D hD hχD hBand (by linarith))

end
end R532
