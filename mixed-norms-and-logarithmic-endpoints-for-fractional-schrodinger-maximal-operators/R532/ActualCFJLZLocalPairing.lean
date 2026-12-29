module
public import R532.ActualCFJLZLocalLp
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1000000

def localDualAmplitude (φ:ℝ → ℝ)(m:ℝ → ℂ)(z:Plane)(ξ:ℝ):ℂ:=
  localFrequencyCutoff ξ*conj (m ξ)*Complex.exp (-(Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)))

theorem localDualAmplitude_smooth {φ:ℝ → ℝ}(hφ:ContDiff ℝ ∞ φ){m:ℝ → ℂ}(hm:ContDiff ℝ ∞ m)(z:Plane):
    ContDiff ℝ ∞ (localDualAmplitude φ m z):=by
  unfold localDualAmplitude
  have hConj:ContDiff ℝ ∞ (fun x=>conj (m x)):=Complex.conjCLE.contDiff.comp hm
  have hPhase:ContDiff ℝ ∞ (fun ξ:ℝ=>z.1*ξ+z.2*φ ξ):=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)
  have hExp:ContDiff ℝ ∞ (fun ξ:ℝ=>Complex.exp (-(Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)))):=
    Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hPhase)).neg)
  exact (localFrequencyCutoff_smooth.mul hConj).mul hExp

theorem localDualAmplitude_compact (φ:ℝ → ℝ)(m:ℝ → ℂ)(z:Plane):HasCompactSupport (localDualAmplitude φ m z):=
  localFrequencyCutoff_compact.mul_right.mul_right

def localDualPacket (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(z:Plane):LinePacket:=
  (localDualAmplitude_compact φ m z).toSchwartzMap (localDualAmplitude_smooth hφ hm z)

@[simp] theorem localDualPacket_apply (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(z:Plane)(ξ:ℝ):
    localDualPacket φ hφ m hm z ξ=localDualAmplitude φ m z ξ:=rfl

theorem localDualPacket_conjugate (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(z:Plane)(ξ:ℝ):
    conj (localDualPacket φ hφ m hm z ξ)=
      localFrequencyCutoff ξ*m ξ*Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)):=by
  rw [localDualPacket_apply]
  unfold localDualAmplitude localFrequencyCutoff
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj,←Complex.exp_conj,map_neg,Complex.conj_I,neg_mul,neg_neg]

/-- Exact inner-product formula for the physical evolution with cutoff.
It uses the genuine Lebesgue L² Fourier isometry, not pointwise
representatives of an undefined transform. -/
theorem actualPhaseEvolution_dual (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
    (z:Plane)(h:FrequencyL2):
    actualPhaseEvolution φ (fun ξ=>localFrequencyCutoff ξ*h ξ) m z =
      inner ℂ ((localDualPacket φ hφ m hm z).toLp 2) h/(2*(Real.pi:ℂ)):=by
  unfold actualPhaseEvolution
  rw [MeasureTheory.L2.inner_def,←integral_div]
  apply integral_congr_ae
  filter_upwards [(localDualPacket φ hφ m hm z).coeFn_toLp (p:=2) (by norm_num) volume] with ξ hξ
  rw [hξ,RCLike.inner_apply',localDualPacket_conjugate φ hφ m hm z ξ]
  unfold physicalPhaseDensity
  ring

theorem actualPhaseEvolution_congr (φ:ℝ → ℝ)(m:ℝ → ℂ)(z:Plane){h g:ℝ → ℂ}
    (he:h=ᵐ[volume]g):
    actualPhaseEvolution φ h m z=actualPhaseEvolution φ g m z:=by
  unfold actualPhaseEvolution
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp [physicalPhaseDensity,hx]

theorem localDualPacket_inv_shift (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(z:Plane)(y:ℝ):
    𝓕⁻ (localDualPacket φ hφ m hm z) y =
      𝓕⁻ (localDualPacket φ hφ m hm (0,z.2)) (y-z.1/(2*Real.pi)):=by
  rw [lineFourierInv_integral,lineFourierInv_integral]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [linePhase,localDualPacket_apply,localDualAmplitude,zero_mul,zero_add]
  have hEq: ((↑(2*Real.pi*ξ*y):ℂ)*Complex.I)+
      (-(Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))) =
      ((↑(2*Real.pi*ξ*(y-z.1/(2*Real.pi))):ℂ)*Complex.I)+
      (-(Complex.I*((z.2*φ ξ:ℝ):ℂ))) :=by
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  calc
    _=(localFrequencyCutoff ξ*conj (m ξ))*Complex.exp (((↑(2*Real.pi*ξ*y):ℂ)*Complex.I)+
      (-(Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ)))):=by rw [Complex.exp_add];ring
    _=_:=by rw [hEq,Complex.exp_add];ring

theorem actualPhaseEvolution_localized_error (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
    (z:Plane)(h:FrequencyL2)(hSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0)(X₀ R:ℝ):
    actualPhaseEvolution φ h m z-actualPhaseEvolution φ (actualLocalizedFrequency h X₀ R) m z =
      (∫ξ in (actualSpatialWindow X₀ R)ᶜ,
        conj (𝓕⁻ (localDualPacket φ hφ m hm z) ξ)*(𝓕⁻ h:FrequencyL2) ξ)/(2*(Real.pi:ℂ)):=by
  let Q:LinePacket:=localDualPacket φ hφ m hm z
  have he:(fun ξ=>localFrequencyCutoff ξ*h ξ)=ᵐ[volume](h:ℝ → ℂ):=by
    filter_upwards [hSup] with ξ H
    rcases H with H|H
    · simp [localFrequencyCutoff,actualLocalCutoff_one H]
    · simp [H]
  rw [←actualPhaseEvolution_congr φ m z he,actualPhaseEvolution_dual φ hφ m hm z h]
  change _-actualPhaseEvolution φ (fun ξ=>localFrequencyCutoff ξ*localRawFrequency h X₀ R ξ) m z=_
  rw [actualPhaseEvolution_dual φ hφ m hm z (localRawFrequency h X₀ R),←sub_div]
  change (inner ℂ (Q.toLp 2) h-inner ℂ (Q.toLp 2) (localRawFrequency h X₀ R))/_=_
  rw [←inner_sub_right]
  have hUnit:inner ℂ (Q.toLp 2) (h-localRawFrequency h X₀ R)=
      inner ℂ ((𝓕⁻ Q).toLp 2) ((𝓕⁻ h:FrequencyL2)-actualSpatialRetain h X₀ R):=by
    have HH:=Lp.inner_fourier_eq ((𝓕⁻ Q).toLp 2) ((𝓕⁻ h:FrequencyL2)-actualSpatialRetain h X₀ R)
    have HF:𝓕 ((𝓕⁻ h:FrequencyL2)-actualSpatialRetain h X₀ R)=(h-localRawFrequency h X₀ R:FrequencyL2):=by
      change (Lp.fourierTransformₗᵢ ℝ ℂ) ((𝓕⁻ h:FrequencyL2)-actualSpatialRetain h X₀ R)=_
      rw [map_sub]
      change 𝓕 (𝓕⁻ h)-𝓕 (actualSpatialRetain h X₀ R)=_
      rw [fourier_fourierInv_eq]
    have HQ:𝓕 ((𝓕⁻ Q).toLp 2)=(Q.toLp 2:FrequencyL2):=by
      rw [SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq]
    rw [HF,HQ] at HH
    exact HH
  rw [hUnit,MeasureTheory.L2.inner_def]
  congr 1
  rw [←integral_indicator (actualSpatialWindow_measurable _ _).compl]
  apply integral_congr_ae
  filter_upwards [(𝓕⁻ Q).coeFn_toLp (p:=2) (by norm_num) volume,Lp.coeFn_sub (𝓕⁻ h:FrequencyL2) (actualSpatialRetain h X₀ R),actualSpatialRetain_ae h X₀ R] with ξ hQ hF hCut
  rw [hQ,hF,Pi.sub_apply,hCut,RCLike.inner_apply']
  change _=(actualSpatialWindow X₀ R)ᶜ.indicator (fun ξ=>conj (𝓕⁻ Q ξ)*(𝓕⁻ h:FrequencyL2) ξ) ξ
  by_cases hx:ξ ∈ actualSpatialWindow X₀ R
  · simp [hx]
  · simp [hx]

end R532.CFJLZSelection
