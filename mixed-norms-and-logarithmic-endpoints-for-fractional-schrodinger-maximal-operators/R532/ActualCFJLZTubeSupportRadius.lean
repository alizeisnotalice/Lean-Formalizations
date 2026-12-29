module
public import R532.ActualCFJLZWeightedIncidenceInput

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory AddCircle
open scoped Classical BigOperators ENNReal NNReal Topology

theorem cfjlzTubeCoeff_zero_far (T:BetaFrequencyTree)(h:ℝ→ℂ)(a:ℝ)
    (hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)(i:ℕ)
    (hFar:a+1/T.H< |T.freq i|)(j:ℤ):cfjlzTubeCoeff T h i j=0:=by
  have hm:MeasurePreserving (fun s:ℝ=>T.freq i+s) volume volume:=by
    convert measurePreserving_add_right (volume:Measure ℝ) (T.freq i) using 1
    funext s;ring
  have hA:∀ᵐs∂volume,T.freq i+s∈Icc (-a) a∨h (T.freq i+s)=0:=hm.quasiMeasurePreserving.ae hSupp
  have hB:∀ᵐs∂volume,T.freq i+s/T.H∈Icc (-a) a∨h (T.freq i+s/T.H)=0:=by
    have H:QuasiMeasurePreserving (fun s:ℝ=>s/T.H) volume volume:=by
      have H:=Measure.quasiMeasurePreserving_smul (volume:Measure ℝ) (inv_ne_zero T.H_pos.ne')
      convert H using 1
      funext s
      simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
    exact H.ae hA
  have he:cfjlzTubeProfile T h i=ᵐ[volume]0:=by
    filter_upwards [hB] with s hs
    by_cases hS:s∈Icc (-1:ℝ) 1
    · rcases hs with hs|hs
      · have H:|T.freq i|≤|T.freq i+s/T.H|+|s/T.H|:=by
          calc
            _=|(T.freq i+s/T.H)+ -(s/T.H)|:=by congr 1;ring
            _≤_:=by simpa only [abs_neg] using abs_add_le (T.freq i+s/T.H) (-(s/T.H))
        have h2:|T.freq i+s/T.H|≤a:=abs_le.mpr hs
        rw [abs_div,abs_of_pos T.H_pos] at H
        have H2:|s|/T.H≤1/T.H:=div_le_div_of_nonneg_right (abs_le.mpr hS) T.H_pos.le
        linarith
      · simp [cfjlzTubeProfile,hs]
    · exact cfjlzTubeProfile_zero hS
  unfold cfjlzTubeCoeff cfjlzFourierCoeff
  rw [AddCircle.fourierCoeffOn_congr_ae (by norm_num:(-2:ℝ)<2) (he.filter_mono (ae_mono Measure.restrict_le_self))]
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp

theorem cfjlzTubeFrequency_original_support (T:BetaFrequencyTree)(h:ℝ→ℂ)(W a:ℝ)
    (hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)(i:ℕ)(l:ℤ):
    Function.support (cfjlzTubeFrequency T h W i l)⊆Icc (-a-3/T.H) (a+3/T.H):=by
  intro ξ hx
  have hNear:|T.freq i|≤a+1/T.H:=by
    by_contra! H
    apply hx
    unfold cfjlzTubeFrequency
    simp [cfjlzTubeCoeff_zero_far T h a hSupp i H]
  have hS:=cfjlzTubeFrequency_support T h W i l hx
  constructor
  · linarith only [(abs_le.mp hNear).1,hS.1,show (1:ℝ)/T.H+2/T.H=3/T.H by ring]
  · linarith only [(abs_le.mp hNear).2,hS.2,show (1:ℝ)/T.H+2/T.H=3/T.H by ring]

end R532.CFJLZSelection
