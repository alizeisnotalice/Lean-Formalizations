module
public import R532.OtherEdge.WeightedLP

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36 FourierTransform Function
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def lpSpectrum (s:ℝ)(j:ℕ)(f:GlideSchwartz)(η:ℝ):ℂ:=
  ((((2:ℝ)^j)^s*dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)*actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)*𝓕 f η

theorem lpSpectrum_smooth (s:ℝ)(j:ℕ)(f:GlideSchwartz):ContDiff ℝ ∞ (lpSpectrum s j f):=by
  unfold lpSpectrum
  have hN:(2:ℝ)^j≠0:=by positivity
  have hC:ContDiff ℝ ∞ (fun η:ℝ=>dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)):=
    dyadicCutoff_smooth.comp ((contDiff_const.mul contDiff_id).div_const _)
  have hJ:ContDiff ℝ ∞ (fun η:ℝ=>actualJapanese (2*Real.pi*η)^(-s)):=
    (actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).comp
      (contDiff_const.mul contDiff_id)
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hC).mul hJ)).mul ((𝓕 f).smooth ⊤)

theorem lpSpectrum_zero (s:ℝ)(j:ℕ)(f:GlideSchwartz){η:ℝ}
    (h:3< |2*Real.pi*η/(2:ℝ)^j|):lpSpectrum s j f η=0:=by
  simp [lpSpectrum,dyadicCutoff_zero_large h]

theorem lpSpectrum_small (s:ℝ)(j:ℕ)(f:GlideSchwartz){η:ℝ}
    (h:|2*Real.pi*η/(2:ℝ)^j|≤1/2):lpSpectrum s j f η=0:=by
  simp [lpSpectrum,dyadicCutoff_zero_small h]

theorem lpSpectrum_compact (s:ℝ)(j:ℕ)(f:GlideSchwartz):HasCompactSupport (lpSpectrum s j f):=by
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-(3*(2:ℝ)^j/(2*Real.pi))) (3*(2:ℝ)^j/(2*Real.pi))) isCompact_Icc
  intro η hη
  have H:|2*Real.pi*η/(2:ℝ)^j|≤3:=le_of_not_gt (fun h=>hη (lpSpectrum_zero s j f h))
  rw [abs_div,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity [Real.pi_pos]),abs_of_pos (show 0<(2:ℝ)^j by positivity)] at H
  have H':|η|≤3*(2:ℝ)^j/(2*Real.pi):=(le_div_iff₀ (by positivity [Real.pi_pos])).2 (by nlinarith [(div_le_iff₀ (show 0<(2:ℝ)^j by positivity)).mp H])
  exact abs_le.mp H'

def lpInput (s:ℝ)(j:ℕ)(f:GlideSchwartz):GlideSchwartz:=
  𝓕⁻ ((lpSpectrum_compact s j f).toSchwartzMap (lpSpectrum_smooth s j f))

theorem lpInput_fourier (s:ℝ)(j:ℕ)(f:GlideSchwartz)(η:ℝ):𝓕 (lpInput s j f) η=lpSpectrum s j f η:=by
  unfold lpInput
  rw [FourierTransform.fourier_fourierInv_eq]
  rfl

theorem lpInput_eq (s:ℝ)(j:ℕ)(f:GlideSchwartz)(x:ℝ):lpInput s j f x=lpConvolution s j f x:=by
  rw [lpConvolution_eq,annulusAdj_inverse _ _ _ (by positivity) measurable_const f.continuous.measurable f.integrable]
  unfold lpInput
  rw [←SchwartzMap.fourierInv_coe]
  -- Both Fourier inverses are of the same literal physical spectrum.
  have he:(adjointAnnulusSpectrum (1/2) s 0 ((2:ℝ)^j) (fun _=>0) f)=lpSpectrum s j f:=by
    funext η
    unfold adjointAnnulusSpectrum
    rw [truncatedAdjointSpectrum_factor,zeroAdjoint_fourier,adjointSpectralFactor]
    simp [lpSpectrum]
  rw [he]
  rfl

theorem weightedLP_Schwartz_actual {s p:ℝ}(hs:0<s)(hp:1<p)(hp2:p<2):
    ∃C>0,∀(I:Finset ℕ)(f:GlideSchwartz),
      eLpNorm (fun x=>Real.sqrt (∑j∈I,‖lpInput s j f x‖^2)) (ENNReal.ofReal p) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  obtain ⟨C,hC,H⟩:=weightedLP_actual hs hp hp2
  refine ⟨C,hC,?_⟩
  intro I f
  simp_rw [lpInput_eq]
  exact H I f

end
end R532.OtherEdge
