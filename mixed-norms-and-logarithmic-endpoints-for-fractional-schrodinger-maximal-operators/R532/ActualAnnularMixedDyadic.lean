module
public import R532.ActualAnnularMixedScaledSingle

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

def mixedScale (j:ℕ):ℝ:=(2:ℝ)^j/8

theorem mixedScale_ge (j:ℕ)(hj:6≤j):8≤mixedScale j:=by
  unfold mixedScale
  have H:=pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hj
  norm_num at H
  linarith

theorem mixedScale_width (j:ℕ):mixedScale j*annularFreqWidth j=1/2:=by
  unfold mixedScale annularFreqWidth
  field_simp
  ring

theorem mixedScale_center (j k:ℕ):
    mixedScale j*(annularFreqLeft j k-annularFreqCenter j k)= -1/4 ∧
    mixedScale j*(annularFreqLeft j (k+1)-annularFreqCenter j k)=1/4:=by
  have H:mixedScale j*(annularFreqLeft j (k+1)-annularFreqLeft j k)=1/2:=by
    convert mixedScale_width j using 2
    unfold annularFreqLeft
    push_cast
    ring
  unfold annularFreqCenter
  constructor <;> linarith[H]

def mixedPairCenter (j k:ℕ):ℝ:=annularFreqLeft j (k+2)

theorem mixedPairCenter_bound (j k:ℕ)(hk:k+2≤2^j):|mixedPairCenter j k|≤2:=by
  unfold mixedPairCenter annularFreqLeft annularFreqWidth
  have H:(k+2:ℕ)≤2^j:=hk
  have hK:((k+2:ℕ):ℝ)≤(2:ℝ)^j:=by exact_mod_cast H
  have hP:0<(2:ℝ)^j:=by positivity
  rw[abs_le]
  constructor
  · have H:0≤((k+2:ℕ):ℝ)*(4/(2:ℝ)^j):=by positivity
    linarith
  · have HH:((k+2:ℕ):ℝ)*(4/(2:ℝ)^j)≤4:=by
      rw[←mul_div_assoc];apply (div_le_iff₀ hP).mpr;linarith
    linarith

theorem mixedPairCenter_exact (j k d:ℕ):
    mixedScale j*(annularFreqLeft j (k+d)-mixedPairCenter j k)=((d:ℝ)-2)/2:=by
  unfold mixedPairCenter annularFreqLeft
  push_cast
  have H:mixedScale j*annularFreqWidth j=1/2:=mixedScale_width j
  calc
    _=(mixedScale j*annularFreqWidth j)*((d:ℝ)-2):=by ring
    _=_:=by rw[H];ring

theorem mixedPairCenter_first (j k:ℕ):
    mixedScale j*(annularFreqLeft j k-mixedPairCenter j k)= -1 ∧
      mixedScale j*(annularFreqLeft j (k+1)-mixedPairCenter j k)= -1/2:=by
  constructor
  · simpa using mixedPairCenter_exact j k 0
  · norm_num
    have H:=mixedPairCenter_exact j k 1
    norm_num at H
    exact H

theorem mixedPairCenter_second (j k d:ℕ):
    mixedScale j*(annularFreqLeft j (k+d)-mixedPairCenter j k)=((d:ℝ)-2)/2 ∧
    mixedScale j*(annularFreqLeft j (k+d+1)-mixedPairCenter j k)=((d:ℝ)-1)/2:=by
  refine ⟨mixedPairCenter_exact j k d,?_⟩
  convert mixedPairCenter_exact j k (d+1) using 1 <;> push_cast <;> ring

def mixedAmplitude {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(j k:ℕ)(u:ℝ):ℝ:=
  physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap u) (annularFreqLeft j k) (annularFreqLeft j (k+1))

theorem mixedAmplitude_measurable {E:Set ℝ}(G:AnnularGraph E)(C:ℕ→ℝ)(c:ℝ)(hc:0<c)
    (φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)(χ:ℝ→ℂ)(hχ:Measurable χ)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(f:LineL2)(j k:ℕ):Measurable (mixedAmplitude G φ χ f j k):=by
  let P:=annularPhaseOfClass C c φ hc hφ
  have he:mixedAmplitude G φ χ f j k=fun u=>‖P.dyadicForward G χ (annularPhysicalInput f) j k u‖/(2*Real.pi):=
    funext (physicalForward_dyadic P G χ f hBand j k)
  rw[he]
  exact (P.intervalLpForward_measurable G χ hχ hφM _ _ measurable_const measurable_const (annularPhysicalInput f)).norm.div_const _

theorem mixedAmplitude_nonneg {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(j k:ℕ)(u:ℝ):
    0≤mixedAmplitude G φ χ f j k u:=norm_nonneg _

theorem mixedAmplitude_bounded {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(j k:ℕ):
    ∃B:ℝ,∀u,mixedAmplitude G φ χ f j k u≤B:=by
  refine ⟨∫ξ in annularFreqCell j k,‖physicalFrequencyCutoff f χ ξ‖/(2*Real.pi),?_⟩
  intro u
  unfold mixedAmplitude physicalIntervalAmplitude
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only [physicalPhaseDensity]
    rw[norm_div,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    simp[Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]

end
end R532
