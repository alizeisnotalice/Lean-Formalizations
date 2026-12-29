module
public import R532.ActualBlowupLogFinal
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- Smooth unit-width frequency bump of unit mass, nonnegative and
supported in the actual interval [-1,1]. -/
def actualMixedBump:ContDiffBump (0:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩

def actualMixedProfile:SchwartzMap ℝ ℂ:=
  ((actualMixedBump.hasCompactSupport_normed (μ:=volume)).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp actualMixedBump.contDiff_normed)

theorem actualMixedProfile_apply(x:ℝ):actualMixedProfile x=(actualMixedBump.normed volume x:ℂ):=rfl

def actualMixedPhysicalProfile:SchwartzMap ℝ ℂ:= (2*(Real.pi:ℂ))⁻¹ • (𝓕⁻ actualMixedProfile)

theorem actualMixedPhysicalProfile_integral(x:ℝ):actualMixedPhysicalProfile x=
    (∫z:ℝ,Complex.exp (((2*Real.pi*z*x:ℝ):ℂ)*Complex.I)*actualMixedProfile z)/(2*(Real.pi:ℂ)):=by
  unfold actualMixedPhysicalProfile
  rw [SchwartzMap.smul_apply,←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have H:(∫z:ℝ,Complex.exp (↑(-2*Real.pi*z*(-x))*Complex.I) • actualMixedProfile z)=
      ∫z:ℝ,Complex.exp (((2*Real.pi*z*x:ℝ):ℂ)*Complex.I)*actualMixedProfile z:=by
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by dsimp only;rw [smul_eq_mul];congr 2 <;> push_cast <;> ring)
  rw [H,smul_eq_mul,div_eq_mul_inv]
  ring

theorem actualMixedIntegral_affine (G:ℝ→ℂ) {a:ℝ}(ha:0<a)(b:ℝ):
    (∫x:ℝ,G (a*x+b))=(a:ℂ)⁻¹*(∫x,G x):=by
  have H:=Measure.integral_comp_mul_left (fun y:ℝ=>G (y+b)) a
  rw [abs_of_pos (inv_pos.mpr ha),Complex.real_smul,Complex.ofReal_inv] at H
  rw [show ∫y:ℝ,G (y+b)=∫y,G y from integral_add_right_eq_self G b] at H
  exact H

theorem actualMixedScaling_norm {f:ℝ→ℂ}(hf:Continuous f){a:ℝ}(ha:0<a)(p:ℝ≥0∞):
    eLpNorm (fun x=>f (a*x)) p volume=
      (ENNReal.ofReal a⁻¹)^((1/p).toReal)*eLpNorm f p volume:=by
  have H:=eLpNorm_map_measure (g:=f) (μ:=volume) (f:=fun x:ℝ=>a*x) (p:=p)
    hf.aestronglyMeasurable ((continuous_const.mul continuous_id).measurable.aemeasurable)
  rw [Real.map_volume_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha),
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ha))] at H
  exact H.symm

def actualMixedFrequency (N h ν:ℝ):ℂ:=
  (h:ℂ)*actualMixedProfile (h*(2*Real.pi*ν-N))

theorem actualMixedFrequency_smooth(N h:ℝ):ContDiff ℝ ∞ (actualMixedFrequency N h):=by
  unfold actualMixedFrequency
  exact contDiff_const.mul ((actualMixedProfile.smooth (⊤:ℕ∞)).comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem actualMixedFrequency_compact (N:ℝ){h:ℝ}(hh:0<h):HasCompactSupport (actualMixedFrequency N h):=by
  let R:ℝ:=(|N|+1/h)/(2*Real.pi)+1
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x:=0) (r:=R))
  intro ν hν
  change dist ν 0≤R
  rw [Real.dist_eq,sub_zero]
  by_contra! hOut
  have hX:1< |h*(2*Real.pi*ν-N)|:=by
    rw [abs_mul,abs_of_pos hh]
    have H:|2*Real.pi*ν-N|≥2*Real.pi*|ν|-|N|:=by
      have H:=abs_sub_abs_le_abs_sub (2*Real.pi*ν) N
      rw [abs_mul,abs_of_nonneg (show 0≤2*Real.pi by positivity)] at H
      exact H
    have hb:|N|+1/h<2*Real.pi*|ν|:=by
      have hP:0<2*Real.pi:=by positivity
      have Ho:(|N|+1/h)/(2*Real.pi)< |ν|:=lt_trans (lt_add_of_pos_right _ zero_lt_one) hOut
      simpa only [mul_comm |ν|] using (div_lt_iff₀ hP).mp Ho
    have hV:1/h< |2*Real.pi*ν-N|:=by linarith
    have H':h*(1/h)<h*|2*Real.pi*ν-N|:=mul_lt_mul_of_pos_left hV hh
    simpa [hh.ne'] using H'
  apply hν
  unfold actualMixedFrequency
  rw [actualMixedProfile_apply]
  have hz:actualMixedBump.normed volume (h*(2*Real.pi*ν-N))=0:=by
    by_contra hz
    have hz':h*(2*Real.pi*ν-N)∈Function.support (actualMixedBump.normed volume):=hz
    rw [actualMixedBump.support_normed_eq] at hz'
    change dist (h*(2*Real.pi*ν-N)) 0<1 at hz'
    rw [Real.dist_eq,sub_zero] at hz'
    linarith
  rw [hz,Complex.ofReal_zero,mul_zero]

def actualMixedPacket (N:ℝ){h:ℝ}(hh:0<h):SchwartzMap ℝ ℂ:=
  𝓕⁻ ((actualMixedFrequency_compact N hh).toSchwartzMap (actualMixedFrequency_smooth N h))

theorem actualMixedPacket_fourier (N:ℝ){h:ℝ}(hh:0<h)(ξ:ℝ):
    actualEndpointFourier (actualMixedPacket N hh) ξ=(h:ℂ)*actualMixedProfile (h*(ξ-N)):=by
  unfold actualEndpointFourier actualMixedPacket
  rw [FourierTransform.fourier_fourierInv_eq]
  change actualMixedFrequency N h (ξ/(2*Real.pi))=_
  unfold actualMixedFrequency
  have E:2*Real.pi*(ξ/(2*Real.pi))=ξ:=by field_simp [Real.pi_ne_zero]
  rw [E]

theorem actualMixedPacket_modulation (N:ℝ){h:ℝ}(hh:0<h)(x:ℝ):
    actualMixedPacket N hh x=Complex.exp (((N*x:ℝ):ℂ)*Complex.I)*
      actualMixedPhysicalProfile (x/(2*Real.pi*h)):=by
  unfold actualMixedPacket
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  let G:=fun z:ℝ=>Complex.exp (((z*x/h:ℝ):ℂ)*Complex.I)*actualMixedProfile z
  have he:(fun ν:ℝ=>Complex.exp (↑(-2*Real.pi*ν*(-x))*Complex.I) •
       (((actualMixedFrequency_compact N hh).toSchwartzMap (actualMixedFrequency_smooth N h)):ℝ→ℂ) ν)=
      fun ν:ℝ=>(h:ℂ)*Complex.exp (((N*x:ℝ):ℂ)*Complex.I)*G (2*Real.pi*h*ν-h*N):=by
    funext ν
    rw [smul_eq_mul]
    change _*((h:ℂ)*actualMixedProfile (h*(2*Real.pi*ν-N)))=_
    have H:h*(2*Real.pi*ν-N)=2*Real.pi*h*ν-h*N:=by ring
    rw [H]
    unfold G
    have hE:Complex.exp (↑(-2*Real.pi*ν*(-x))*Complex.I)=
      Complex.exp (↑(N*x)*Complex.I)*Complex.exp (↑((2*Real.pi*h*ν-h*N)*x/h)*Complex.I):=by
        rw [←Complex.exp_add]
        congr 1
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hh.ne'] <;> ring
    rw [hE]
    ring

  rw [he,integral_const_mul,actualMixedPhysicalProfile_integral]
  have H:(∫ν:ℝ,G (2*Real.pi*h*ν-h*N))=((2*Real.pi*h:ℝ):ℂ)⁻¹*(∫z,G z):=by
    simpa only [sub_eq_add_neg,neg_mul] using (actualMixedIntegral_affine G (a:=2*Real.pi*h) (by positivity) (-h*N))
  rw [H]
  have HG:(∫z,G z)=∫z:ℝ,Complex.exp (((2*Real.pi*z*(x/(2*Real.pi*h)):ℝ):ℂ)*Complex.I)*actualMixedProfile z:=by
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold G; congr 2; push_cast;field_simp [Complex.ofReal_ne_zero.mpr hh.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
  rw [←HG]
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> push_cast <;> ring

theorem actualMixedPacket_norm (N:ℝ){h:ℝ}(hh:0<h)(p:ℝ≥0∞):
    eLpNorm (actualMixedPacket N hh) p volume=
      (ENNReal.ofReal (2*Real.pi*h))^((1/p).toReal)*eLpNorm actualMixedPhysicalProfile p volume:=by
  have ha:0<2*Real.pi*h:=by positivity
  have H:=actualMixedScaling_norm actualMixedPhysicalProfile.continuous (inv_pos.mpr ha) p
  rw [inv_inv] at H
  refine (eLpNorm_congr_norm_ae (actualMixedPacket N hh).continuous.aestronglyMeasurable
    (actualMixedPhysicalProfile.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (ae_of_all _ ?_)).trans H
  intro x
  rw [actualMixedPacket_modulation N hh x,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  congr 2
  change x/(2*Real.pi*h)=(2*Real.pi*h)⁻¹*x
  ring

end
end R532
