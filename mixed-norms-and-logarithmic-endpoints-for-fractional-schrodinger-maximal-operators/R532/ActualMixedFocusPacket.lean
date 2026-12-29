module
public import R532.ActualMixedZeroMoving
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- A true phase-compensated compact frequency packet whose time-one
evolution focuses to the unchirped physical packet. -/
def actualMixedFocusFrequency (α N h ν:ℝ):ℂ:=
  actualMixedFrequency N h ν*Complex.exp (((- |2*Real.pi*ν|^α:ℝ):ℂ)*Complex.I)

theorem actualMixedFocusFrequency_compact (α N:ℝ){h:ℝ}(hh:0<h):
    HasCompactSupport (actualMixedFocusFrequency α N h):=by
  apply HasCompactSupport.of_support_subset_isCompact (actualMixedFrequency_compact N hh)
  intro ν hν
  by_contra hn
  exact hν (by simp [actualMixedFocusFrequency,show actualMixedFrequency N h ν=0 from not_not.mp (fun hne=>hn (subset_closure hne))])

theorem actualMixedFocusFrequency_smooth (α:ℝ){N h:ℝ}(hh:0<h)(hN:2≤N)(hw:2≤h*N):
    ContDiff ℝ ∞ (actualMixedFocusFrequency α N h):=by
  rw [contDiff_iff_contDiffAt]
  intro ν
  by_cases hv:ν=0
  · subst ν
    have H:∀ᶠ ν:ℝ in 𝓝 0, 1 < |h*(2*Real.pi*ν-N)|:=by
      apply (isOpen_lt continuous_const ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).abs)).mem_nhds
      change 1 < |h*(2*Real.pi*0-N)|
      simp only [mul_zero,zero_sub,abs_mul,abs_neg,abs_of_pos hh,abs_of_nonneg (show 0≤N by linarith)]
      linarith
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [H] with y hy
    simp [actualMixedFocusFrequency,actualMixedFrequency,actualMixedProfile_support _ hy.le]
  · have H:ContDiffAt ℝ ∞ (fun v:ℝ=>2*Real.pi*v) ν:=(contDiff_const.mul contDiff_id).contDiffAt
    have hν:2*Real.pi*ν≠0:=mul_ne_zero (by positivity) hv
    have Habs:ContDiffAt ℝ ∞ (fun v:ℝ=>|2*Real.pi*v|) ν:=(contDiffAt_abs hν).comp ν H
    have Hp:ContDiffAt ℝ ∞ (fun v:ℝ=>|2*Real.pi*v|^α) ν:=by
      have Hpow:ContDiffAt ℝ ∞ (fun z:ℝ=>z^α) |2*Real.pi*ν|:=Real.contDiffAt_rpow_const_of_ne (abs_ne_zero.mpr hν)
      exact Hpow.comp ν Habs
    exact (actualMixedFrequency_smooth N h).contDiffAt.mul
      (Complex.contDiff_exp.contDiffAt.comp ν
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp ν Hp.neg).mul contDiffAt_const))

def actualMixedFocusPacket (α:ℝ){N h:ℝ}(hh:0<h)(hN:2≤N)(hw:2≤h*N):SchwartzMap ℝ ℂ:=
  𝓕⁻ ((actualMixedFocusFrequency_compact α N hh).toSchwartzMap
    (actualMixedFocusFrequency_smooth α hh hN hw))

theorem actualMixedFocusPacket_fourier (α:ℝ){N h:ℝ}(hh:0<h)(hN:2≤N)(hw:2≤h*N)(ξ:ℝ):
    actualEndpointFourier (actualMixedFocusPacket α hh hN hw) ξ=
      actualEndpointFourier (actualMixedPacket N hh) ξ*
        Complex.exp (((- |ξ|^α:ℝ):ℂ)*Complex.I):=by
  unfold actualEndpointFourier actualMixedFocusPacket actualMixedPacket
  simp only [FourierTransform.fourier_fourierInv_eq]
  change actualMixedFocusFrequency α N h (ξ/(2*Real.pi))=
      actualMixedFrequency N h (ξ/(2*Real.pi))*_
  unfold actualMixedFocusFrequency
  have E:2*Real.pi*(ξ/(2*Real.pi))=ξ:=by field_simp [Real.pi_ne_zero]
  rw [E]

theorem actualMixedFocusPacket_focus (α s γ κ τ x:ℝ){N h:ℝ}(hh:0<h)(hN:2≤N)(hw:2≤h*N):
    actualEndpointMultiplier α s γ κ τ 1 x (actualMixedFocusPacket α hh hN hw)=
      actualEndpointMultiplier α s γ κ τ 0 x (actualMixedPacket N hh):=by
  unfold actualEndpointMultiplier
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  dsimp only
  rw [actualMixedFocusPacket_fourier]
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  have H:Complex.exp (↑(x*ξ+1*|ξ|^α)*Complex.I)*
       Complex.exp (↑(- |ξ|^α)*Complex.I)=Complex.exp (↑(x*ξ+0*|ξ|^α)*Complex.I):=by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _=(actualJapanese ξ^(-s)/actualLogWeight γ κ τ ξ:ℝ)*
      (Complex.exp (↑(x*ξ+1*|ξ|^α)*Complex.I)*Complex.exp (↑(- |ξ|^α)*Complex.I))*
      actualEndpointFourier (actualMixedPacket N hh) ξ:=by ring
    _=_:=by rw [H];ring

theorem actualMixedFocusPacket_integral (α x:ℝ){N h:ℝ}(hh:0<h)(hN:2≤N)(hw:2≤h*N):
    actualMixedFocusPacket α hh hN hw x=
      (∫z:ℝ, actualMixedProfile z*actualPhaseExp (fun z=>x*(N+z/h)-|N+z/h|^α) z)/(2*(Real.pi:ℂ)):=by
  unfold actualMixedFocusPacket
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  let G:=fun z:ℝ=>actualMixedProfile z*actualPhaseExp (fun z=>x*(N+z/h)-|N+z/h|^α) z
  have he:(fun ν:ℝ=>Complex.exp (↑(-2*Real.pi*ν*(-x))*Complex.I) •
      (((actualMixedFocusFrequency_compact α N hh).toSchwartzMap (actualMixedFocusFrequency_smooth α hh hN hw)):ℝ→ℂ) ν)=
      (fun ν:ℝ=>(h:ℂ)*G (2*Real.pi*h*ν-h*N)):=by
    funext ν
    rw [smul_eq_mul]
    change _*actualMixedFocusFrequency α N h ν=_
    unfold actualMixedFocusFrequency actualMixedFrequency G actualPhaseExp
    have h1:h*(2*Real.pi*ν-N)=2*Real.pi*h*ν-h*N:=by ring
    have h2:N+(2*Real.pi*h*ν-h*N)/h=2*Real.pi*ν:=by field_simp [hh.ne'];ring
    dsimp only
    rw [h1,h2,show x*(2*Real.pi*ν)-|2*Real.pi*ν|^α= -(2*Real.pi*ν*(-x))+(- |2*Real.pi*ν|^α) by ring,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [he,integral_const_mul]
  change _=(∫z,G z)/(2*(Real.pi:ℂ))
  have H:(∫ν:ℝ,G (2*Real.pi*h*ν-h*N))=((2*Real.pi*h:ℝ):ℂ)⁻¹*(∫z,G z):=by
    simpa only [sub_eq_add_neg,neg_mul] using (actualMixedIntegral_affine G (a:=2*Real.pi*h) (by positivity) (-h*N))
  rw [H]
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> push_cast <;> ring

end
end R532
