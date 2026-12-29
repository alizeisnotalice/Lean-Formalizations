module
public import R532.Gliding.CubicAmplitudeBounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology Interval ContDiff SchwartzMap FourierTransform ComplexConjugate
noncomputable section

def cubicSaturated (x:ℝ):ℝ:=x*glideCutoff (4*x)

theorem cubicSaturated_bound (x:ℝ):|cubicSaturated x|≤1/2:=by
  by_cases hx:|x|≤1/2
  · unfold cubicSaturated
    rw [abs_mul,abs_of_nonneg (glideCutoff_bounds _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (glideCutoff_bounds _).2).trans hx
  · unfold cubicSaturated
    rw [glideCutoff_zero (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)];linarith [lt_of_not_ge hx]),mul_zero,abs_zero]
    norm_num

theorem cubicSaturated_eq {x:ℝ}(hx:|x|≤1/4):cubicSaturated x=x:=by
  unfold cubicSaturated
  rw [glideCutoff_one (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)];linarith),mul_one]

theorem cubicSaturated_smooth:ContDiff ℝ (⊤:ℕ∞) cubicSaturated:=
  contDiff_id.mul (glideCutoff_smooth.comp (by fun_prop))

def cubicPositiveArg (N lam x:ℝ):ℝ:=N*(1+cubicSaturated x/lam)

theorem cubicPositiveArg_pos {N lam:ℝ}(hN:0<N)(hlam:1≤lam)(x:ℝ):
    0<cubicPositiveArg N lam x:=
  mul_pos hN ((by norm_num : (0:ℝ)<1/2).trans_le (cubicPacketSmall_base hlam (cubicSaturated_bound x)).1)

theorem cubicPositiveArg_smooth (N lam:ℝ):ContDiff ℝ (⊤:ℕ∞) (cubicPositiveArg N lam):=
  contDiff_const.mul (contDiff_const.add (cubicSaturated_smooth.div_const lam))

def cubicScaleCoordinate (N h η:ℝ):ℝ:=h*(2*Real.pi*η-N)

theorem cubicScaleCoordinate_smooth (N h:ℝ):ContDiff ℝ (⊤:ℕ∞) (cubicScaleCoordinate N h):=by
  unfold cubicScaleCoordinate
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)

def cubicPositiveSpectrumFn (α s γ κ N lam h δ X σ η:ℝ):ℂ:=
  ((2*Real.pi*h*N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)*
    cubicBumpComplex δ (cubicScaleCoordinate N h η)*
    Complex.exp ((-X*(2*Real.pi*η)-σ*(cubicPositiveArg N lam (cubicScaleCoordinate N h η))^α:ℝ)*Complex.I)

theorem cubicPositiveSpectrumFn_smooth {α s γ κ N lam h δ X σ:ℝ}
    (hN:0<N)(hlam:1≤lam):ContDiff ℝ (⊤:ℕ∞) (cubicPositiveSpectrumFn α s γ κ N lam h δ X σ):=by
  unfold cubicPositiveSpectrumFn
  have hArg:ContDiff ℝ (⊤:ℕ∞) (fun η=>cubicPositiveArg N lam (cubicScaleCoordinate N h η)):=
    (cubicPositiveArg_smooth N lam).comp (cubicScaleCoordinate_smooth N h)
  have hP:ContDiff ℝ (⊤:ℕ∞) (fun η=> (cubicPositiveArg N lam (cubicScaleCoordinate N h η))^α):=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p:=α) (n:=(⊤:ℕ∞)) (cubicPositiveArg_pos hN hlam (cubicScaleCoordinate N h x)).ne').comp x hArg.contDiffAt
  have hPhase:ContDiff ℝ (⊤:ℕ∞) (fun η:ℝ=>-X*(2*Real.pi*η)-σ*(cubicPositiveArg N lam (cubicScaleCoordinate N h η))^α):=
    (contDiff_const.mul (contDiff_const.mul contDiff_id)).sub (contDiff_const.mul hP)
  have hExp:ContDiff ℝ (⊤:ℕ∞) (fun η:ℝ=>Complex.exp ((-X*(2*Real.pi*η)-σ*(cubicPositiveArg N lam (cubicScaleCoordinate N h η))^α:ℝ)*Complex.I)):=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hPhase).mul contDiff_const)
  exact (contDiff_const.mul ((cubicBumpComplex_smooth δ).comp (cubicScaleCoordinate_smooth N h))).mul hExp

theorem cubicPositiveSpectrumFn_zero {α s γ κ N lam h δ X σ η:ℝ}(hδ:0<δ)
    (hη:δ≤|cubicScaleCoordinate N h η|):
    cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η=0:=by
  unfold cubicPositiveSpectrumFn cubicBumpComplex
  rw [cubicBump_zero hδ hη,Complex.ofReal_zero,mul_zero,zero_mul]

theorem cubicPositiveSpectrumFn_compact {α s γ κ N lam h δ X σ:ℝ}(hh:0<h)(hδ:0<δ):
    HasCompactSupport (cubicPositiveSpectrumFn α s γ κ N lam h δ X σ):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(N-δ/h)/(2*Real.pi)) (b:=(N+δ/h)/(2*Real.pi)))
  intro η hη
  by_contra! H
  apply hη
  apply cubicPositiveSpectrumFn_zero hδ
  by_contra! hX
  have hx:=abs_lt.mp hX
  unfold cubicScaleCoordinate at hx
  have hPi:0<2*Real.pi:=by positivity
  have hD:0<δ/h:=by positivity
  have hL:(N-δ/h)/(2*Real.pi)≤η:=by
    apply (div_le_iff₀ hPi).mpr
    have H:(-δ)/h<2*Real.pi*η-N:=(div_lt_iff₀ hh).mpr (by linarith [hx.1])
    rw [neg_div] at H
    linarith
  have hU:η≤(N+δ/h)/(2*Real.pi):=by
    apply (le_div_iff₀ hPi).mpr
    have H:2*Real.pi*η-N<δ/h:=(lt_div_iff₀ hh).mpr (by linarith [hx.2])
    linarith
  exact H ⟨hL,hU⟩

def cubicPositiveSpectrum (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):GlideSchwartz:=
  (cubicPositiveSpectrumFn_compact (α:=α) (s:=s) (γ:=γ) (κ:=κ) (N:=N) (lam:=lam) (X:=X) (σ:=σ) hh hδ).toSchwartzMap
    (cubicPositiveSpectrumFn_smooth hN hlam)

theorem cubicPositiveSpectrum_apply (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(η:ℝ):
    cubicPositiveSpectrum α s γ κ N lam h δ X σ hN hlam hh hδ η=
      cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η:=rfl

theorem cubicPositiveSpectrum_phase {α s γ κ N lam h δ X σ η:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η=
      ((2*Real.pi*h*N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)*
      cubicBumpComplex δ (cubicScaleCoordinate N h η)*
      Complex.exp ((-X*(2*Real.pi*η)-σ*|2*Real.pi*η| ^α:ℝ)*Complex.I):=by
  by_cases hx:δ≤|cubicScaleCoordinate N h η|
  · rw [cubicPositiveSpectrumFn_zero hδ hx]
    rw [show cubicBumpComplex δ (cubicScaleCoordinate N h η)=0 by simp [cubicBumpComplex,cubicBump_zero hδ hx],mul_zero,zero_mul]
  · have hx':|cubicScaleCoordinate N h η|≤1/4:=(lt_of_not_ge hx).le.trans hδ₁
    have hEq:cubicPositiveArg N lam (cubicScaleCoordinate N h η)=2*Real.pi*η:=by
      unfold cubicPositiveArg
      rw [cubicSaturated_eq hx',cubicScaleCoordinate,← hhN]
      field_simp
      ring
    have hp:0<2*Real.pi*η:=hEq ▸ cubicPositiveArg_pos hN hlam _
    unfold cubicPositiveSpectrumFn
    rw [hEq,abs_of_pos hp]

end
end R532
