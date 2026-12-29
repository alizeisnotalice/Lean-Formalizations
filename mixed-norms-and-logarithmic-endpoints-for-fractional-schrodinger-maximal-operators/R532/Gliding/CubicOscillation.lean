module
public import R532.Gliding.CubicBump

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def cubicOscPhase (α lam b c x:ℝ):ℝ:=b*x+c*cubicPacketPhase α lam x
def cubicOscSlope (α lam b c x:ℝ):ℝ:=b+c*cubicPacketPhaseD α lam x
def cubicOscCurvature (α lam c x:ℝ):ℝ:=c*cubicPacketPhaseDD α lam x
def cubicOscThird (α lam c x:ℝ):ℝ:=c*cubicPacketPhaseDDD α lam x

def cubicOscIntegral (α lam b c δ:ℝ)(A:ℝ→ℂ):ℂ:=
  ∫x in -δ..δ,A x*actualPhaseExp (cubicOscPhase α lam b c) x

theorem cubicOscPhase_deriv {α lam b c x:ℝ}(hlam:0<lam)(hx:0<1+x/lam):
    HasDerivAt (cubicOscPhase α lam b c) (cubicOscSlope α lam b c x) x:=by
  unfold cubicOscPhase cubicOscSlope
  have H:=((hasDerivAt_id x).const_mul b).add ((cubicPacketPhase_deriv (α:=α) hlam hx).const_mul c)
  change HasDerivAt ((fun x:ℝ=>b*x)+(fun x=>c*cubicPacketPhase α lam x)) _ x
  simpa only [id_eq,mul_one] using H

theorem cubicOscSlope_deriv {α lam b c x:ℝ}(hlam:0<lam)(hx:0<1+x/lam):
    HasDerivAt (cubicOscSlope α lam b c) (cubicOscCurvature α lam c x) x:=by
  unfold cubicOscSlope cubicOscCurvature
  exact ((cubicPacketPhaseD_deriv hlam hx).const_mul c).const_add b

theorem cubicOscCurvature_deriv {α lam c x:ℝ}(hlam:0<lam)(hx:0<1+x/lam):
    HasDerivAt (cubicOscCurvature α lam c) (cubicOscThird α lam c x) x:=
  (cubicPacketPhaseDD_deriv hlam hx).const_mul c

theorem cubicOsc_basePos {lam δ x:ℝ}(hlam:1≤lam)(hδ₁:δ≤1/2)(hx:x∈Icc (-δ) δ):
    0<1+x/lam:=(by norm_num : (0:ℝ)<1/2).trans_le (cubicPacketSmall_base hlam ((abs_le.mpr hx).trans hδ₁)).1

theorem cubicOscThird_continuousOn {α lam c δ:ℝ}(hlam:1≤lam)(hδ₁:δ≤1/2):
    ContinuousOn (cubicOscThird α lam c) (Icc (-δ) δ):=by
  unfold cubicOscThird cubicPacketPhaseDDD
  exact continuousOn_const.mul ((continuousOn_const.mul
    (((continuous_const.add (continuous_id.div_const lam)).continuousOn).rpow_const
      (fun x hx=>Or.inl (cubicOsc_basePos hlam hδ₁ hx).ne'))).div_const lam)

theorem cubicOscSlope_gap {α lam b c δ x:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ:0≤δ)(hδ₁:δ≤1/2)
    (hx:x∈Icc (-δ) δ)(hFar:2*|c| *cubicPhaseBound α≤|b|):
    |b|/2≤|cubicOscSlope α lam b c x|:=by
  have hx':|x|≤1/2:=(abs_le.mpr hx).trans hδ₁
  have H:|cubicPacketPhaseD α lam x|≤cubicPhaseBound α:=
    (cubicPacketPhase_value_bounds hα hα₁ hlam hx').1.trans
      (mul_le_of_le_one_right (zero_le_one.trans (cubicPhaseBound_ge_one α)) (hx'.trans (by norm_num)))
  have H':|c*cubicPacketPhaseD α lam x|≤|b|/2:=by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left H (abs_nonneg c),hFar]
  unfold cubicOscSlope
  have Hb:|b|≤|b+c*cubicPacketPhaseD α lam x|+|c*cubicPacketPhaseD α lam x|:=by
    have H:=abs_add_le (b+c*cubicPacketPhaseD α lam x) (-(c*cubicPacketPhaseD α lam x))
    rwa [add_neg_cancel_right,abs_neg] at H
  linarith only [Hb,H']

theorem cubicOscCurvature_sign {α lam c δ:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ₁:δ≤1/2):
    (∀x∈Icc (-δ) δ,|c| *cubicCurvatureMin α≤cubicOscCurvature α lam c x)∨
    (∀x∈Icc (-δ) δ,cubicOscCurvature α lam c x≤ -(|c| *cubicCurvatureMin α)):=by
  by_cases hc:0≤c
  · right
    intro x hx
    have H:=(cubicPacketPhase_higher_bounds hα hα₁ hlam ((abs_le.mpr hx).trans hδ₁)).1
    unfold cubicOscCurvature
    rw [abs_of_nonneg hc,← mul_neg]
    exact mul_le_mul_of_nonneg_left H hc
  · left
    intro x hx
    have H:=(cubicPacketPhase_higher_bounds hα hα₁ hlam ((abs_le.mpr hx).trans hδ₁)).1
    unfold cubicOscCurvature
    rw [abs_of_neg (lt_of_not_ge hc),neg_mul,← mul_neg]
    exact mul_le_mul_of_nonpos_left H (le_of_not_ge hc)

theorem cubicOscCurvature_upper {α lam c δ x:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ₁:δ≤1/2)
    (hx:x∈Icc (-δ) δ):
    |cubicOscCurvature α lam c x|≤|c| *cubicPhaseBound α∧
    |cubicOscThird α lam c x|≤|c| *cubicPhaseBound α:=by
  have H:= (cubicPacketPhase_higher_bounds hα hα₁ hlam ((abs_le.mpr hx).trans hδ₁)).2
  unfold cubicOscCurvature cubicOscThird
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left H.1 (abs_nonneg c),mul_le_mul_of_nonneg_left H.2 (abs_nonneg c)⟩

theorem cubicOscAmplitude_variation {δ M:ℝ}(hδ:0<δ)(hδ₁:δ≤1/2)(hM:0≤M)
    (A:ℝ→ℂ)(hA:ContDiff ℝ 1 A)
    (hBound:∀x∈Icc (-δ) δ,‖A x‖≤M∧‖deriv A x‖≤M):
    ‖A δ‖+∫x in -δ..δ,‖deriv A x‖≤2*M:=by
  have hab: -δ≤δ:=by linarith
  have hF:= (hA.continuous_deriv le_rfl).norm
  have H:=intervalIntegral.integral_mono_on hab (hF.intervalIntegrable (μ:=volume) _ _) (continuous_const.intervalIntegrable (μ:=volume) _ _)
    (fun x hx=>(hBound x hx).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  linarith [mul_le_of_le_one_left hM (show δ-(-δ)≤1 by linarith),(hBound δ ⟨hab,le_rfl⟩).1]

theorem cubicOsc_first {α lam b c δ M:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ:0<δ)(hδ₁:δ≤1/2)(hM:0≤M)
    (hb:0 < |b|)(hFar:2*|c| *cubicPhaseBound α≤|b|)
    (A:ℝ→ℂ)(hA:ContDiff ℝ 1 A)(hBound:∀x∈Icc (-δ) δ,‖A x‖≤M∧‖deriv A x‖≤M):
    ‖cubicOscIntegral α lam b c δ A‖≤16*M/|b|:=by
  have hab: -δ≤δ:=by linarith
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  let S:=Icc (-δ) δ
  have hD:∀x∈S,HasDerivAt (cubicOscPhase α lam b c) (cubicOscSlope α lam b c x) x:=
    fun x hx=>cubicOscPhase_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hDD:∀x∈S,HasDerivAt (cubicOscSlope α lam b c) (cubicOscCurvature α lam c x) x:=
    fun x hx=>cubicOscSlope_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hDDD:∀x∈S,HasDerivAt (cubicOscCurvature α lam c) (cubicOscThird α lam c x) x:=
    fun x hx=>cubicOscCurvature_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hSgn:=cubicOscCurvature_sign hα hα₁ (c:=c) hlam hδ₁
  have hCurv:(∀x∈S,0≤cubicOscCurvature α lam c x)∨(∀x∈S,cubicOscCurvature α lam c x≤0):=
    hSgn.imp (fun h x hx=>(mul_nonneg (abs_nonneg _) (cubicCurvatureMin_pos hα hα₁).le).trans (h x hx))
      (fun h x hx=>(h x hx).trans (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (cubicCurvatureMin_pos hα hα₁).le)))
  have H:=actualOscillation_first_weighted hab (show 0 < |b|/2 by positivity) _ _ _
    (fun x hx=>(hD x hx).continuousAt.continuousWithinAt) (fun x hx=>(hDD x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(hDDD x hx).continuousAt.continuousWithinAt) hD hDD
    (fun x hx=>cubicOscSlope_gap hα hα₁ hlam hδ.le hδ₁ hx hFar) hCurv A (deriv A) hA.continuous.continuousOn
    (hA.continuous_deriv le_rfl).continuousOn (fun x hx=>(hA.differentiable (by norm_num) x).hasDerivAt)
  calc
    _≤(4/(|b|/2))*(2*M):=H.trans (mul_le_mul_of_nonneg_left (cubicOscAmplitude_variation hδ hδ₁ hM A hA hBound) (by positivity))
    _=_:=by ring

theorem cubicOsc_second {α lam b c δ M:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ:0<δ)(hδ₁:δ≤1/2)(hM:0≤M)
    (hc:0 < |c|)(A:ℝ→ℂ)(hA:ContDiff ℝ 1 A)(hBound:∀x∈Icc (-δ) δ,‖A x‖≤M∧‖deriv A x‖≤M):
    ‖cubicOscIntegral α lam b c δ A‖≤20*M/Real.sqrt (|c| *cubicCurvatureMin α):=by
  have hab: -δ≤δ:=by linarith
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  let S:=Icc (-δ) δ
  have hD:∀x∈S,HasDerivAt (cubicOscPhase α lam b c) (cubicOscSlope α lam b c x) x:=
    fun x hx=>cubicOscPhase_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hDD:∀x∈S,HasDerivAt (cubicOscSlope α lam b c) (cubicOscCurvature α lam c x) x:=
    fun x hx=>cubicOscSlope_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hDDD:∀x∈S,HasDerivAt (cubicOscCurvature α lam c) (cubicOscThird α lam c x) x:=
    fun x hx=>cubicOscCurvature_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have H:=actualOscillation_second_weighted hab (mul_pos hc (cubicCurvatureMin_pos hα hα₁)) _ _ _
    (fun x hx=>(hD x hx).continuousAt.continuousWithinAt) (fun x hx=>(hDD x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(hDDD x hx).continuousAt.continuousWithinAt) hD hDD
    (cubicOscCurvature_sign hα hα₁ (c:=c) hlam hδ₁) A (deriv A) hA.continuous.continuousOn
    (hA.continuous_deriv le_rfl).continuousOn (fun x _=>(hA.differentiable (by norm_num) x).hasDerivAt)
  calc
    _≤(10/Real.sqrt (|c| *cubicCurvatureMin α))*(2*M):=
      H.trans (mul_le_mul_of_nonneg_left (cubicOscAmplitude_variation hδ hδ₁ hM A hA hBound) (by positivity))
    _=_:=by ring

end
end R532
