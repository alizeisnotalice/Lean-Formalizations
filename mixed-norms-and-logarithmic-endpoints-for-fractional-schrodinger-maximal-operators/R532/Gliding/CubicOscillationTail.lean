module
public import R532.Gliding.CubicOscillation

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem cubicOsc_far_twice {α lam b c δ M:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ:0<δ)(hδ₁:δ≤1/2)(hM:0≤M)
    (hb:0 < |b|)(hFar:2*|c| *cubicPhaseBound α≤ |b|)
    (A:ℝ→ℂ)(hA:ContDiff ℝ 2 A)(hBound:∀x∈Icc (-δ) δ,‖A x‖≤M∧‖deriv A x‖≤M∧‖deriv (deriv A) x‖≤M)
    (hA₀:A (-δ)=0)(hA₁:A δ=0)(hdA₀:deriv A (-δ)=0)(hdA₁:deriv A δ=0):
    ‖cubicOscIntegral α lam b c δ A‖≤84*M/|b| ^2:=by
  have hab: -δ≤δ:=by linarith
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  let S:=Icc (-δ) δ
  have hD:∀x∈S,HasDerivAt (cubicOscPhase α lam b c) (cubicOscSlope α lam b c x) x:=
    fun x hx=>cubicOscPhase_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hDD:∀x∈S,HasDerivAt (cubicOscSlope α lam b c) (cubicOscCurvature α lam c x) x:=
    fun x hx=>cubicOscSlope_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hDDD:∀x∈S,HasDerivAt (cubicOscCurvature α lam c) (cubicOscThird α lam c x) x:=
    fun x hx=>cubicOscCurvature_deriv hlam₀ (cubicOsc_basePos hlam hδ₁ hx)
  have hHd:ContDiff ℝ 1 (deriv A):=(show ContDiff ℝ (1+1) A from hA).deriv'
  have H:=actualOscillation_nonstationary_decay hab (delta:=1/2) (C:=1) (H:=|b|) (by norm_num) (by norm_num) hM hb
    _ _ _ _
    (fun x hx=>(hD x hx).continuousAt.continuousWithinAt) (fun x hx=>(hDD x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(hDDD x hx).continuousAt.continuousWithinAt) (cubicOscThird_continuousOn hlam hδ₁)
    hD hDD hDDD
    (fun x hx=>by have H:=cubicOscSlope_gap hα hα₁ hlam hδ.le hδ₁ hx hFar;linarith)
    (fun x hx=>by
      have H:=cubicOscCurvature_upper hα hα₁ hlam hδ₁ hx (c:=c)
      have h':|c| *cubicPhaseBound α≤1*|b|:=by linarith [abs_nonneg b]
      exact ⟨H.1.trans h',H.2.trans h'⟩)
    A (deriv A) (deriv (deriv A)) hA.continuous.continuousOn (hA.continuous_deriv (by norm_num)).continuousOn
    (hHd.continuous_deriv le_rfl).continuousOn (fun x _=>(hA.differentiable (by norm_num) x).hasDerivAt)
    (fun x _=>(hHd.differentiable (by norm_num) x).hasDerivAt) hA₀ hA₁ hdA₀ hdA₁ hBound
  have H':‖cubicOscIntegral α lam b c δ A‖≤(δ-(-δ))*M*84/|b| ^2:=by
    unfold cubicOscIntegral
    norm_num at H ⊢
    exact H
  exact H'.trans (div_le_div_of_nonneg_right (by nlinarith only [mul_le_of_le_one_left hM (show δ-(-δ)≤1 by linarith)]) (by positivity))

def cubicOscTailConstant (α M:ℝ):ℝ:=
  max ((20*M/Real.sqrt (cubicCurvatureMin α))*(1+8*cubicPhaseBound α)^2) (336*M)

theorem cubicOsc_tail {α lam b c δ M:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hδ:0<δ)(hδ₁:δ≤1/2)(hM:0≤M)
    (hc:lam≤ |c|)(hc':|c|≤4*lam)
    (A:ℝ→ℂ)(hA:ContDiff ℝ 2 A)(hBound:∀x∈Icc (-δ) δ,‖A x‖≤M∧‖deriv A x‖≤M∧‖deriv (deriv A) x‖≤M)
    (hA₀:A (-δ)=0)(hA₁:A δ=0)(hdA₀:deriv A (-δ)=0)(hdA₁:deriv A δ=0):
    ‖cubicOscIntegral α lam b c δ A‖≤
      cubicOscTailConstant α M/(Real.sqrt lam*(1+|b|/lam)^2):=by
  let K:=cubicPhaseBound α
  let k:=cubicCurvatureMin α
  let C:=cubicOscTailConstant α M
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have hK:1≤K:=cubicPhaseBound_ge_one α
  have hk:0<k:=cubicCurvatureMin_pos hα hα₁
  have hlamS:0<Real.sqrt lam:=Real.sqrt_pos.mpr hlam₀
  have hDen:0<1+|b|/lam:=by positivity
  by_cases hNear:|b|≤8*K*lam
  · have H:=cubicOsc_second (b:=b) hα hα₁ hlam hδ hδ₁ hM (hlam₀.trans_le hc) A (hA.of_le (by norm_num))
      (fun x hx=>⟨(hBound x hx).1,(hBound x hx).2.1⟩)
    have hS:Real.sqrt lam*Real.sqrt k≤Real.sqrt (|c| *k):=by
      rw [← Real.sqrt_mul hlam₀.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc hk.le)
    have h₁:20*M/Real.sqrt (|c| *k)≤20*M/(Real.sqrt lam*Real.sqrt k):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hS
    have hR:1+|b|/lam≤1+8*K:=by
      have H:|b|/lam≤8*K:=(div_le_iff₀ hlam₀).mpr hNear
      linarith
    have h₂:20*M/(Real.sqrt lam*Real.sqrt k)≤C/(Real.sqrt lam*(1+|b|/lam)^2):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hC:(20*M/Real.sqrt k)*(1+8*K)^2≤C:=le_max_left _ _
      have hSq:=pow_le_pow_left₀ hDen.le hR 2
      have hMul:=mul_le_mul_of_nonneg_left hSq (show 0≤20*M/Real.sqrt k by positivity)
      have hProd:20*M*(1+|b|/lam)^2≤C*Real.sqrt k:=by
        have H:20*M/Real.sqrt k*(1+|b|/lam)^2≤C:=hMul.trans hC
        rw [div_mul_eq_mul_div] at H
        exact (div_le_iff₀ (by positivity)).mp H
      nlinarith only [mul_le_mul_of_nonneg_left hProd hlamS.le]
    exact H.trans (h₁.trans h₂)
  · have hB:8*K*lam< |b|:=lt_of_not_ge hNear
    have hblam:lam≤ |b|:=by nlinarith [mul_le_mul_of_nonneg_right hK hlam₀.le]
    have hb:0 < |b|:=hlam₀.trans_le hblam
    have hFar:2*|c| *K≤ |b|:=by nlinarith only [mul_le_mul_of_nonneg_right hc' (show 0≤2*K by positivity),hB.le]
    have H:=cubicOsc_far_twice hα hα₁ hlam hδ hδ₁ hM hb hFar A hA hBound hA₀ hA₁ hdA₀ hdA₁
    have hR:1+|b|/lam≤2*|b|/lam:=by
      have H:1≤ |b|/lam:=(one_le_div hlam₀).mpr hblam
      rw [mul_div_assoc]
      linarith only [H]
    have hDen':Real.sqrt lam*(1+|b|/lam)^2≤4*|b| ^2:=by
      have hSQ:=pow_le_pow_left₀ hDen.le hR 2
      have hL:Real.sqrt lam≤lam^2:=by
        have H:Real.sqrt lam≤lam:=(Real.sqrt_le_iff).mpr ⟨hlam₀.le,by nlinarith⟩
        exact H.trans (by nlinarith)
      calc
        _≤Real.sqrt lam*(2*|b|/lam)^2:=mul_le_mul_of_nonneg_left hSQ hlamS.le
        _≤lam^2*(2*|b|/lam)^2:=mul_le_mul_of_nonneg_right hL (sq_nonneg _)
        _=_:=by field_simp;ring
    have hC:336*M≤C:=le_max_right _ _
    have h₂:84*M/|b| ^2≤C/(Real.sqrt lam*(1+|b|/lam)^2):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _≤84*M*(4*|b| ^2):=mul_le_mul_of_nonneg_left hDen' (by positivity)
        _=(336*M)*|b| ^2:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hC (by positivity)
    exact H.trans h₂

end
end R532
