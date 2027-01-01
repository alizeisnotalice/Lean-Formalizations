module

public import Gap.Geometry.CommonTimeBoundaryDerivative

/-! # Integrate (W19) on the physical common potential and angle -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1200000 in
theorem actual_common_time_square_integral (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (e : Amb n ⊗[ℝ] Amb n)
    {a b : ℝ} (hab : a ≤ b) (hb : 2*Real.exp b ≤ S.U)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfPos : ∀ u, 0 ≤ f u) (I : ℝ → ℝ) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    let v r := S.scale (Real.exp r) x
    let V r := scalePrimitive S.scale (Real.exp r) x
    let M r := L (scalePrimitiveGradient S.scale (Real.exp r) x)
    let D r := L (gradS (S.scale (Real.exp r)) x)
    let b' r := 96*(v r-saturatedScale s S.U heatCutoff S.density (Real.exp r) x)-(49/200 : ℝ)*v r
    let H r := f (V r/s)
    let E r := H r*(I r+‖M r‖^2/v r)
    let F r := H r*I r+(deriv f (V r/s)/s)*‖M r‖^2
    H a = 0 →
    (∀ r ∈ Icc a b, H r ≠ 0 →
      v r ≤ scaleCeiling s (Real.exp r)/(2^52 : ℝ) ∧ ‖D r‖^2 ≤ I r*b' r) →
    IntervalIntegrable (fun r => H r*I r) volume a b →
    IntervalIntegrable E volume a b ∧ IntervalIntegrable F volume a b ∧
      (1/1600 : ℝ)*(∫ r in a..b,E r) ≤ ∫ r in a..b,F r := by
  intro L v V M D b' H E F hStart hScore hI
  let P r := H r*‖M r‖^2/v r
  have hrU (r : ℝ) (hr : r ∈ Icc a b) : 2*Real.exp r ≤ S.U :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2) (by norm_num : (0:ℝ) ≤ 2)).trans hb
  have hp (r : ℝ) (hr : r ∈ Icc a b) : 0 < v r :=
    (S.temporal hs hx (Real.exp_pos r) (hrU r hr)).1
  have hD (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt v (96*(v r-saturatedScale s S.U heatCutoff S.density (Real.exp r) x)) r ∧
      HasDerivAt V (v r) r ∧ HasDerivAt M (D r) r := by
    have h := actual_common_primitive_log_derivatives S hs (Real.exp_pos r) (hrU r hr) hx e
    simpa only [Real.log_exp,L,v,V,M,D] using h
  have hv : ContinuousOn v (Icc a b) := fun r hr => (hD r hr).1.continuousAt.continuousWithinAt
  have hV : ContinuousOn V (Icc a b) := fun r hr => (hD r hr).2.1.continuousAt.continuousWithinAt
  have hM : ContinuousOn M (Icc a b) := fun r hr => (hD r hr).2.2.continuousAt.continuousWithinAt
  have hH : ContinuousOn H (Icc a b) := hf.continuous.comp_continuousOn (hV.div_const _)
  have hfV' : ContinuousOn (fun r => deriv f (V r/s)) (Icc a b) :=
    (hf.continuous_deriv (by simp)).comp_continuousOn (hV.div_const _)
  have hMb : IntervalIntegrable P volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hH.mul (hM.norm.pow 2)).div hv (fun r hr => (hp r hr).ne')
  have hE : IntervalIntegrable E volume a b := by
    unfold E
    simp_rw [mul_add,← mul_div_assoc]
    exact hI.add hMb
  have hF : IntervalIntegrable F volume a b := by
    refine hI.add (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hab]
    exact (hfV'.div_const s).mul (hM.norm.pow 2)
  obtain ⟨hPd,hP⟩ := actual_common_time_boundary_continuous_derivative S hs hx e hf hab hb
  have hPInt : IntervalIntegrable (deriv P) volume a b :=
    (show ContinuousOn (deriv P) (uIcc a b) by rw [uIcc_of_le hab]; exact hP).intervalIntegrable
  have hFTC := intervalIntegral.integral_deriv_eq_sub (fun r hr => hPd r (uIcc_of_le hab ▸ hr)) hPInt
  change (∫ r in a..b,deriv P r) = P b-P a at hFTC
  have hP₀ : P a = 0 := by simp only [P,hStart,zero_mul,zero_div]
  have hPb : 0 ≤ P b := div_nonneg (mul_nonneg (hfPos _) (sq_nonneg _)) (hp b ⟨hab,le_rfl⟩).le
  have hPI : 0 ≤ ∫ r in a..b,deriv P r := by
    change 0 ≤ ∫ r in a..b,deriv P r
    rw [hFTC,hP₀,sub_zero]
    exact hPb
  have hPoint (r : ℝ) (hr : r ∈ Icc a b) : (1/1600 : ℝ)*E r+deriv P r ≤ F r := by
    by_cases hZero : H r = 0
    · have hm : IsLocalMin f (V r/s) := Filter.Eventually.of_forall (fun y => by
        change f (V r/s) ≤ f y
        rw [show f (V r/s) = 0 from hZero]
        exact hfPos y)
      have hf₀ := hm.deriv_eq_zero
      have hfAt := (hf.differentiable (by simp) (V r/s)).hasDerivAt.comp r ((hD r hr).2.1.div_const s)
      have hP₀' := ((hfAt.mul (hD r hr).2.2.norm_sq).div (hD r hr).1 (hp r hr).ne').deriv
      change deriv P r = _ at hP₀'
      simp only [Function.comp_apply,Pi.mul_apply,hf₀,show f (V r/s) = 0 from hZero,
        zero_mul,zero_add,sub_zero,zero_div] at hP₀'
      simp only [E,F,hZero,hf₀,hP₀',zero_mul,mul_zero,zero_add,zero_div,le_refl]
    · obtain ⟨hAct,hSq⟩ := hScore r hr hZero
      have h := actual_common_time_square_dominates S hs (Real.exp_pos r) (hrU r hr) hx hAct e f
        (I := I r) ((hf.differentiable (by simp)).differentiableAt) (hfPos _)
      simp only [Real.log_exp] at h
      simpa only [E,← mul_assoc] using h hSq
  have h := intervalIntegral.integral_mono_on hab ((hE.const_mul (1/1600 : ℝ)).add hPInt) hF hPoint
  rw [intervalIntegral.integral_add (hE.const_mul _) hPInt,intervalIntegral.integral_const_mul] at h
  exact ⟨hE,hF,(le_add_of_nonneg_right hPI).trans h⟩

end YauGap.Geometry
