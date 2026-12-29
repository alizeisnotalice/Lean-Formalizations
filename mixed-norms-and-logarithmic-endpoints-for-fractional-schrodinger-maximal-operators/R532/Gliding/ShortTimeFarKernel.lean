module
public import R532.Gliding.ShortTimeFarSplit
public import R532.Gliding.ShortTimeNearFinite

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem shortTime_far_diff_kernel {α s ε:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hε:0<ε)
    (hβ: -1<α-s-ε)(hβ1:α-s-ε<1)(γ:ℝ):
    ∃C>0,∀A≥1,∀t:ℝ,|t| ≤A^(-α)→∀x:ℝ,1/A≤ |x|→
      ‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤
      C*A^(1-s)/(actualLogLevel 1 A)^γ*(A*|x|) ^(-1-(α-s-ε)):=by
  obtain ⟨B,hB,hHigh⟩:=shortHighRay_bound hα hα1 hs γ
  obtain ⟨D,hD,hLow⟩:=shortLowDiffWave_integral hα hα1 hs hε hβ hβ1 γ
  refine ⟨(D+2*B)/Real.pi,by positivity,?_⟩
  intro A hA t ht x hx
  have hA0:0<A:=zero_lt_one.trans_le hA
  let r:=|x|
  let R:=r*A
  let T:=t*A^α
  let W:=A^(s-1)*actualLogWeight γ 0 0 A
  have hr:0<r:=(one_div_pos.mpr hA0).trans_le hx
  have hR:1≤R:=(div_le_iff₀ hA0).mp hx
  have hW:0<W:=mul_pos (Real.rpow_pos_of_pos hA0 _) (actualLogWeight_pos γ 0 0 A)
  have ht1:|t| ≤1:=ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith))
  have hT:|T| ≤1:=by
    unfold T
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hA0.le _)]
    exact (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hA0.le _)).trans_eq (by
      rw [←Real.rpow_add hA0,neg_add_cancel,Real.rpow_zero])
  let p (d t':ℝ):ℂ:=actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α d s γ 0 0 t' r)
  have H (δ:ℝ)(hδ:δ=1∨δ= -1):‖(W:ℂ)*(p δ t-p δ 0)‖≤(D+2*B)*R^(-1-(α-s-ε)):=by
    have HT:=hHigh A hA δ hδ T hT R hR
    have HZ:=hHigh A hA δ hδ 0 (by norm_num) R hR
    have HT':Tendsto (fun X:ℝ=>∫y in 0..X,shortHighWave α δ s γ A (t*A^α) (r*A) y) atTop
      (𝓝 (actualImproperPositiveRay (shortHighWave α δ s γ A (t*A^α) (r*A)))):=HT.1
    have HZ':Tendsto (fun X:ℝ=>∫y in 0..X,shortHighWave α δ s γ A (0*A^α) (r*A) y) atTop
      (𝓝 (actualImproperPositiveRay (shortHighWave α δ s γ A (0*A^α) (r*A)))):=by simpa only [zero_mul] using HZ.1
    have H1:=shortPhysicalRay_split hα hα1 hs hA ht1 hr hδ γ HT'
    have H0:=shortPhysicalRay_split hα hα1 hs hA (t:=0) (by norm_num) hr hδ γ HZ'
    change (W:ℂ)*p δ t=_ at H1
    change (W:ℂ)*p δ 0=_ at H0
    rw [zero_mul] at H0
    rw [mul_sub,H1,H0,add_sub_add_comm]
    have hL0:Continuous (shortLowFullWave α δ s γ A 0 R):=by
      unfold shortLowFullWave
      exact (shortLowWave_continuous hα s γ A 0).mul (by unfold actualPhaseExp;fun_prop)
    have hLt:Continuous (shortLowFullWave α δ s γ A T R):=by
      unfold shortLowFullWave
      exact (shortLowWave_continuous hα s γ A T).mul (by unfold actualPhaseExp;fun_prop)
    have hIL:(∫y in (0:ℝ)..4,shortLowFullWave α δ s γ A (t*A^α) (r*A) y)-
      (∫y in (0:ℝ)..4,shortLowFullWave α δ s γ A 0 (r*A) y)=
      ∫y in (0:ℝ)..4,shortLowDiffWave α s γ A T y*actualPhaseExp (fun y=>δ*R*y) y:=by
      rw [←intervalIntegral.integral_sub (hLt.intervalIntegrable _ _) (hL0.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro y _
      simp only [shortLowFullWave,shortLowDiffWave,Pi.sub_apply,T,R,sub_mul]
    rw [hIL]
    have he:|δ*R|=R:=by rw [abs_mul,abs_of_nonneg (zero_le_one.trans hR),show |δ|=1 by rcases hδ with rfl|rfl <;>norm_num,one_mul]
    have HL:=hLow A hA T hT (δ*R) (by rwa [he])
    rw [he] at HL
    have Hpow:R⁻¹^ (2:ℕ)≤R^(-1-(α-s-ε)):=by
      rw [inv_pow,←Real.rpow_two,←Real.rpow_neg (zero_le_one.trans hR)]
      exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    have HB:B/R^2≤B*R^(-1-(α-s-ε)):=by
      rw [div_eq_mul_inv,←inv_pow]
      exact mul_le_mul_of_nonneg_left Hpow hB.le
    exact (norm_add_le _ _).trans ((add_le_add HL
      ((norm_sub_le _ _).trans (add_le_add (HT.2.trans HB) (HZ.2.trans HB)))).trans_eq (by ring))
  have hK:(W:ℂ)*(actualFractionalKernel α s γ 0 0 t r-actualFractionalKernel α s γ 0 0 0 r)=
    ((W:ℂ)*(p 1 t-p 1 0)+(W:ℂ)*(p (-1) t-p (-1) 0))/(2*(Real.pi:ℂ)):=by
    unfold actualFractionalKernel
    change (W:ℂ)*((p 1 t+p (-1) t)/(2*(Real.pi:ℂ))-(p 1 0+p (-1) 0)/(2*(Real.pi:ℂ)))=_
    ring
  have HN:W*‖actualFractionalKernel α s γ 0 0 t r-actualFractionalKernel α s γ 0 0 0 r‖≤
    ((D+2*B)/Real.pi)*R^(-1-(α-s-ε)):=by
    have HH:=congrArg norm hK
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,norm_div] at HH
    have hπ:‖2*(Real.pi:ℂ)‖=2*Real.pi:=by
      rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [HH,hπ]
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (H 1 (Or.inl rfl)) (H (-1) (Or.inr rfl)))) (by positivity)).trans_eq (by ring)
  have hKabs (u:ℝ):actualFractionalKernel α s γ 0 0 u x=actualFractionalKernel α s γ 0 0 u r:=by
    unfold r
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,actualFractionalKernel_even]
  rw [hKabs t,hKabs 0]
  refine ((le_div_iff₀ hW).mpr (by simpa [mul_comm] using HN)).trans_eq ?_
  unfold W R r actualLogWeight
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,show s-1= -(1-s) by ring,Real.rpow_neg hA0.le]
  rw [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end
end R532
