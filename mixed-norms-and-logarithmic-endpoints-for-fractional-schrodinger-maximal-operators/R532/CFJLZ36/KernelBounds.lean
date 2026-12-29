module
public import R532.CFJLZ36.PhysicalKernel

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

/-- Literal physical annulus estimates, including the exact high-time
\(R^{-1/2}\) factor and far nonstationary quadratic decay. -/
theorem annulusKernel_bounds {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s):
    ∃C>0,∃K≥1,∀N≥1,∀R≥1,∀t x:ℝ,
      (‖annulusKernel α s N t x‖≤C*N^(1-s)) ∧
      (R/2≤N^α*|t|→‖annulusKernel α s N t x‖≤C*N^(1-s)/Real.sqrt R) ∧
      (N^α*|t|≤R→K*R/N≤ |x|→
       ‖annulusKernel α s N t x‖≤C*N^(-1-s)/|x|^2):=by
  obtain ⟨D,hD,k,hk,hDK⟩:=normalizedKernel_bounds hα hα1 hs
  let C:=2*D/(2*Real.pi)
  let K:=k+1
  have hC:0<C:=by dsimp [C];positivity [Real.pi_pos]
  have hK:1≤K:=by dsimp [K];linarith
  refine ⟨C,hC,K,hK,?_⟩
  intro N hN R hR t x
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hPow:0≤N^(1-s):=Real.rpow_nonneg hN0.le _
  let A:=N^(1-s)/(2*Real.pi)
  have hA:0≤A:=by dsimp [A];positivity [Real.pi_pos]
  have H:=hDK N hN (N*x) (N^α*t)
  rw [annulusKernel_scaled hα hN,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
  change A*‖normalizedKernel α s N (N*x) (N^α*t)‖≤_ ∧ _ ∧ _
  have hY:|N^α*t|=N^α*|t|:=by rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
  have hX:|N*x|=N*|x|:=by rw [abs_mul,abs_of_nonneg hN0.le]
  constructor
  · refine (mul_le_mul_of_nonneg_left H.1 hA).trans ?_
    have he:C*N^(1-s)=2*(A*D):=by dsimp [A,C];ring
    rw [he]
    linarith [mul_nonneg hA hD.le]
  constructor
  · intro hR'
    have hY0:0< |N^α*t|:=by rw [hY];exact (by positivity:0<R/2).trans_le hR'
    have H':=H.2.1 (abs_pos.mp hY0)
    have hR'' : Real.sqrt R≤2*Real.sqrt |N^α*t|:=by
      have h:=Real.sqrt_le_sqrt (show R≤4*|N^α*t| by rw [hY];linarith)
      rw [Real.sqrt_mul (by norm_num:0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq_eq_abs];norm_num] at h
      exact h
    refine (mul_le_mul_of_nonneg_left H' hA).trans ?_
    rw [←mul_div_assoc]
    have hE:A*D*2=C*N^(1-s):=by dsimp [A,C];ring
    rw [←hE]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hY0) (Real.sqrt_pos.mpr hR0)).2
    nlinarith only [mul_le_mul_of_nonneg_left hR'' (mul_nonneg hA hD.le)]
  · intro hT hx
    have hx0:0< |x|:=(div_pos (mul_pos (lt_of_lt_of_le zero_lt_one hK) hR0) hN0).trans_le hx
    have hFar:k*|N^α*t|< |N*x|:=by
      rw [hX,hY]
      have h1:=mul_le_mul_of_nonneg_left hT (zero_le_one.trans hk)
      have h2:K*R≤N*|x|:=by nlinarith [(div_le_iff₀ hN0).mp hx]
      exact h1.trans_lt ((by dsimp [K];nlinarith only [hR0]:k*R<K*R).trans_le h2)
    refine (mul_le_mul_of_nonneg_left (H.2.2 hFar) hA).trans ?_
    rw [hX,←mul_div_assoc]
    have hDen: (N*|x|)^2≤(1+N*|x|)^2:=pow_le_pow_left₀ (mul_nonneg hN0.le (abs_nonneg _)) (by linarith) 2
    refine (div_le_div_of_nonneg_left (mul_nonneg hA hD.le) (sq_pos_of_pos (mul_pos hN0 hx0)) hDen).trans ?_
    have hS:N^(1-s)/N^2=N^(-1-s):=by
      rw [←Real.rpow_natCast,←Real.rpow_sub hN0,show 1-s-(2:ℕ)= -1-s by ring]
    have hEq:A*D/(N*|x|)^2=(D/(2*Real.pi))*N^(-1-s)/|x|^2:=by
      dsimp [A];rw [mul_pow]
      calc
        _=(D/(2*Real.pi))*(N^(1-s)/N^2)/|x|^2:=by ring
        _=_:=by rw [hS]
    rw [hEq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
    dsimp [C];apply div_le_div_of_nonneg_right (by linarith) (by positivity [Real.pi_pos])

end
end R532.CFJLZ36
