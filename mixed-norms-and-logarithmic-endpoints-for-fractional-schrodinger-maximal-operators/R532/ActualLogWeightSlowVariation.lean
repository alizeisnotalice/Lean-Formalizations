module
public import R532.ActualLogWeightStationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLogLevel_logderiv_small (j:ℕ){x:ℝ}(hx:0<x):
    |x*(deriv (actualLogLevel (j+1)) x/actualLogLevel (j+1) x)|≤
      (actualLogLevel (j+1) x)⁻¹:=by
  let J:=actualLogLevel j x
  let K:=actualLogLevel (j+1) x
  have hJ:0<J:=actualLogLevel_pos j x
  have hK:0<K:=actualLogLevel_pos (j+1) x
  have hE:0<Real.exp 1+J:=add_pos (Real.exp_pos _) hJ
  rw [actualLogLevel_succ_deriv]
  change |x*((Real.exp 1+J)⁻¹*deriv (actualLogLevel j) x/K)|≤K⁻¹
  have hEq:x*((Real.exp 1+J)⁻¹*deriv (actualLogLevel j) x/K)=
      (J/(Real.exp 1+J))*(x*(deriv (actualLogLevel j) x/J))*K⁻¹:=by field_simp
  rw [hEq,abs_mul,abs_mul,abs_of_nonneg (div_nonneg hJ.le hE.le),abs_of_pos (inv_pos.mpr hK)]
  have h1:J/(Real.exp 1+J)≤1:=(div_le_one hE).2 (by linarith [Real.exp_pos (1:ℝ)])
  have h2:|x*(deriv (actualLogLevel j) x/J)|≤1:=by
    rw [abs_mul,abs_of_pos hx]
    calc
      _ ≤ x*(1/x):=mul_le_mul_of_nonneg_left (actualLogLevel_logderiv_bound j hx) hx.le
      _ = 1:=by field_simp
  simpa using mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (inv_pos.mpr hK).le

def actualLogWeightLogCoordinate (γ κ τ t:ℝ):ℝ:=
  γ*Real.log (actualLogLevel 1 (Real.exp t))+
  κ*Real.log (actualLogLevel 2 (Real.exp t))+
  τ*Real.log (actualLogLevel 3 (Real.exp t))

theorem actualLogWeightLogCoordinate_smooth (γ κ τ:ℝ):
    ContDiff ℝ ∞ (actualLogWeightLogCoordinate γ κ τ):=by
  unfold actualLogWeightLogCoordinate
  exact ((contDiff_const.mul (((actualLogLevel_smooth 1).comp Real.contDiff_exp).log
    (fun t=>(actualLogLevel_pos 1 _).ne'))).add
    (contDiff_const.mul (((actualLogLevel_smooth 2).comp Real.contDiff_exp).log
    (fun t=>(actualLogLevel_pos 2 _).ne')))).add
    (contDiff_const.mul (((actualLogLevel_smooth 3).comp Real.contDiff_exp).log
    (fun t=>(actualLogLevel_pos 3 _).ne')))

theorem actualLogWeightLogCoordinate_eq (γ κ τ t:ℝ):
    actualLogWeightLogCoordinate γ κ τ t=Real.log (actualLogWeight γ κ τ (Real.exp t)):=by
  unfold actualLogWeightLogCoordinate actualLogWeight
  have H(j:ℕ)(r:ℝ):0<(actualLogLevel j (Real.exp t))^r:=Real.rpow_pos_of_pos (actualLogLevel_pos j _) _
  rw [Real.log_mul (mul_pos (H 1 γ) (H 2 κ)).ne' (H 3 τ).ne',
    Real.log_mul (H 1 γ).ne' (H 2 κ).ne']
  rw [Real.log_rpow (actualLogLevel_pos 1 _),Real.log_rpow (actualLogLevel_pos 2 _),Real.log_rpow (actualLogLevel_pos 3 _)]

theorem actualLogWeightCoordinate_deriv (γ κ τ t:ℝ):
    deriv (actualLogWeightLogCoordinate γ κ τ) t=
      γ*(Real.exp t*(deriv (actualLogLevel 1) (Real.exp t)/actualLogLevel 1 (Real.exp t)))+
      κ*(Real.exp t*(deriv (actualLogLevel 2) (Real.exp t)/actualLogLevel 2 (Real.exp t)))+
      τ*(Real.exp t*(deriv (actualLogLevel 3) (Real.exp t)/actualLogLevel 3 (Real.exp t))):=by
  let d:=fun j=>Real.exp t*(deriv (actualLogLevel j) (Real.exp t)/actualLogLevel j (Real.exp t))
  have H(j:ℕ):HasDerivAt (fun x=>Real.log (actualLogLevel j (Real.exp x))) (d j) t:=by
    simpa only [Function.comp_def,mul_comm] using (actualLogLevel_log_hasDeriv j (Real.exp t)).comp t (Real.hasDerivAt_exp t)
  have HD:HasDerivAt (actualLogWeightLogCoordinate γ κ τ) (γ*d 1+κ*d 2+τ*d 3) t:=by
    rw [show actualLogWeightLogCoordinate γ κ τ=
      (fun x=>γ*Real.log (actualLogLevel 1 (Real.exp x)))+
      (fun x=>κ*Real.log (actualLogLevel 2 (Real.exp x)))+
      (fun x=>τ*Real.log (actualLogLevel 3 (Real.exp x))) from rfl]
    exact (((H 1).const_mul γ).add ((H 2).const_mul κ)).add ((H 3).const_mul τ)
  exact HD.deriv

theorem actualLogWeightCoordinate_deriv_bound (γ κ τ t:ℝ):
    |deriv (actualLogWeightLogCoordinate γ κ τ) t|≤
      |γ|/(actualLogLevel 1 (Real.exp t))+|κ|/(actualLogLevel 2 (Real.exp t))+
      |τ|/(actualLogLevel 3 (Real.exp t)):=by
  rw [actualLogWeightCoordinate_deriv]
  let d:=fun j=>Real.exp t*(deriv (actualLogLevel j) (Real.exp t)/actualLogLevel j (Real.exp t))
  change |γ*d 1+κ*d 2+τ*d 3|≤_
  calc
    _ ≤ |γ*d 1+κ*d 2|+|τ*d 3|:=abs_add_le _ _
    _ ≤ |γ*d 1|+|κ*d 2|+|τ*d 3|:=add_le_add_left (abs_add_le _ _) _
    _ ≤ _ :=by
      simp only [abs_mul,div_eq_mul_inv]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (actualLogLevel_logderiv_small 0 (Real.exp_pos _)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (actualLogLevel_logderiv_small 1 (Real.exp_pos _)) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (actualLogLevel_logderiv_small 2 (Real.exp_pos _)) (abs_nonneg _))

theorem actualLogWeightCoordinate_deriv_tendsto (γ κ τ:ℝ):
    Tendsto (fun t=>|deriv (actualLogWeightLogCoordinate γ κ τ) t|) atTop (𝓝 0):=by
  have H(j:ℕ)(a:ℝ):Tendsto (fun t=>a/actualLogLevel j (Real.exp t)) atTop (𝓝 0):=
    ((actualLogLevel_atTop j).comp Real.tendsto_exp_atTop).const_div_atTop a
  have H':Tendsto (fun t=>|γ|/actualLogLevel 1 (Real.exp t)+|κ|/actualLogLevel 2 (Real.exp t)+
    |τ|/actualLogLevel 3 (Real.exp t)) atTop (𝓝 0):=by
    simpa using ((H 1 |γ|).add (H 2 |κ|)).add (H 3 |τ|)
  exact squeeze_zero (fun t=>abs_nonneg _) (actualLogWeightCoordinate_deriv_bound γ κ τ) H'

end
end R532
