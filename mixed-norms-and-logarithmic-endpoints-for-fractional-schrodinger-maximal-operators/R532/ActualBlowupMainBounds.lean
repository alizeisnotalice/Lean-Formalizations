module
public import R532.ActualBlowupUniformFar

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualBlowupPowerProfile (α ε r:ℝ):ℝ:=
  actualBlowupCoefficient α * α^(-ε/(1-α))*r^(-1+ε/(1-α))

def actualBlowupLogProfile (α ε r:ℝ):ℝ:=
  actualBlowupCoefficient α * (1-α)^(1+ε)*r⁻¹*(Real.log (1/r))^(-1-ε)

theorem actualBlowup_main_power {α ε t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    ‖actualFractionalStationaryMain α (α/2+ε) 0 0 0 t r‖=
      t^(1/2-ε/(1-α))*actualBlowupPowerProfile α ε r:=by
  rw [actualBlowup_main_modulus hα hα1 ht hr]
  have H:actualLogWeight 0 0 0 (actualStarFrequency α t r)=1:=by simp [actualLogWeight]
  rw [H,div_one,show α/2-(α/2+ε)= -ε by ring]
  unfold actualStarFrequency actualBlowupPowerProfile
  rw [←Real.rpow_mul (show 0≤α*t/r by positivity),show 1/(1-α)*(-ε)= -ε/(1-α) by ring,
    Real.div_rpow (by positivity) hr.le,Real.mul_rpow hα.le ht.le,
    Real.sqrt_eq_rpow]
  rw [show -ε/(1-α)= -(ε/(1-α)) by ring,Real.rpow_neg hr.le,div_inv_eq_mul]
  -- the exact factor from the stationary radius is r^(ε/(1-α)).
  have hT:t^(1/2-ε/(1-α))=t^(1/2:ℝ)*t^(-(ε/(1-α))):=by
    rw [←Real.rpow_add ht];congr 1 <;> ring
  have hR:r^(-1+ε/(1-α))=r⁻¹*r^(ε/(1-α)):=by
    rw [Real.rpow_add hr,Real.rpow_neg_one]
  rw [hR,hT]

  ring

theorem actualBlowup_logLevel_bounds {N:ℝ}(hN:1≤N):
    Real.log N≤actualLogLevel 1 N∧actualLogLevel 1 N≤Real.log N+Real.log (Real.exp 1+2):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hA:N≤actualJapanese N:=(le_abs_self _).trans (actualJapanese_abs_le _)
  have hB:actualJapanese N≤N+1:=by
    unfold actualJapanese
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  change Real.log N≤Real.log (Real.exp 1+actualJapanese N) ∧
    Real.log (Real.exp 1+actualJapanese N)≤Real.log N+Real.log (Real.exp 1+2)
  refine ⟨Real.log_le_log hN0 (by linarith [Real.exp_pos 1]),?_⟩
  rw [←Real.log_mul hN0.ne' (show Real.exp 1+2≠0 by positivity)]
  apply Real.log_le_log (add_pos (Real.exp_pos 1) (zero_lt_one.trans_le (actualJapanese_ge_one _)))
  nlinarith only [hB,mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr hN),hN]

theorem actualBlowup_log_star {α t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    Real.log (actualStarFrequency α t r)=(Real.log α+Real.log t+Real.log (1/r))/(1-α):=by
  unfold actualStarFrequency
  rw [Real.log_rpow (by positivity),Real.log_div (by positivity) hr.ne',
    Real.log_mul hα.ne' ht.ne',Real.log_div (by norm_num) hr.ne',Real.log_one]
  ring

/-- For times not microscopically small, the exact logarithm at the
moving stationary frequency is near its r-only leading value. -/
theorem actualBlowup_log_near_bound {α η:ℝ}(hα:0<α)(hα1:α<1)(hη:0<η)(hη1:η<1):
    ∃r₀:ℝ,0<r₀∧r₀<1∧∀r∈Ioo 0 r₀,
      (∀t∈Icc (r^(η/2)) (1:ℝ), (1-η)*Real.log (1/r)/(1-α)≤actualLogLevel 1 (actualStarFrequency α t r))∧
      actualLogLevel 1 (actualStarFrequency α 1 r)≤(1+η)*Real.log (1/r)/(1-α):=by
  let C:=max (2*(-Real.log α)/η) (Real.log (Real.exp 1+2)*(1-α)/η)
  have hT:Tendsto (fun r:ℝ=>Real.log (1/r)) (𝓝[>] (0:ℝ)) atTop:=by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  obtain ⟨R,hR,hBound⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually (eventually_ge_atTop C))
  let r₀:=min R (min α (1/2))
  have hr₀:0<r₀:=lt_min hR (lt_min hα (by norm_num))
  have hr₁:r₀<1:=lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  refine ⟨r₀,hr₀,hr₁,fun r hr=>?_⟩
  have hr1:r<1:=hr.2.trans hr₁
  have hU:0<Real.log (1/r):=Real.log_pos ((one_lt_div hr.1).2 (by simpa using hr1))
  have HC:C≤Real.log (1/r):=hBound ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  constructor
  · intro t ht
    have ht0:0<t:=(Real.rpow_pos_of_pos hr.1 _).trans_le ht.1
    have htLog: -(η/2)*Real.log (1/r)≤Real.log t:=by
      have H:=Real.log_le_log (Real.rpow_pos_of_pos hr.1 (η/2)) ht.1
      rw [Real.log_rpow hr.1] at H
      rw [one_div,Real.log_inv]
      convert H using 1 <;> ring
    have hC1:2*(-Real.log α)/η≤Real.log (1/r):=(le_max_left _ _).trans HC
    have H1:= (div_le_iff₀ hη).mp hC1
    have hS:=actualBlowup_log_star hα hα1 ht0 hr.1
    have H2:0≤Real.log (actualStarFrequency α t r):=by rw [hS];apply div_nonneg _ (by linarith);nlinarith only [htLog,H1,hU,hη1]
    have hN:1≤actualStarFrequency α t r:=(Real.log_nonneg_iff (actualStarFrequency_pos hα ht0 hr.1)).mp H2
    refine (le_trans ?_ (actualBlowup_logLevel_bounds hN).1)
    rw [hS]
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith only [htLog,H1]
  · have hN:1≤actualStarFrequency α 1 r:=by
      unfold actualStarFrequency
      apply Real.one_le_rpow _ (by positivity)
      rw [mul_one]
      exact (le_div_iff₀ hr.1).2 (by simpa using hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    refine (actualBlowup_logLevel_bounds hN).2.trans ?_
    rw [actualBlowup_log_star hα hα1 zero_lt_one hr.1,Real.log_one,add_zero]
    have H2:= (div_le_iff₀ hη).mp ((le_max_right _ _).trans HC)
    have hLog:Real.log α≤0:=Real.log_nonpos hα.le hα1.le
    apply (le_div_iff₀ (sub_pos.mpr hα1)).2
    field_simp [ne_of_gt (sub_pos.mpr hα1)]
    nlinarith only [H2,hLog]

end
end R532
