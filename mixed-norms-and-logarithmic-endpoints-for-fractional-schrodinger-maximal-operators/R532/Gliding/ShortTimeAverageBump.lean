module
public import R532.Gliding.ShortTimeStationaryEndpoint
public import R532.Gliding.CubicBump

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def shortTimeBump (u:ℝ):ℝ:=cubicBump (1/4) (u-3/4)

theorem shortTimeBump_nonneg (u:ℝ):0≤shortTimeBump u:=cubicBump_nonneg (by norm_num) _

theorem shortTimeBump_smooth:ContDiff ℝ ∞ shortTimeBump:=(cubicBump_smooth (1/4)).comp (contDiff_id.sub contDiff_const)

theorem shortTimeBump_zero {u:ℝ}(hu:u∉Icc (1/2:ℝ) 1):shortTimeBump u=0:=by
  unfold shortTimeBump
  apply cubicBump_zero (by norm_num)
  have H:¬(1/2≤u ∧ u≤1):=hu
  rw [le_abs]
  by_cases h:u<1/2
  · right;linarith
  · left;have H':1<u:=lt_of_not_ge (fun H'=>H ⟨le_of_not_gt h,H'⟩);linarith

theorem shortTimeBump_compact:HasCompactSupport shortTimeBump:=by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  exact fun x hx=>by by_contra h;exact hx (shortTimeBump_zero h)

theorem shortTimeBump_integrable:Integrable shortTimeBump:=shortTimeBump_smooth.continuous.integrable_of_hasCompactSupport shortTimeBump_compact

theorem shortTimeBump_mass:∫u,shortTimeBump u=1:=by
  unfold shortTimeBump
  rw [show (fun u:ℝ=>cubicBump (1/4) (u-3/4))=fun u=>cubicBump (1/4) (u+ -(3/4)) by funext u;rw [sub_eq_add_neg]]
  rw [integral_add_right_eq_self]
  exact cubicBump_integral (by norm_num)

def shortTimeBumpSchwartz:GlideSchwartz:=
  (show HasCompactSupport (fun u:ℝ=>(shortTimeBump u:ℂ)) from by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1/2:ℝ)) (b:=1))
    intro x hx;by_contra h;exact hx (by simp [shortTimeBump_zero h])).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp shortTimeBump_smooth)

def shortAveragePhase (v:ℝ):ℂ:=∫u:ℝ,(shortTimeBump u:ℂ)*actualPhaseExp (fun u=>v*u) u

theorem shortAveragePhase_fourier (v:ℝ):
    shortAveragePhase v=(𝓕 shortTimeBumpSchwartz) (-v/(2*Real.pi)):=by
  unfold shortAveragePhase
  rw [←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp only [smul_eq_mul]
  change (shortTimeBump u:ℂ)*actualPhaseExp (fun u=>v*u) u=Complex.exp _*(shortTimeBump u:ℂ)
  unfold actualPhaseExp
  rw [mul_comm]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring

theorem shortAveragePhase_norm_le_one (v:ℝ):‖shortAveragePhase v‖≤1:=by
  unfold shortAveragePhase
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shortTimeBump_nonneg _),actualPhaseExp_norm,mul_one]
  exact shortTimeBump_mass

theorem shortAveragePhase_power_decay (n:ℕ):
    ∃C>0,∀v:ℝ,1≤ |v|→‖shortAveragePhase v‖≤C/ |v| ^n:=by
  let g:=𝓕 shortTimeBumpSchwartz
  let C:=(2*Real.pi)^n*(1+SchwartzMap.seminorm ℝ n 0 g)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun v hv=>?_⟩
  have hv0:0< |v|:=zero_lt_one.trans_le hv
  have H:=g.le_seminorm ℝ n 0 (-v/(2*Real.pi))
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at H
  rw [abs_div,abs_neg,abs_of_pos (by positivity:0<2*Real.pi),div_pow] at H
  rw [shortAveragePhase_fourier]
  change ‖g (-v/(2*Real.pi))‖≤C/ |v|^n
  apply (le_div_iff₀ (pow_pos hv0 _)).mpr
  rw [div_mul_eq_mul_div] at H
  have HH:|v|^n*‖g (-v/(2*Real.pi))‖≤SchwartzMap.seminorm ℝ n 0 g*(2*Real.pi)^n:=
    (div_le_iff₀ (pow_pos (show 0<2*Real.pi by positivity) n)).mp H
  rw [mul_comm]
  exact HH.trans (by unfold C;rw [mul_comm ((2*Real.pi)^n)];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end
end R532
