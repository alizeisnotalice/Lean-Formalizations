module
public import R532.Gliding.ShortTimeStationaryScale
public import R532.ActualLogWeightPowerComparability

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortStationary_near_scale {α:ℝ}(hα:0<α)(hα1:α<1)(M:ℝ):
    ∀ᶠ A:ℝ in atTop,∀r:ℝ,0<r → r≤A^(-(2:ℝ)) → M≤actualStarScale α (A^(-α)) r:=by
  let d:=α^(1/(1-α))
  let e:=α/(1-α)/2
  have hd:0<d:=Real.rpow_pos_of_pos hα _
  have he:0<e:=by unfold e;positivity
  have H:Tendsto (fun A:ℝ=>Real.sqrt (d^α)*A^e) atTop atTop:=
    (tendsto_rpow_atTop he).const_mul_atTop (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hd _))
  filter_upwards [eventually_ge_atTop (1:ℝ),H.eventually_ge_atTop M] with A hA hM
  intro r hr hR
  have hA0:0<A:=zero_lt_one.trans_le hA
  have hT:0<A^(-α):=Real.rpow_pos_of_pos hA0 _
  let N:=actualStarFrequency α (A^(-α)) r
  have hN:d*A^((2-α)/(1-α))≤N:=by
    have H':α*A^(2-α)≤α*A^(-α)/r:=by
      rw [show 2-α= -α+2 by ring,Real.rpow_add hA0]
      have hAR:A^(2:ℝ)≤1/r:=by
        have H:=one_div_le_one_div_of_le hr hR
        rw [one_div,Real.rpow_neg hA0.le,inv_inv] at H
        simpa only [one_div] using H
      calc
        α*(A^(-α)*A^(2:ℝ))≤(α*A^(-α))*(1/r):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left hAR (by positivity)
        _=_:=by ring
    have H:=Real.rpow_le_rpow (by positivity : 0≤α*A^(2-α)) H' (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
    rw [Real.mul_rpow hα.le (by positivity),←Real.rpow_mul hA0.le] at H
    simpa [N,actualStarFrequency,d,div_eq_mul_inv,mul_comm] using H
  have hPow:(d*A^((2-α)/(1-α)))^α≤N^α:=Real.rpow_le_rpow (by positivity) hN hα.le
  refine hM.trans ?_
  have Ht:=mul_le_mul_of_nonneg_left hPow hT.le
  have Hsqrt:=Real.sqrt_le_sqrt Ht
  refine le_of_eq ?_ |>.trans Hsqrt
  rw [Real.mul_rpow hd.le (by positivity),←Real.rpow_mul hA0.le,mul_left_comm,←Real.rpow_add hA0]
  have hh: -α+(2-α)/(1-α)*α=α/(1-α):=by field_simp [sub_ne_zero.mpr hα1.ne'];ring
  rw [hh,Real.sqrt_mul (Real.rpow_nonneg hd.le _)]
  congr 1
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hA0.le]
  unfold e
  ring

theorem shortStationary_main_modulus {α s t r:ℝ}(hα:0<α)(hα1:α<1)(hs:s<1/2)(ht:0<t)(hr:0<r)(γ:ℝ):
    ‖actualFractionalStationaryMain α s γ 0 0 t r‖=
      (α^actualKernelKappa α s/Real.sqrt (2*Real.pi*α*(1-α)))*
        t^(shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (actualStarFrequency α t r))^γ:=by
  let N:=actualStarFrequency α t r
  let k:=actualKernelKappa α s
  have hk:k=(1-s-α/2)/(1-α):=by
    unfold k actualKernelKappa
    rw [max_eq_right]
    apply (le_div_iff₀ (sub_pos.mpr hα1)).2
    nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr hs.le)]
  have hθ:shortTimeTheta α s=k-1/2:=by
    unfold shortTimeTheta
    rw [max_eq_left (by linarith:0≤1/2-s),hk]
    field_simp [sub_ne_zero.mpr hα1.ne'];ring
  have hN:0<N:=actualStarFrequency_pos hα ht hr
  have H:N^(1-s-α/2)=α^k*t^k*r^(-k):=by
    unfold N actualStarFrequency
    rw [←Real.rpow_mul (by positivity),show (1/(1-α))*(1-s-α/2)=k by rw [hk];ring,
      Real.div_rpow (by positivity) hr.le,Real.mul_rpow hα.le ht.le,Real.rpow_neg hr.le,div_eq_mul_inv]
  have hT:t^k/Real.sqrt t=t^(shortTimeTheta α s):=by rw [hθ,Real.sqrt_eq_rpow,Real.rpow_sub ht]
  unfold actualFractionalStationaryMain
  dsimp only
  rw [norm_mul,norm_div,Complex.norm_exp]
  have HE:(((-Real.pi/4+(1-α)*(t*N^α):ℝ):ℂ)*Complex.I).re=0:=by simp [Complex.mul_re]
  change Real.exp _ / ‖(Real.sqrt (2*Real.pi*α*(1-α)*t):ℂ)‖*‖((N^(1-s-α/2)/actualLogWeight γ 0 0 N:ℝ):ℂ)‖=_
  rw [HE,Real.exp_zero,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (div_nonneg (Real.rpow_nonneg hN.le _) (actualLogWeight_pos γ 0 0 N).le),
    Real.sqrt_mul (by positivity:0≤2*Real.pi*α*(1-α)),H]
  unfold actualLogWeight
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one]
  change 1/(Real.sqrt (2*Real.pi*α*(1-α))*Real.sqrt t)*(α^k*t^k*r^(-k)/(actualLogLevel 1 N)^γ)=_
  rw [show 1/(Real.sqrt (2*Real.pi*α*(1-α))*Real.sqrt t)*(α^k*t^k*r^(-k)/(actualLogLevel 1 N)^γ)=
    α^k/Real.sqrt (2*Real.pi*α*(1-α))*(t^k/Real.sqrt t)*r^(-k)/(actualLogLevel 1 N)^γ by ring,hT]

end
end R532
