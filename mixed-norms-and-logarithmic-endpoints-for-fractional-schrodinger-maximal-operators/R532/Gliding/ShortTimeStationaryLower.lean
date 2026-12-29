module
public import R532.Gliding.ShortTimeStationaryGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortStationary_log_compare {α t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(ht1:t≤1)(hr:0<r)(hr1:r≤1):
    actualLogLevel 1 (actualStarFrequency α t r)≤
      actualLogLevelPowerConst 1 (1/(1-α)) 0*actualLogLevel 1 (1/r):=by
  let N:=actualStarFrequency α t r
  let p:=1/(1-α)
  have hp:1≤p:=(le_div_iff₀ (sub_pos.mpr hα1)).mpr (by linarith)
  have hN:=actualStarFrequency_pos hα ht hr
  have hR:1≤1/r:=(one_le_div hr).mpr hr1
  have hLog:=actualLogLevel_pos 1 (1/r)
  have hpC:=actualLogLevelPowerConst_ge_one (C:=1) le_rfl hp 0
  have H:N≤(1/r)^p:=by
    unfold N actualStarFrequency p
    apply Real.rpow_le_rpow (by positivity) _ (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le))
    apply div_le_div_of_nonneg_right _ hr.le
    exact (mul_le_mul_of_nonneg_left ht1 hα.le).trans (by linarith)
  rcases le_total (1/r) N with h|h
  · exact actualLogLevel_power_compare (C:=1) le_rfl hp hR h (by simpa only [one_mul] using H) 0
  · exact ((actualLogLevel_monotoneOn 1) (show N∈Ici (0:ℝ) from hN.le) (show 1/r∈Ici (0:ℝ) from (one_div_pos.mpr hr).le) h).trans (le_mul_of_one_le_left hLog.le hpC)

theorem shortStationary_positive_lower {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1/2)(hγ:0≤γ):
    ∃c>0,∀ᶠ A:ℝ in atTop,∀r:ℝ,0<r → r≤A^(-(2:ℝ)) →
      c*A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ≤
      ‖actualFractionalKernel α s γ 0 0 (A^(-α)) r‖:=by
  obtain ⟨M,hM,hRatio⟩:=short_stationary_ratio_uniform_scale hα hα1 hs hs1.le γ 0 0 (1/2) (by norm_num)
  let c:=α^actualKernelKappa α s/Real.sqrt (2*Real.pi*α*(1-α))
  let D:=actualLogLevelPowerConst 1 (1/(1-α)) 0
  have hp:1≤1/(1-α):=(le_div_iff₀ (sub_pos.mpr hα1)).mpr (by linarith)
  have hD:0<D:=zero_lt_one.trans_le (actualLogLevelPowerConst_ge_one (C:=1) le_rfl hp 0)
  have hc:0<c:=by unfold c;positivity
  refine ⟨c/(2*D^γ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),shortStationary_near_scale hα hα1 M] with A hA hS
  intro r hr hR
  have hA0:0<A:=zero_lt_one.trans_le hA
  have hr1:r≤1:=hR.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num))
  let t:=A^(-α)
  let V:=actualFractionalKernel α s γ 0 0 t r
  let W:=actualFractionalStationaryMain α s γ 0 0 t r
  let N:=actualStarFrequency α t r
  have ht:0<t:=Real.rpow_pos_of_pos hA0 _
  have ht1:t≤1:=Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  have HW:‖W‖=c*t^(shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 N)^γ:=
    shortStationary_main_modulus hα hα1 hs1 ht hr γ
  have hW:0<‖W‖:=by rw [HW];exact div_pos (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht _)) (Real.rpow_pos_of_pos hr _)) (Real.rpow_pos_of_pos (actualLogLevel_pos 1 N) _)
  have H:=hRatio t ht ht1 r hr (hS r hr hR)
  change ‖V/W-1‖<1/2 at H
  have H1:1≤‖V/W-1‖+‖V/W‖:=by
    have HH:=norm_sub_le (V/W-1) (V/W)
    rw [show V/W-1-V/W= -(1:ℂ) by ring,norm_neg,norm_one] at HH
    exact HH
  have H2:‖W‖/2≤‖V‖:=by
    rw [norm_div] at H1
    have H3:1/2≤‖V‖/‖W‖:=by linarith
    linarith only [(le_div_iff₀ hW).mp H3]
  have hLog:=shortStationary_log_compare hα hα1 ht ht1 hr hr1
  have hLogP:(actualLogLevel 1 N)^γ≤D^γ*(actualLogLevel 1 (1/r))^γ:=
    (Real.rpow_le_rpow (actualLogLevel_pos 1 N).le hLog hγ).trans_eq
      (Real.mul_rpow hD.le (actualLogLevel_pos 1 (1/r)).le)
  rw [HW] at H2
  refine le_trans ?_ H2
  have hEq:t^(shortTimeTheta α s)=A^(-α*shortTimeTheta α s):=by unfold t;rw [←Real.rpow_mul hA0.le]
  rw [←hEq]
  calc
    _=(c*t^(shortTimeTheta α s)*r^(-actualKernelKappa α s))/(D^γ*(actualLogLevel 1 (1/r))^γ)/2:=by ring
    _≤_:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (actualLogLevel_pos 1 N) _) hLogP) (by norm_num)

theorem shortStationary_diff_lower {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1/2)(hγ:0≤γ):
    ∃c>0,∀ᶠ A:ℝ in atTop,∀r:ℝ,0<r → r≤A^(-(2:ℝ)) →
      c*A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ≤
      ‖actualFractionalKernel α s γ 0 0 (A^(-α)) r-actualFractionalKernel α s γ 0 0 0 r‖:=by
  obtain ⟨c,hc,hLower⟩:=shortStationary_positive_lower hα hα1 hs hs1 hγ
  obtain ⟨C,hC,hUpper⟩:=shortKernel_near_time hα hα1 hs (by linarith) γ
  let θ:=shortTimeTheta α s
  have hθ:0<θ:=by unfold θ shortTimeTheta;rw [max_eq_left (by linarith:0≤1/2-s)];positivity
  have hE:0<α*θ:=mul_pos hα hθ
  have H:Tendsto (fun A:ℝ=>C*A^(-α*θ)) atTop (𝓝 0):=by
    have HH:0<α*θ:=hE
    simpa only [mul_zero,neg_mul] using (tendsto_rpow_neg_atTop HH).const_mul C
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hLower,eventually_ge_atTop (1:ℝ), (tendsto_order.mp H).2 (c/2) (by positivity)] with A hL hA hCsmall
  intro r hr hR
  have hA0:0<A:=zero_lt_one.trans_le hA
  have hr1:r≤1:=hR.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num))
  have hrpow:r^(α*θ)≤A^(-2*(α*θ)):=
    (Real.rpow_le_rpow hr.le hR hE.le).trans_eq (by rw [←Real.rpow_mul hA0.le])
  have HR:(A*r)^(α*θ)≤A^(-α*θ):=by
    rw [Real.mul_rpow hA0.le hr.le]
    refine (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hA0.le _)).trans_eq ?_
    rw [←Real.rpow_add hA0]
    congr 1;ring
  let B:=A^(-α*θ)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ
  have hB:0<B:=div_pos (mul_pos (Real.rpow_pos_of_pos hA0 _) (Real.rpow_pos_of_pos hr _)) (Real.rpow_pos_of_pos (actualLogLevel_pos 1 _) _)
  have hZero:‖actualFractionalKernel α s γ 0 0 0 r‖≤C*r^(s-1)/(actualLogLevel 1 (1/r))^γ:=by
    have H:=hUpper 0 (by norm_num) r (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr])
    rw [abs_of_pos hr,abs_zero,zero_mul,show max (1/2-s) 0/(1-α)=θ from rfl,Real.zero_rpow hθ.ne',max_eq_left zero_le_one,mul_one] at H
    unfold actualLogWeight at H
    simpa only [Real.rpow_zero,mul_one] using H
  have hZ:‖actualFractionalKernel α s γ 0 0 0 r‖≤c/2*B:=by
    refine hZero.trans ?_
    have hPow:r^(s-1)/(actualLogLevel 1 (1/r))^γ=B*(A*r)^(α*θ):=by
      unfold B
      rw [Real.mul_rpow hA0.le hr.le,shortTimeKernelKappa hα hα1]
      change _=A^(-α*θ)*r^(-(1-s+α*θ))/(actualLogLevel 1 (1/r))^γ*(A^(α*θ)*r^(α*θ))
      rw [div_mul_eq_mul_div,mul_mul_mul_comm,←Real.rpow_add hA0,show -α*θ+α*θ=0 by ring,Real.rpow_zero,one_mul,
        ←Real.rpow_add hr]
      congr 1;congr 1;ring
    rw [mul_div_assoc,hPow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left HR (by positivity : 0≤C*B)).trans
      (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right hCsmall.le hB.le)
  have hV:=hL r hr hR
  rw [mul_assoc,mul_div_assoc] at hV
  change c*B≤‖actualFractionalKernel α s γ 0 0 (A^(-α)) r‖ at hV
  have H:=norm_sub_le (actualFractionalKernel α s γ 0 0 (A^(-α)) r-actualFractionalKernel α s γ 0 0 0 r) (-actualFractionalKernel α s γ 0 0 0 r)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at H
  rw [mul_assoc,mul_div_assoc]
  change c/2*B≤_
  linarith only [hV,hZ,H]

end
end R532
