module
public import R532.Gliding.ShortTimeAveragedKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortZeroKernel_lower {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ:ℝ):
    ∃c>0,∃r₀>0,∀r∈Ioo (0:ℝ) r₀,
      c*r^(s-1)/(actualLogLevel 1 (1/r))^γ≤‖actualFractionalKernel α s γ 0 0 0 r‖:=by
  let B:=Real.Gamma (1-s)*Real.sin (Real.pi*s/2)/Real.pi
  have hB:0<B:=by
    unfold B
    have H:0<Real.pi*s/2:=by positivity
    have H':Real.pi*s/2<Real.pi:=by nlinarith only [mul_lt_mul_of_pos_left hs1 Real.pi_pos,Real.pi_pos]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.sin_pos_of_pos_of_lt_pi H H')) Real.pi_pos
  have HH:=actual_kernel_zero_literal hα hα1 hs hs1 γ 0 0
  have H:∀ᶠ r in 𝓝[>] (0:ℝ),B/2<‖((r^(1-s)*actualLogWeight γ 0 0 (1/r):ℝ):ℂ)*actualFractionalKernel α s γ 0 0 0 r‖:=by
    have H:=continuous_norm.continuousAt.tendsto.comp HH
    have He:‖(B:ℂ)‖=B:=by rw [Complex.norm_real,Real.norm_of_nonneg hB.le]
    change Tendsto _ _ (𝓝 ‖(B:ℂ)‖) at H
    rw [He] at H
    exact (tendsto_order.mp H).1 (B/2) (by linarith)
  obtain ⟨r₀,hr₀,hR⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
  refine ⟨B/2,by positivity,r₀,hr₀,fun r hr=>?_⟩
  have H:=hR hr
  change B/2<‖((r^(1-s)*actualLogWeight γ 0 0 (1/r):ℝ):ℂ)*actualFractionalKernel α s γ 0 0 0 r‖ at H
  have hscl:0<r^(1-s)*actualLogWeight γ 0 0 (1/r):=mul_pos (Real.rpow_pos_of_pos hr.1 _) (actualLogWeight_pos γ 0 0 _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hscl.le,mul_comm] at H
  have H':B/2/(r^(1-s)*actualLogWeight γ 0 0 (1/r))≤‖actualFractionalKernel α s γ 0 0 0 r‖:=(div_lt_iff₀ hscl).mpr H |>.le
  refine le_trans ?_ H'
  unfold actualLogWeight
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,show s-1= -(1-s) by ring,Real.rpow_neg hr.1.le]
  ring_nf; exact le_rfl

theorem shortAverage_compare_small {α s γ:ℝ}(hα:0<α)(hs:0<s)(hs1:s<1)(C:ℝ)(hC:0<C)(c:ℝ)(hc:0<c):
    ∀ᶠ A:ℝ in atTop,∀r:ℝ,0<r → r≤A^(-(2:ℝ)) →
      C*A^(1-s)/(actualLogLevel 1 A)^γ≤c*r^(s-1)/(actualLogLevel 1 (1/r))^γ:=by
  let ε:=(1-s)/2
  have hε:0<ε:=by unfold ε;linarith
  obtain ⟨P,hP,hPot⟩:=actualLogWeight_potter γ 0 0 hε
  have hT:Tendsto (fun A:ℝ=>C*P*A^(-ε)) atTop (𝓝 0):=by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hε).const_mul (C*P)
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_order.mp hT).2 c hc] with A hA hSmall
  intro r hr hR
  have hA₀:0<A:=zero_lt_one.trans_le hA
  let N:=1/r
  have hN:0<N:=one_div_pos.mpr hr
  have hNA:A^2≤N:=by
    have H:=one_div_le_one_div_of_le hr hR
    rw [one_div,Real.rpow_neg hA₀.le,inv_inv,Real.rpow_two] at H
    simpa [N,one_div] using H
  have hAN:A≤N:=by nlinarith only [hNA,mul_nonneg hA₀.le (sub_nonneg.mpr hA)]
  have hN1:1≤N:=hA.trans hAN
  let W:=fun x=>(actualLogLevel 1 x)^γ
  have hW:∀x,0<W x:=fun x=>Real.rpow_pos_of_pos (actualLogLevel_pos 1 x) _
  have H:=hPot N A hN1 hA
  unfold actualLogWeight at H
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,max_eq_left (Real.rpow_le_rpow (by positivity) (by
    have h1:1≤N/A:=(one_le_div hA₀).mpr hAN
    have h2:A/N≤1:=(div_le_one hN).mpr hAN
    exact h2.trans h1) hε.le)] at H
  have hRat:W N/W A≤P*(N/A)^ε:=by simpa only [W,Real.rpow_zero,mul_one] using H
  have hNR:1/N=r:=by unfold N;field_simp
  have hRpow:r^(s-1)=N^(1-s):=by unfold N;rw [show s-1= -(1-s) by ring,Real.rpow_neg hr.le,one_div,Real.inv_rpow hr.le]
  have hAdiv:A/N≤1/A:=(div_le_div_of_nonneg_left hA₀.le (show 0<A^2 by positivity) hNA).trans_eq (by field_simp)
  have hScale:(A/N)^ε≤A^(-ε):=by
    refine (Real.rpow_le_rpow (by positivity) hAdiv hε.le).trans_eq ?_
    rw [one_div,Real.inv_rpow hA₀.le,Real.rpow_neg hA₀.le]
  rw [hRpow]
  change C*A^(1-s)/W A≤c*N^(1-s)/W N
  have hEq:C*A^(1-s)/W A=
    C*(W N/W A)*(A/N)^(1-s)*(N^(1-s)/W N):=by
    rw [Real.div_rpow hA₀.le hN.le]
    field_simp [(hW A).ne',(hW N).ne',(Real.rpow_pos_of_pos hN _).ne']
  rw [hEq,mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.rpow_nonneg hN.le _) (hW N).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat hC.le) (by positivity)).trans ?_
  have Hpow:(N/A)^ε*(A/N)^(1-s)=(A/N)^ε:=by
    rw [show N/A=(A/N)⁻¹ by field_simp,Real.inv_rpow (by positivity:(0:ℝ)≤A/N),←Real.rpow_neg (by positivity:(0:ℝ)≤A/N),
      ←Real.rpow_add (div_pos hA₀ hN)]
    congr 1;unfold ε;ring
  rw [mul_assoc C,mul_assoc P,Hpow,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left hScale (mul_nonneg hC.le hP.le)).trans hSmall.le

def shortAvgDiffKernel (α s γ A x:ℝ):ℂ:=shortAvgKernel α s γ A x-actualFractionalKernel α s γ 0 0 0 x

theorem shortAveraged_diff_lower {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hsH:1/2≤s):
    ∃c>0,∀ᶠ A:ℝ in atTop,∀r:ℝ,0<r → r≤A^(-(2:ℝ)) →
      c*A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ≤
      ‖shortAvgDiffKernel α s γ A r‖:=by
  obtain ⟨c,hc,r₀,hr₀,hZ⟩:=shortZeroKernel_lower hα hα1 hs hs1 γ
  obtain ⟨C,hC,hA⟩:=shortAvgKernel_bound hα hs hs1 γ
  have hθ:shortTimeTheta α s=0:=by unfold shortTimeTheta;rw [max_eq_right (by linarith:1/2-s≤0),zero_div]
  have hκ:actualKernelKappa α s=1-s:=by rw [shortTimeKernelKappa hα hα1,hθ,mul_zero,add_zero]
  have H:Tendsto (fun A:ℝ=>A^(-(2:ℝ))) atTop (𝓝 0):=tendsto_rpow_neg_atTop (by norm_num)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_order.mp H).2 r₀ hr₀,shortAverage_compare_small hα hs hs1 C hC (c/2) (by positivity)] with A hA1 hrA hCmp
  intro r hr hR
  have HZ:=hZ r ⟨hr,hR.trans_lt hrA⟩
  have HK:‖shortAvgKernel α s γ A r‖≤c/2*r^(s-1)/(actualLogLevel 1 (1/r))^γ:=(hA A hA1 r).trans (hCmp r hr hR)
  have H:=norm_sub_le (shortAvgKernel α s γ A r) (shortAvgDiffKernel α s γ A r)
  rw [show shortAvgKernel α s γ A r-shortAvgDiffKernel α s γ A r=actualFractionalKernel α s γ 0 0 0 r by unfold shortAvgDiffKernel;ring] at H
  rw [hθ,mul_zero,Real.rpow_zero,mul_one,hκ,show -(1-s)=s-1 by ring]
  have HZ':2*(c/2*r^(s-1)/(actualLogLevel 1 (1/r))^γ)≤‖actualFractionalKernel α s γ 0 0 0 r‖:=(le_of_eq (by ring)).trans HZ
  linarith only [HZ',HK,H]

end
end R532
