module
public import R532.Gliding.ShortTimeFiniteUpper
public import R532.ActualFractionalUniformTime

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual simultaneous small-time ratio: only the natural stationary scale
must be sufficiently large, with no uniform positive lower bound on t. -/
theorem short_stationary_ratio_uniform_scale {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (γ κ τ:ℝ):
    ∀e>0,∃A:ℝ,1≤A∧∀t:ℝ,0<t→t≤1→∀r:ℝ,0<r→A≤actualStarScale α t r→
      ‖actualFractionalKernel α s γ κ τ t r/
        actualFractionalStationaryMain α s γ κ τ t r-1‖<e:=by
  let B:ℂ:=(Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant
  have hB:B≠0:=by
    apply mul_ne_zero
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    · unfold actualFresnelConstant
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Complex.exp_ne_zero _)
  have hB0:0<‖B‖:=norm_pos_iff.mpr hB
  intro e he
  obtain ⟨A,hA,hU⟩:=actualFractional_normalized_uniform hα hα1 hs hs1 γ κ τ (e*‖B‖) (mul_pos he hB0)
  refine ⟨A,hA,fun t ht ht1 r hr0 hL=>?_⟩
  let N:=actualStarFrequency α t r
  let L:=actualStarScale α t r
  let lam:=t*N^α
  have hL1:1≤L:=hA.trans hL
  have hL0:0<L:=zero_lt_one.trans_le hL1
  have hN0:0<N:=actualStarFrequency_pos hα ht hr0
  have hN:L≤N:=by
    change L≤actualStarFrequency α t r
    rw [←actualStarNfromL_scale hα ht hr0]
    exact actualStarNfromL_ge_L hα hα1 ht ht1 hL1
  have hN1:1≤N:=hL1.trans hN
  have hLam:0<lam:=mul_pos ht (Real.rpow_pos_of_pos hN0 _)
  have hLL:L^2=lam:=Real.sq_sqrt hLam.le
  have hX:r*N=α*lam:=actualStarFrequency_phase hα hα1 ht hr0
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  have E:=actualFractionalPhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hC hN1 hLam γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN1 y (zero_lt_one.trans_le hy)).2 hy)
  have hQ:=hU L hL N hN
  rw [hLL,←E,dist_eq_norm] at hQ
  have hEq:actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r=
      actualFractionalDephase α L*((L:ℂ)*(((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*
        (2*(Real.pi:ℂ))*actualFractionalKernel α s γ κ τ t r)):=by
    unfold actualFractionalStationaryNormalizer
    change actualFractionalDephase α L*((L:ℂ)*((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*(2*(Real.pi:ℂ)))*
       actualFractionalKernel α s γ κ τ t r=_
    ring
  have hq':‖actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r-B‖<e*‖B‖:=by
    rw [hEq]
    exact hQ
  have hCross:=actualFractionalStationaryMain_normalized (s:=s) hα hα1 ht hr0 γ κ τ
  change actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalStationaryMain α s γ κ τ t r=B at hCross
  have hA0:actualFractionalStationaryNormalizer α s γ κ τ t r≠0:=by
    intro he
    rw [he,zero_mul] at hCross
    exact hB hCross.symm
  have hM0:actualFractionalStationaryMain α s γ κ τ t r≠0:=by
    intro he
    rw [he,mul_zero] at hCross
    exact hB hCross.symm
  have hRatio:actualFractionalKernel α s γ κ τ t r/actualFractionalStationaryMain α s γ κ τ t r-1=
    (actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r-B)/B:=by
    rw [←hCross]
    field_simp [hA0,hM0] <;> ring
  rw [hRatio,norm_div]
  exact (div_lt_iff₀ hB0).2 hq'


end
end R532
