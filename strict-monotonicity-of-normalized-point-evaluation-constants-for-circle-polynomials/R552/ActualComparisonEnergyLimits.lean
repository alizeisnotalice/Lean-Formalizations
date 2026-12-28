module
public import R552.ActualComparisonPathDerivative
public import R552.ActualComparisonChannelRootLimit
public import R552.ActualRootPotentialReduction
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualComparisonU_real_zero {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    actualComparisonU (t:ℂ)=0 := by
  let w := periodicExp (t:ℂ)
  have hw := periodicExp_real_unit t
  have hN : Complex.normSq w=1 := by rw [Complex.normSq_eq_norm_sq,hw]; norm_num
  have hN' := hN
  rw [Complex.normSq_apply] at hN'
  unfold actualComparisonU
  change ((1+w)/(1-w)).re=0
  rw [Complex.div_re]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub]
  rw [←add_div]
  have he : (1+w.re)*(1-w.re)+w.im*(-w.im)=0 := by nlinarith
  rw [he,zero_div]

theorem actualComparisonEnergy_at_zero {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (j : Fin (n+2)) (hj : 1≤j.val) (hj' : j.val≤n) :
    Tendsto (actualComparisonEnergyPath n hn p j.val) (𝓝[>] 0)
      (𝓝 (toothSlope n p*actualBoundaryPotential n p (toothNode n p j))) := by
  let t := toothNode n p j
  have ht : 0<t := by
    have H := (toothNode n p).strictMono (show (0:Fin (n+2))<j by exact hj)
    rwa [actual_toothNode_zero] at H
  have hT : t<2*Real.pi := by
    have H := (toothNode n p).strictMono (show j<Fin.last (n+1) by change j.val<n+1; omega)
    rwa [actual_toothNode_last] at H
  have hL := actualComparisonChannel_root_at_zero hn p j hj hj'
  have hwithin : Tendsto (actualComparisonChannel n hn p j.val) (𝓝[>] 0) (𝓝[upperHalfPlane] (t:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hL,by filter_upwards [self_mem_nhdsWithin] with eta he; exact actualComparisonChannel_upper hn p hj hj' he⟩
  have hS := ((Complex.continuous_re.continuousAt.tendsto).comp (actualAngularLogPotential_boundary_limit (n:=n) p ht hT)).comp hwithin
  have hU : ContinuousAt actualComparisonU (t:ℂ) :=
    Complex.continuous_re.continuousAt.comp (((periodicExp_derivative (t:ℂ)).continuousAt.const_add 1).div
      ((periodicExp_derivative (t:ℂ)).continuousAt.const_sub 1)
      (sub_ne_zero.mpr (periodicExp_real_ne_one ht hT).symm))
  have hU' := hU.tendsto.comp hL
  rw [actualComparisonU_real_zero ht hT] at hU'
  have H := (hS.const_mul (toothSlope n p)).add (hU'.div_const 2)
  have H' : Tendsto (actualComparisonEnergyPath n hn p j.val) (𝓝[>] 0) (𝓝 (toothSlope n p*actualBoundaryPotential n p t+0/2)) := H
  simpa only [t,zero_div,add_zero] using H'

theorem actualComparisonEnergy_atTop {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ}
    (hj : 1≤j) (hj' : j≤n) :
    Tendsto (actualComparisonEnergyPath n hn p j) atTop (𝓝 (1/2:ℝ)) := by
  have hY := actualComparisonChannel_atTop hn p hj hj'
  have hX : Tendsto (fun eta=>periodicExp (actualComparisonChannel n hn p j eta)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hY)
    apply H.congr'
    filter_upwards with eta
    rw [periodicExp,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub]
    rfl
  have hS0 : actualDiskLogPotential n p 0=0 := by simp [actualDiskLogPotential]
  have hS := (actualDiskLogPotential_deriv (n:=n) p (show ‖(0:ℂ)‖<1 by norm_num)).continuousAt.tendsto.comp hX
  rw [hS0] at hS
  have hS' := Complex.continuous_re.continuousAt.tendsto.comp hS
  have h1 : Tendsto (fun _ : ℝ=>(1:ℂ)) atTop (𝓝 (1:ℂ)) := tendsto_const_nhds
  have hU := (h1.add hX).div (h1.sub hX) (show (1:ℂ)-0≠0 by norm_num)
  have hU' := Complex.continuous_re.continuousAt.tendsto.comp hU
  have H := (hS'.const_mul (toothSlope n p)).add (hU'.div_const 2)
  convert H using 1
  · rfl
  · norm_num

end R552
