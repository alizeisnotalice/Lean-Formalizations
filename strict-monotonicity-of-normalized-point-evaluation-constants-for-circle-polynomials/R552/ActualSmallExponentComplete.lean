module
public import R552.ActualSmallRDeficit
public import R552.ActualSmallMiddleEndpointLimits
public import R552.ActualSmallFiniteLowerBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_middle_small_p_strict {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    actualBoundaryPotential n p (toothNode n p (actual_middle_node n))<1/(2*toothSlope n p) := by
  let hN:0<n := by omega
  let j:=actual_middle_node n
  let E:=actualComparisonEnergyPath n hN p j.val
  let R:=uniformHeightR (p:ℝ)
  let U:=smallMiddleU n hN p
  let g:=smallMiddleLowerG n
  let J:=smallMiddleJ n hN p
  let L:=smallFiniteExpL (smallMiddleN n) (smallMiddleLowerA n) (smallMiddleLowerB n) g
  let B:=smallMiddleB n p
  let A:=B*Real.sqrt (1+B^2)
  let θ:=smallMiddleθ n p
  let M:=angleFactor θ
  let E₀:=toothSlope n p*actualBoundaryPotential n p (toothNode n p j)
  let LC:=smallMiddleLowerBudget n
  have hp0:0<(p:ℝ) := by linarith [p.2]
  have hB:0≤B := smallMiddleB_nonnegative hn p hp
  have hA:0≤A := by unfold A; positivity
  have hj:=actualComparisonMiddle_index hN
  have hDiff (x:ℝ) (hx:0<x) : DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ R x ∧ DifferentiableAt ℝ U x ∧
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ J x ∧ DifferentiableAt ℝ L x :=
    ⟨(actualComparisonEnergyPath_derivative hN p hj.1 hj.2 hx).differentiableAt,
      uniformHeightR_differentiable hp0 hx,(smallMiddleU_deriv hn p hx).differentiableAt,
      smallMiddleLowerG_diff n x,(smallMiddleJ_deriv hn p hp hx).differentiableAt,
      (smallFiniteExpL_deriv (smallMiddleLowerG_diff n x) _ _ _).differentiableAt⟩
  have hEd (x:ℝ) (hx:0<x) : (1+B)*(1-R x)*deriv U x-A*deriv J x≤2*deriv E x := by
    have H:=smallMiddleE_deriv_inequality hn p hp hx
    have hW:=smallMiddleW_norm_bound hn p hp (smallMiddleθ_small hn p hp) hx
    have HU:deriv U x=(smallMiddleW n hN p x).re := (smallMiddleU_deriv hn p hx).deriv
    have HJ:deriv J x=(actualChannelVelocity n hN p j.val x).re/
      (Real.cosh (smallMiddleZ n hN p x).im+Real.cos θ) := (smallMiddleJ_deriv hn p hp hx).deriv
    have hW':B*‖smallMiddleW n hN p x‖≤A*deriv J x := by
      rw [HJ]
      unfold A
      convert mul_le_mul_of_nonneg_left hW hB using 1 <;> ring
    rw [HU]
    change (1+B)*(1-R x)*(smallMiddleW n hN p x).re-B*‖smallMiddleW n hN p x‖≤2*deriv E x at H
    linarith
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 E₀) := actualComparisonEnergy_at_zero hN p j hj.1 hj.2
  have hEtop : Tendsto E atTop (𝓝 (1/2:ℝ)) := actualComparisonEnergy_atTop hN p hj.1 hj.2
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (smallMiddleLowerG n) (𝓝[>] 0) (𝓝 (smallMiddleLowerG n 0)) := (smallMiddleLowerG_diff n 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [smallMiddleLowerG_zero] at H
    exact H
  have hV0 : Tendsto (fun x=>(1-R x)*(U x-g x)) (𝓝[>] 0) (𝓝 0) := by
    have H:=((uniformHeightR_limit_at_zero p.2).const_sub 1).mul ((smallMiddleU_zero_limit hn p).sub hg0)
    convert H using 1 <;> simp [Pi.sub_apply]
  have hVtop : Tendsto (fun x=>(1-R x)*(U x-g x)) atTop (𝓝 0) := by
    have H:=((uniformHeightR_limit_atTop p.2).const_sub 1).mul ((smallMiddleU_atTop_limit hn p).sub (smallMiddleLowerG_atTop n))
    convert H using 1 <;> simp [Pi.sub_apply]
  have hL0 : Tendsto L (𝓝[>] 0) (𝓝 (-LC)) :=
    smallFiniteExpL_atZero (smallMiddleLowerG_diff n 0).continuousAt (smallMiddleLowerG_zero n) _ _ _
  have hLtop:Tendsto L atTop (𝓝 0) := smallFiniteExpL_atTop (smallMiddleLowerG_atTop n) _ _ _
  have H:=smallFiniteEnergyReceiver E R U g J L B A M E₀ (1/2) (-LC) hB hA hDiff hEd
    (fun x hx=>smallMiddleLowerG_le_U hn p hp hx)
    (fun x hx=>uniformHeightR_deriv_nonnegative hp0 hx)
    (fun x hx=>smallFiniteExpL_physical_le p.2 hx (smallMiddleN n))
    hE0 hEtop hV0 hVtop (smallMiddleJ_zero_limit hn p hp)
    (fun x hx=>smallMiddleJ_upper hn p hp hx) hL0 hLtop
  have hStrict := smallMiddleLowerBudget_strict hn p hp
  change A/(1+B)*M<LC at hStrict
  have hD:0<1+B := by linarith
  have hStrict':A*M<(1+B)*LC := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hD] at hStrict
    linarith
  have hFinal:2*E₀<1 := by linarith
  apply (lt_div_iff₀ (by positivity [toothSlope_pos n p] : 0<2*toothSlope n p)).mpr
  unfold E₀ at hFinal
  nlinarith

theorem actual_small_exponent_log_derivative_pos {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    0<deriv (fun q=>Real.log (denominator (n:ℝ) (circleMinimum n) q)) p := by
  have h:=actual_rootPotential_log_derivative_lower (by omega : 0<n) p
  exact (mul_pos (by exact_mod_cast (show 0<n by omega)) (sub_pos.mpr (actual_middle_small_p_strict hn p hp))).trans_le h

end R552
