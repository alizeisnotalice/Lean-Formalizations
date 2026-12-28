module
public import R552.ActualSmallMiddleEnergy
public import R552.ActualSmallMiddleD3Budget
public import R552.ActualSmallLowerGData
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def smallMiddleJ (n:ℕ) (hn:0<n) (p:StrictExponent) (x:ℝ) :=
  smallAnglePrimitive (smallMiddleθ n p) (smallMiddleZ n hn p x).im

theorem smallMiddleU_zero_limit {n:ℕ} (hn:2≤n) (p:StrictExponent) :
    Tendsto (smallMiddleU n (by omega) p) (𝓝[>] 0) (𝓝 0) := by
  let hN:0<n := by omega
  let j:=actual_middle_node n
  let t:=toothNode n p j
  have hJ:=actualComparisonMiddle_index hN
  have ht : 0<t := by
    have H := (toothNode n p).strictMono (show (0:Fin (n+2))<j by exact hJ.1)
    rwa [actual_toothNode_zero] at H
  have hT : t<2*Real.pi := by
    have H := (toothNode n p).strictMono (show j<Fin.last (n+1) by change j.val<n+1; omega)
    rwa [actual_toothNode_last] at H
  have hL:=actualComparisonChannel_root_at_zero hN p j hJ.1 hJ.2
  have hU:ContinuousAt actualComparisonU (t:ℂ) :=
    Complex.continuous_re.continuousAt.comp (((periodicExp_derivative (t:ℂ)).continuousAt.const_add 1).div
      ((periodicExp_derivative (t:ℂ)).continuousAt.const_sub 1)
      (sub_ne_zero.mpr (periodicExp_real_ne_one ht hT).symm))
  have H:=hU.tendsto.comp hL
  rw [actualComparisonU_real_zero ht hT] at H
  exact H

theorem smallMiddleU_atTop_limit {n:ℕ} (hn:2≤n) (p:StrictExponent) :
    Tendsto (smallMiddleU n (by omega) p) atTop (𝓝 1) := by
  have hN:0<n := by omega
  have hJ:=actualComparisonMiddle_index hN
  have hY:=actualComparisonChannel_atTop hN p hJ.1 hJ.2
  have hX : Tendsto (fun eta=>periodicExp (smallMiddleZ n hN p eta)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hY)
    apply H.congr'
    filter_upwards with x
    rw [actual_periodicExp_norm]
    rfl
  have h1:Tendsto (fun _ : ℝ=>(1:ℂ)) atTop (𝓝 (1:ℂ)) := tendsto_const_nhds
  have hU := (h1.add hX).div (h1.sub hX) (show (1:ℂ)-0≠0 by norm_num)
  have H:=Complex.continuous_re.continuousAt.tendsto.comp hU
  convert H using 1
  · funext x; rfl
  · norm_num

theorem smallMiddleJ_zero_limit {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    Tendsto (smallMiddleJ n (by omega) p) (𝓝[>] 0) (𝓝 0) := by
  have hN:0<n := by omega
  have hJ:=actualComparisonMiddle_index hN
  have hZ:=actualComparisonChannel_root_at_zero hN p (actual_middle_node n) hJ.1 hJ.2
  have hY:=Complex.continuous_im.continuousAt.tendsto.comp hZ
  have hθ:=smallMiddleθ_nonnegative hn p hp
  have hθ':=smallMiddleθ_small hn p hp
  have hP := (smallAnglePrimitive_deriv hθ hθ' 0).continuousAt.tendsto
  rw [smallAnglePrimitive_zero] at hP
  have hY' : Tendsto (fun x=>(smallMiddleZ n hN p x).im) (𝓝[>] 0) (𝓝 0) := by convert hY using 1 <;> simp [smallMiddleZ,Function.comp_def]
  exact hP.comp hY'

theorem smallMiddleJ_deriv {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) {x:ℝ} (hx:0<x) :
    HasDerivAt (smallMiddleJ n (by omega) p)
      ((actualChannelVelocity n (by omega) p (actual_middle_node n).val x).re/
        (Real.cosh (smallMiddleZ n (by omega) p x).im+Real.cos (smallMiddleθ n p))) x := by
  have hθ:=smallMiddleθ_nonnegative hn p hp
  have hθ':=smallMiddleθ_small hn p hp
  have H:=(smallAnglePrimitive_deriv hθ hθ' (smallMiddleZ n (by omega) p x).im).comp x (smallMiddleY_deriv hn p hx)
  convert H using 1
  · rfl
  · ring

theorem smallMiddleJ_upper {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) {x:ℝ} (hx:0<x) :
    smallMiddleJ n (by omega) p x≤angleFactor (smallMiddleθ n p) := by
  have hj:=actualComparisonMiddle_index (by omega : 0<n)
  exact (smallAnglePrimitive_range (smallMiddleθ_nonnegative hn p hp) (smallMiddleθ_small hn p hp)
    (actualComparisonChannel_upper (by omega) p hj.1 hj.2 hx).le).2
end R552
