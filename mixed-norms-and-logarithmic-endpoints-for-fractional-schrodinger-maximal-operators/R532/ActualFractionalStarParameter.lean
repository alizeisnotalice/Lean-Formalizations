module
public import R532.ActualFractionalPhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualStarFrequency (α t r:ℝ):ℝ:=(α*t/r)^(1/(1-α))
def actualStarScale (α t r:ℝ):ℝ:=Real.sqrt (t*(actualStarFrequency α t r)^α)

def actualStarNfromL (α t L:ℝ):ℝ:=(L^2/t)^(1/α)

theorem actualStarNfromL_one {α t L:ℝ}(hα:0<α)(ht:0<t)(ht1:t≤1)(hL:1≤L):
    1≤actualStarNfromL α t L:=by
  unfold actualStarNfromL
  apply Real.one_le_rpow _ (one_div_nonneg.mpr hα.le)
  apply (le_div_iff₀ ht).2
  nlinarith only [hL,ht1,sq_nonneg (L-1)]

theorem actualStarNfromL_atTop {α t:ℝ}(hα:0<α)(ht:0<t):
    Tendsto (actualStarNfromL α t) atTop atTop:=by
  unfold actualStarNfromL
  exact (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
    ((tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).atTop_div_const ht)

theorem actualStarNfromL_phase {α t L:ℝ}(hα:0<α)(ht:0<t)(hL:0<L):
    L^2=t*(actualStarNfromL α t L)^α:=by
  unfold actualStarNfromL
  rw [←Real.rpow_mul (div_nonneg (sq_nonneg _) ht.le),one_div,mul_comm (α⁻¹),
    mul_inv_cancel₀ hα.ne',Real.rpow_one]
  field_simp

theorem actualStarFrequency_pos {α t r:ℝ}(hα:0<α)(ht:0<t)(hr:0<r):
    0<actualStarFrequency α t r:=Real.rpow_pos_of_pos (div_pos (mul_pos hα ht) hr) _

theorem actualStarFrequency_atTop {α t:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t):
    Tendsto (actualStarFrequency α t) (𝓝[>] 0) atTop:=by
  unfold actualStarFrequency
  have H:Tendsto (fun r:ℝ=>α*t/r) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hα ht)
  exact (tendsto_rpow_atTop (one_div_pos.mpr (sub_pos.mpr hα1))).comp H

theorem actualStarScale_atTop {α t:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t):
    Tendsto (actualStarScale α t) (𝓝[>] 0) atTop:=by
  unfold actualStarScale
  exact Real.tendsto_sqrt_atTop.comp (((tendsto_rpow_atTop hα).comp (actualStarFrequency_atTop hα hα1 ht)).const_mul_atTop ht)

theorem actualStarFrequency_phase {α t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    r*actualStarFrequency α t r=α*(t*(actualStarFrequency α t r)^α):=by
  let N:=actualStarFrequency α t r
  have hN:0<N:=actualStarFrequency_pos hα ht hr
  have H:N^(1-α)=α*t/r:=by
    unfold N actualStarFrequency
    rw [←Real.rpow_mul (div_nonneg (mul_nonneg hα.le ht.le) hr.le),one_div,
      mul_comm ((1-α)⁻¹),mul_inv_cancel₀ (sub_pos.mpr hα1).ne',Real.rpow_one]
  rw [←actualFractionalScale_ratio hN] at H
  change r*N=α*(t*N^α)
  field_simp [(Real.rpow_pos_of_pos hN α).ne',hr.ne'] at H ⊢
  nlinarith only [H]

theorem actualStarNfromL_scale {α t r:ℝ}(hα:0<α)(ht:0<t)(hr:0<r):
    actualStarNfromL α t (actualStarScale α t r)=actualStarFrequency α t r:=by
  let N:=actualStarFrequency α t r
  have hN:0<N:=actualStarFrequency_pos hα ht hr
  change (Real.sqrt (t*N^α)^2/t)^(1/α)=N
  rw [Real.sq_sqrt (mul_nonneg ht.le (Real.rpow_nonneg hN.le _)),mul_div_cancel_left₀ _ ht.ne',
    ←Real.rpow_mul hN.le,one_div,mul_inv_cancel₀ hα.ne',Real.rpow_one]

theorem actualFractionalPhysical_parameter_limit {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(ht1:t≤1)(γ κ τ:ℝ):
    let N:=actualStarNfromL α t
    let x:=fun L=>α*L^2/N L
    Tendsto (fun L:ℝ=>actualFractionalDephase α L*((L:ℂ)*
      (((N L)^(s-1)*actualLogWeight γ κ τ (N L):ℝ):ℂ)*(2*(Real.pi:ℂ))*
        actualFractionalKernel α s γ κ τ t (x L))) atTop
      (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  let N:=actualStarNfromL α t
  let x:=fun L=>α*L^2/N L
  have hN:∀L≥1,1≤N L:=fun L hL=>actualStarNfromL_one hα ht ht1 hL
  have H:=actual_fractional_full_stationary hα hα1 hs hs1 γ κ τ N hN (actualStarNfromL_atTop hα ht)
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hN0:0<N L:=zero_lt_one.trans_le (hN L hL)
  have hX:x L*N L=α*L^2:=by dsimp[x];field_simp
  have hLam:L^2=t*(N L)^α:=actualStarNfromL_phase hα ht hL0
  have E:=actualFractionalPhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hC (hN L hL) (sq_pos_of_pos hL0) γ κ τ t (x L) hLam hX
    (fun y hy=>(hEnv (N L) (hN L hL) y (zero_lt_one.trans_le hy)).2 hy)
  rw [←E]
  change actualFractionalDephase α L*((L:ℂ)*((((N L)^(s-1)*actualLogWeight γ κ τ (N L):ℝ):ℂ)*
    (2*(Real.pi:ℂ))*actualFractionalKernel α s γ κ τ t (x L)))=_
  ring

/-- Actual physical, all-frequency, nonzero-time stationary coefficient
at the original N_* scale, every fixed t in (0,1], 0<s≤1/2. -/
theorem actual_fractional_physical_stationary {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(ht1:t≤1)(γ κ τ:ℝ):
    Tendsto (fun r:ℝ=>actualFractionalDephase α (actualStarScale α t r)*
      ((actualStarScale α t r:ℂ)*(((actualStarFrequency α t r)^(s-1)*
        actualLogWeight γ κ τ (actualStarFrequency α t r):ℝ):ℂ)*(2*(Real.pi:ℂ))*
        actualFractionalKernel α s γ κ τ t r))
      (𝓝[>] 0) (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  have H:=actualFractionalPhysical_parameter_limit hα hα1 hs hs1 ht ht1 γ κ τ
  dsimp only at H
  apply (H.comp (actualStarScale_atTop hα hα1 ht)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0:0<r:=hr
  have hN:=actualStarNfromL_scale hα ht hr0
  have hN0:=actualStarFrequency_pos hα ht hr0
  have hX:α*(actualStarScale α t r)^2/actualStarFrequency α t r=r:=by
    rw [actualStarScale,Real.sq_sqrt (mul_nonneg ht.le (Real.rpow_nonneg hN0.le α))]
    exact (div_eq_iff hN0.ne').2 (actualStarFrequency_phase hα hα1 ht hr0).symm
  dsimp only [Function.comp_def]
  rw [hN,hX]

end
end R532
