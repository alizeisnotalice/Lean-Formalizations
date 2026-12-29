module
public import R532.ActualFractionalVaryingLocal
public import R532.ActualBesselVaryingEnvelope
public import R532.ActualFractionalFullLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFullFracLow_continuous:Continuous actualFullFracLow:=by
  unfold actualFullFracLow
  exact continuous_id.mul (continuous_const.sub ((Real.continuous_const_rpow (by norm_num : (3/4:ℝ)≠0)).comp (continuous_const.sub continuous_id)))

theorem actualFullFracHigh_continuous:Continuous actualFullFracHigh:=by
  unfold actualFullFracHigh
  exact continuous_id.mul (continuous_const.sub ((Real.continuous_const_rpow (by norm_num : (5/4:ℝ)≠0)).comp (continuous_id.sub continuous_const)))

theorem actualFractional_low_varying_limit
    {a b slo shi ε h C D δ:ℝ}(ha:0<a)(hb:b<1)(hslo:0<slo)(hε:0<ε)(hεs:ε<slo)
    (hS:shi+ε+a/2<1)(hh:0<h)(hha:h<a/2)(hExp:shi+ε+b≤1+h)
    (hC:0<C)(hD:0≤D)(hab:a≤b)(hδ:δ=1∨δ= -1)
    (α s γ κ τ N:ℝ→ℝ)(hAB:∀L≥1,α L∈Icc a b)(hSB:∀L≥1,s L∈Icc slo shi)
    (hDB:∀L≥1,|s L|+|γ L|+|κ L|+|τ L|≤D)(hN:∀L≥1,1≤N L)
    (hEnv:∀L≥1,∀y∈Ioc (0:ℝ) 1,actualBesselWeight (s L) (γ L) (κ L) (τ L) (N L) y≤C*y^(-s L-ε)):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫y in 0..3/4,
      actualFullOscillation (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2) y)) atTop (𝓝 0):=by
  obtain ⟨x,hx,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) actualFullFracLow_continuous.continuousOn
  let c:=actualFullFracLow x
  have hc:0<c:=actualFullFracLow_pos (ha.trans_le hx.1) (hx.2.trans_lt hb)
  let B:=2*C/c+(C*D/c+C/c^2)/h
  have hB:0≤B:=by dsimp[B];positivity
  have hE1:0<2*(1-shi-ε)/a-1:=by
    apply sub_pos.mpr;apply (lt_div_iff₀ ha).2;linarith
  have hE2:0<1-2*h/a:=by
    apply sub_pos.mpr;apply (div_lt_iff₀ ha).2;linarith
  have hT1:Tendsto (fun L:ℝ=>C/(1-shi-ε)*L^(1-2*(1-shi-ε)/a)) atTop (𝓝 0):=by
    simpa only [show -(2*(1-shi-ε)/a-1)=1-2*(1-shi-ε)/a by ring,mul_zero] using
      (tendsto_rpow_neg_atTop hE1).const_mul (C/(1-shi-ε))
  have hT2:Tendsto (fun L:ℝ=>B*L^(-1+2*h/a)) atTop (𝓝 0):=by
    simpa only [show -(1-2*h/a)= -1+2*h/a by ring,mul_zero] using
      (tendsto_rpow_neg_atTop hE2).const_mul B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ (by simpa using hT1.add hT2)
  have hTa:Tendsto (fun L:ℝ=>L^(-(2/a))) atTop (𝓝 0):=tendsto_rpow_neg_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hTa.eventually (Iio_mem_nhds (show (0:ℝ)<3/4 by norm_num))] with L hL hLa
  have hL0:0<L:=zero_lt_one.trans_le hL
  let u:=L^(-(2/a))
  have hu:0<u:=Real.rpow_pos_of_pos hL0 _
  have hub:u≤3/4:=hLa.le
  have hu1:u≤1:=hub.trans (by norm_num)
  have hα:0<α L:=ha.trans_le (hAB L hL).1
  have hα1:α L<1:=(hAB L hL).2.trans_lt hb
  have hsε:s L+ε<1:=by linarith [(hSB L hL).2]
  let F:=actualFullOscillation (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  have hF:Continuous F:=actualFullOscillation_continuous hα δ _ _ _ _ _ _
  have hI1:=actualFullOscillation_near_zero hα hsε hC hu hu1 (γ L) (κ L) (τ L)
    (N:=N L) (δ:=δ) (lam:=L^2) (fun y hy=>hEnv L hL y ⟨hy.1,hy.2.trans hu1⟩)
  have hI2:=actualFullOscillation_low_tail hα hα1 hδ hC (hN L hL) (sq_pos_of_pos hL0)
    hu hub (le_refl (3/4:ℝ)) hh (by linarith [(hSB L hL).2,(hAB L hL).2]) (γ L) (κ L) (τ L)
    (fun y hy=>hEnv L hL y ⟨hu.trans_le hy.1,hy.2.trans (by norm_num)⟩)
  have hc':c≤actualFullFracLow (α L):=hMin (hAB L hL)
  have hD':0≤|s L|+|γ L|+|κ L|+|τ L|:=by positivity
  have hCurv:0≤α L*(1-α L)∧α L*(1-α L)≤1:=⟨by positivity,by nlinarith only [sq_nonneg (α L),hα1.le]⟩
  have hI1':‖∫y in 0..u,F y‖≤C/(1-shi-ε)*u^(1-shi-ε):=by
    refine hI1.trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_left hC.le (by linarith)
      (by linarith [(hSB L hL).2])) (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith [(hSB L hL).2]))
      (Real.rpow_nonneg hu.le _) (div_nonneg hC.le (by linarith))
  have hCoef:2*C/actualFullFracLow (α L)+
      (C*(|s L|+|γ L|+|κ L|+|τ L|)/actualFullFracLow (α L)+
        C*(α L*(1-α L))/(actualFullFracLow (α L))^2)/h≤B:=by
    have hC2:0<actualFullFracLow (α L):=hc.trans_le hc'
    have H1:2*C/actualFullFracLow (α L)≤2*C/c:=div_le_div_of_nonneg_left (by positivity) hc hc'
    have H2:C*(|s L|+|γ L|+|κ L|+|τ L|)/actualFullFracLow (α L)≤C*D/c:=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hDB L hL) hC.le) hC2.le).trans
        (div_le_div_of_nonneg_left (by positivity) hc hc')
    have H3:C*(α L*(1-α L))/(actualFullFracLow (α L))^2≤C/c^2:=
      (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hCurv.2 hC.le) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hc' 2))
    exact add_le_add H1 (div_le_div_of_nonneg_right (add_le_add H2 H3) hh.le)
  have hI2':‖∫y in u..3/4,F y‖≤B/L^2*u^(-h):=
    hI2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCoef (sq_nonneg _)) (Real.rpow_nonneg hu.le _))
  change ‖(L:ℂ)*(∫y in 0..3/4,F y)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0,
    ←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 u) (hF.intervalIntegrable u (3/4))]
  calc
    _ ≤ L*(‖∫y in 0..u,F y‖+‖∫y in u..3/4,F y‖):=mul_le_mul_of_nonneg_left (norm_add_le _ _) hL0.le
    _ ≤ L*(C/(1-shi-ε)*u^(1-shi-ε)+B/L^2*u^(-h)):=mul_le_mul_of_nonneg_left (add_le_add hI1' hI2') hL0.le
    _ = _:=by
      have h1:u^(1-shi-ε)=L^(-(2/a)*(1-shi-ε)):=by rw [show u=L^(-(2/a)) from rfl,Real.rpow_mul hL0.le]
      have h2:u^(-h)=L^(2*h/a):=by
        rw [show u=L^(-(2/a)) from rfl,←Real.rpow_mul hL0.le,show -(2/a)*(-h)=2*h/a by ring]
      rw [h1,h2]
      have E1:L^(1-2*(1-shi-ε)/a)=L*L^(-(2/a)*(1-shi-ε)):=by
        rw [show 1-2*(1-shi-ε)/a=1+(-(2/a)*(1-shi-ε)) by ring,Real.rpow_add hL0,Real.rpow_one]
      have E2:L^(-1+2*h/a)=L⁻¹*L^(2*h/a):=by rw [Real.rpow_add hL0,Real.rpow_neg_one]
      rw [E1,E2]
      field_simp <;> ring

theorem actualFractional_high_varying_limit
    {a b slo shi ε C D δ:ℝ}(ha:0<a)(hb:b<1)(hslo:0<slo)(hε:0<ε)(hεs:ε<slo)
    (hC:0<C)(hD:0≤D)(hab:a≤b)(hδ:δ=1∨δ= -1)
    (α s γ κ τ N:ℝ→ℝ)(hAB:∀L≥1,α L∈Icc a b)(hSB:∀L≥1,s L∈Icc slo shi)
    (hDB:∀L≥1,|s L|+|γ L|+|κ L|+|τ L|≤D)(hN:∀L≥1,1≤N L)
    (hEnv:∀L≥1,∀y≥1,actualBesselWeight (s L) (γ L) (κ L) (τ L) (N L) y≤C*y^(-s L+ε)):
    Tendsto (fun L:ℝ=>(L:ℂ)*
      (actualFullOscillationRay (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2)-
      (∫y in 0..5/4,actualFullOscillation (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2) y))) atTop (𝓝 0):=by
  obtain ⟨x,hx,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) actualFullFracHigh_continuous.continuousOn
  let c:=actualFullFracHigh x
  have hc:0<c:=actualFullFracHigh_pos (ha.trans_le hx.1) (hx.2.trans_lt hb)
  let B:=4*C*(1+D/(slo-ε))/c
  have hB:0≤B:=by dsimp[B];positivity
  have H:Tendsto (fun L:ℝ=>B/L) atTop (𝓝 0):=actualStationary_scale_zero B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ H
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hα:0<α L:=ha.trans_le (hAB L hL).1
  have hα1:α L<1:=(hAB L hL).2.trans_lt hb
  have hs:0<s L:=hslo.trans_le (hSB L hL).1
  have hεs':ε<s L:=hεs.trans_le (hSB L hL).1
  have hE:=actualFullOscillationRay_error hα hα1 hδ hs hε hεs' hC (hN L hL)
    (sq_pos_of_pos hL0) (show (5/4:ℝ)≤5/4 by norm_num) (γ L) (κ L) (τ L) (hEnv L hL)
  let d:=|s L|+|γ L|+|κ L|+|τ L|
  have hd:0≤d:=by dsimp[d];positivity
  have hc':c≤actualFullFracHigh (α L):=hMin (hAB L hL)
  have hC':0<actualFullFracHigh (α L):=hc.trans_le hc'
  have hD':d/(s L-ε)≤D/(slo-ε):=
    (div_le_div_of_nonneg_right (hDB L hL) (sub_nonneg.mpr hεs'.le)).trans
      (div_le_div_of_nonneg_left hD (sub_pos.mpr hεs) (by linarith [(hSB L hL).1]))
  have Hc:4*C*(1+d/(s L-ε))/(actualFullFracHigh (α L))≤B:=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hD') (by positivity)) hC'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hc hc')
  have hp:(5/4:ℝ)^(-s L+ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0]
  refine (mul_le_mul_of_nonneg_left hE hL0.le).trans ?_
  change L*((4*C*(1+d/(s L-ε))/(L^2*actualFullFracHigh (α L)))*(5/4:ℝ)^(-s L+ε))≤B/L
  calc
    _ = (4*C*(1+d/(s L-ε))/(actualFullFracHigh (α L)))/L*(5/4:ℝ)^(-s L+ε):=by field_simp <;> ring
    _ ≤ B/L*1:=mul_le_mul (div_le_div_of_nonneg_right Hc hL0.le) hp (Real.rpow_nonneg (by norm_num) _) (by positivity)
    _ = _:=by ring

theorem actualFractional_plus_varying_center
    {a b D:ℝ}(ha:0<a)(hb:b<1)(hD:0≤D)(α s γ κ τ N:ℝ→ℝ)(hAB:∀L≥1,α L∈Icc a b)
    (hDB:∀L≥1,|s L|+|γ L|+|κ L|+|τ L|≤D)(hN:∀L≥1,1≤N L):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫y in 3/4..5/4,actualFullOscillation (α L) 1 (s L) (γ L) (κ L) (τ L) (N L) (L^2) y)) atTop (𝓝 0):=by
  let M:=Real.exp (2*D)*(1+2*D)
  let B:=4*M*(1+D)/a
  have hB:0≤B:=by dsimp[B,M];positivity
  have HT:Tendsto (fun L:ℝ=>B/L) atTop (𝓝 0):=actualStationary_scale_zero B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ HT
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hα:0<α L:=ha.trans_le (hAB L hL).1
  have hα1:α L<1:=(hAB L hL).2.trans_lt hb
  have hB':=actualFullOscillation_plus_center hα hα1 (s:=s L) (hN L hL) (sq_pos_of_pos hL0) (γ L) (κ L) (τ L)
  let d:=|s L|+|γ L|+|κ L|+|τ L|
  have hd:0≤d:=by dsimp[d];positivity
  have hdD:d≤D:=hDB L hL
  have HM:Real.exp (2*d)*(1+2*d)≤M:=mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    (by linarith) (Real.exp_pos _).le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0]
  refine (mul_le_mul_of_nonneg_left hB' hL0.le).trans ?_
  change L*(4*(Real.exp (2*d)*(1+2*d))*(1+d)/(L^2*α L))≤B/L
  calc
    _=(4*(Real.exp (2*d)*(1+2*d))*(1+d)/(α L))/L:=by field_simp <;> ring
    _≤(4*M*(1+D)/a)/L:=div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left HM (by norm_num))
        (by linarith) (by linarith) (by positivity)) hα.le).trans
        (div_le_div_of_nonneg_left (by dsimp[M];positivity) ha (hAB L hL).1)) hL0.le
    _=_:=rfl

end
end R532
