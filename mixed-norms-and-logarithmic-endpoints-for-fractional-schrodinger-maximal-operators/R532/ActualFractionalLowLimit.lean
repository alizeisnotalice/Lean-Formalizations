module
public import R532.ActualFractionalLowTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFullOscillation_near_zero {α δ s ε C N lam a:ℝ}
    (hα:0<α)(hsε:s+ε<1)(hC:0<C)(ha:0<a)(ha1:a≤1)(γ κ τ:ℝ)
    (hBound:∀y∈Ioc 0 a,actualBesselWeight s γ κ τ N y≤C*y^(-s-ε)):
    ‖∫y in 0..a,actualFullOscillation α δ s γ κ τ N lam y‖≤
      C/(1-s-ε)*a^(1-s-ε):=by
  have hF:=actualFullOscillation_continuous hα δ s γ κ τ N lam
  have hP:=intervalIntegral.intervalIntegrable_rpow' (r:= -s-ε) (a:=0) (b:=a)
    (by linarith : -1< -s-ε)
  rw [intervalIntegral.integral_of_le ha.le]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H: (∫y in Ioc (0:ℝ) a,‖actualFullOscillation α δ s γ κ τ N lam y‖)≤
      ∫y in Ioc (0:ℝ) a,C*y^(-s-ε):=by
    apply integral_mono_ae (hF.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hP.1.const_mul C)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    unfold actualFullOscillation
    rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (actualBesselWeight_pos s γ κ τ N y)]
    exact hBound y hy
  have hPow:∫y in 0..a,y^(-s-ε) = a^(1-s-ε)/(1-s-ε):=by
    rw [integral_rpow (Or.inl (by linarith)),show -s-ε+1=1-s-ε by ring,
      Real.zero_rpow (by linarith),sub_zero]
  refine H.trans_eq ?_
  rw [←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,hPow]
  ring

/-- The whole low scaled ray up to 3/4 contributes o(L^{-1})
when s+ε+α/2<1. The cutoff a=L^{-2/α} is quantitative. -/
theorem actualFullOscillation_low_limit {α δ s ε C h:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hC:0<C)
    (hsε:s+ε+α/2<1)(hh:0<h)(hhα:h<α/2)(hExp:s+ε+α≤1+h)
    (γ κ τ:ℝ)(N:ℝ→ℝ)(hN:∀L≥1,1≤N L)
    (hBound:∀L≥1,∀y∈Ioc 0 (3/4:ℝ),actualBesselWeight s γ κ τ (N L) y≤C*y^(-s-ε)):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫y in 0..3/4,actualFullOscillation α δ s γ κ τ (N L) (L^2) y))
      atTop (𝓝 0):=by
  let c:=actualFullFracLow α
  let D:=|s|+|γ|+|κ|+|τ|
  let B:=2*C/c+(C*D/c+C*(α*(1-α))/c^2)/h
  have hc:0<c:=actualFullFracLow_pos hα hα1
  have hB:0≤B:=by dsimp[B,D];positivity
  have hsε':s+ε<1:=by linarith
  have hE1:0<2*(1-s-ε)/α-1:=by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hα).2
    linarith
  have hE2:0<1-2*h/α:=by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hα).2
    linarith
  have hT1:Tendsto (fun L:ℝ=>C/(1-s-ε)*L^(1-2*(1-s-ε)/α)) atTop (𝓝 0):=by
    have H:=(tendsto_rpow_neg_atTop hE1).const_mul (C/(1-s-ε))
    simpa only [show -(2*(1-s-ε)/α-1)=1-2*(1-s-ε)/α by ring,mul_zero] using H
  have hT2:Tendsto (fun L:ℝ=>B*L^(-1+2*h/α)) atTop (𝓝 0):=by
    have H:=(tendsto_rpow_neg_atTop hE2).const_mul B
    simpa only [show -(1-2*h/α)= -1+2*h/α by ring,mul_zero] using H
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ (by simpa using hT1.add hT2)
  have hTa:Tendsto (fun L:ℝ=>L^(-(2/α))) atTop (𝓝 0):=tendsto_rpow_neg_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hTa.eventually (Iio_mem_nhds (show (0:ℝ)<3/4 by norm_num))] with L hL hLa
  have hL0:0<L:=zero_lt_one.trans_le hL
  let a:=L^(-(2/α))
  have ha:0<a:=Real.rpow_pos_of_pos hL0 _
  have hab:a≤3/4:=hLa.le
  have ha1:a≤1:=hab.trans (by norm_num)
  let F:=actualFullOscillation α δ s γ κ τ (N L) (L^2)
  have hF:Continuous F:=actualFullOscillation_continuous hα δ s γ κ τ (N L) (L^2)
  have hI1:=actualFullOscillation_near_zero hα hsε' hC ha ha1 γ κ τ
    (N:=N L) (δ:=δ) (lam:=L^2) (fun y hy=>hBound L hL y ⟨hy.1,hy.2.trans hab⟩)
  have hI2:=actualFullOscillation_low_tail hα hα1 hδ hC (hN L hL) (sq_pos_of_pos hL0)
    ha hab (le_refl (3/4:ℝ)) hh hExp γ κ τ
    (fun y hy=>hBound L hL y ⟨ha.trans_le hy.1,hy.2⟩)
  change ‖(L:ℂ)*(∫y in 0..3/4,F y)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0,
    ←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a) (hF.intervalIntegrable a (3/4))]
  change ‖∫y in 0..a,F y‖≤_ at hI1
  change ‖∫y in a..3/4,F y‖≤B/(L^2)*a^(-h) at hI2
  calc
    _ ≤ L*(‖∫y in 0..a,F y‖+‖∫y in a..3/4,F y‖):=mul_le_mul_of_nonneg_left (norm_add_le _ _) hL0.le
    _ ≤ L*(C/(1-s-ε)*a^(1-s-ε)+B/(L^2)*a^(-h)):=mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) hL0.le
    _ = _:=by
      have h1:a^(1-s-ε)=L^(-(2/α)*(1-s-ε)):=by rw [show a=L^(-(2/α)) from rfl,Real.rpow_mul hL0.le]
      have h2:a^(-h)=L^(2*h/α):=by
        rw [show a=L^(-(2/α)) from rfl,←Real.rpow_mul hL0.le,show -(2/α)*(-h)=2*h/α by ring]
      rw [h1,h2]
      have E1:L^(1-2*(1-s-ε)/α)=L*L^(-(2/α)*(1-s-ε)):=by
        rw [show 1-2*(1-s-ε)/α=1+(-(2/α)*(1-s-ε)) by ring,Real.rpow_add hL0,Real.rpow_one]
      have E2:L^(-1+2*h/α)=L⁻¹*L^(2*h/α):=by rw [Real.rpow_add hL0,Real.rpow_neg_one]
      rw [E1,E2]
      field_simp <;> ring

end
end R532
