module
public import R532.ActualFractionalVaryingRemainders

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem actualFractionalDephase_varying_mul_zero {g:ℝ→ℂ}(α:ℝ→ℝ)(hg:Tendsto g atTop (𝓝 0)):
    Tendsto (fun L:ℝ=>actualFractionalDephase (α L) L*g L) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  have he:∀L:ℝ,‖actualFractionalDephase (α L) L*g L‖=‖g L‖:=by intro L;rw [norm_mul,actualFractionalDephase_norm,one_mul]
  simp_rw [he]
  exact hg

/-- Whole-frequency leading coefficient along genuinely varying convergent
parameters inside a sufficiently small admissible box. All remainder
bounds are common on the box, and no pointwise-as-uniform substitution. -/
theorem actual_fractional_full_varying_stationary
    {a b slo shi ε h D α₀ s₀ γ₀ κ₀ τ₀:ℝ}
    (ha:0<a)(hb:b<1)(hslo:0<slo)(hss:slo≤shi)(hε:0<ε)(hεs:ε<slo)
    (hwidth:shi-slo<ε)(hS:shi+ε+a/2<1)(hh:0<h)(hha:h<a/2)(hExp:shi+ε+b≤1+h)
    (hD:0≤D)(hα₀:α₀∈Icc a b)
    (α s γ κ τ N:ℝ→ℝ)(hα:Tendsto α atTop (𝓝 α₀))(hs:Tendsto s atTop (𝓝 s₀))
    (hγ:Tendsto γ atTop (𝓝 γ₀))(hκ:Tendsto κ atTop (𝓝 κ₀))(hτ:Tendsto τ atTop (𝓝 τ₀))
    (hAB:∀L≥1,α L∈Icc a b)(hSB:∀L≥1,s L∈Icc slo shi)
    (hDB:∀L≥1,|s L|+|γ L|+|κ L|+|τ L|≤D)(hN:∀L≥1,1≤N L)(hNinf:Tendsto N atTop atTop):
    Tendsto (fun L:ℝ=>actualFractionalDephase (α L) L*((L:ℂ)*
      (actualFullOscillationRay (α L) 1 (s L) (γ L) (κ L) (τ L) (N L) (L^2)+
       actualFullOscillationRay (α L) (-1) (s L) (γ L) (κ L) (τ L) (N L) (L^2)))) atTop
      (𝓝 ((Real.sqrt (α₀*(1-α₀)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  have hab:a≤b:=hα₀.1.trans hα₀.2
  let η:=(ε-(shi-slo))/2
  have hη:0<η:=by dsimp[η];linarith
  have hηQ:shi-slo+η≤ε:=by dsimp[η];linarith
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_varying_envelope hslo hss hη (D:=D)
  have hEnv' (L:ℝ)(hL:1≤L)(y:ℝ)(hy:0<y):
      (y≤1→actualBesselWeight (s L) (γ L) (κ L) (τ L) (N L) y≤C*y^(-s L-ε))∧
      (1≤y→actualBesselWeight (s L) (γ L) (κ L) (τ L) (N L) y≤C*y^(-s L+ε)):=by
    have H:=hDB L hL
    have Hγ:|γ L|≤D:=by linarith [abs_nonneg (s L),abs_nonneg (κ L),abs_nonneg (τ L)]
    have Hκ:|κ L|≤D:=by linarith [abs_nonneg (s L),abs_nonneg (γ L),abs_nonneg (τ L)]
    have Hτ:|τ L|≤D:=by linarith [abs_nonneg (s L),abs_nonneg (γ L),abs_nonneg (κ L)]
    have HB:=hEnv (s L) (hSB L hL) (γ L) (abs_le.mp Hγ) (κ L) (abs_le.mp Hκ) (τ L) (abs_le.mp Hτ) (N L) (hN L hL) y hy
    constructor
    · intro hy1
      exact (HB.1 hy1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith [(hSB L hL).1])) hC.le)
    · intro hy1
      exact (HB.2 hy1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [(hSB L hL).2])) hC.le)
  have low(δ:ℝ)(hδ:δ=1∨δ= -1):Tendsto (fun L:ℝ=>(L:ℂ)*(∫y in 0..3/4,
      actualFullOscillation (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2) y)) atTop (𝓝 0):=
    actualFractional_low_varying_limit ha hb hslo hε hεs hS hh hha hExp hC hD hab hδ α s γ κ τ N hAB hSB hDB hN
      (fun L hL y hy=>(hEnv' L hL y hy.1).1 hy.2)
  have high(δ:ℝ)(hδ:δ=1∨δ= -1):Tendsto (fun L:ℝ=>(L:ℂ)*
      (actualFullOscillationRay (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2)-
      (∫y in 0..5/4,actualFullOscillation (α L) δ (s L) (γ L) (κ L) (τ L) (N L) (L^2) y))) atTop (𝓝 0):=
    actualFractional_high_varying_limit ha hb hslo hε hεs hC hD hab hδ α s γ κ τ N hAB hSB hDB hN
      (fun L hL y hy=>(hEnv' L hL y (zero_lt_one.trans_le hy)).2 hy)
  have hp:=actualFractional_plus_varying_center ha hb hD α s γ κ τ N hAB hDB hN
  have hm':=actual_fractional_weighted_varying_stationary ha hb hα₀ hD α s γ κ τ N hα hs hγ hκ hτ hAB hDB hN hNinf
  have hm:Tendsto (fun L:ℝ=>actualFractionalDephase (α L) L*((L:ℂ)*
      (∫y in 3/4..5/4,actualFullOscillation (α L) (-1) (s L) (γ L) (κ L) (τ L) (N L) (L^2) y))) atTop
      (𝓝 ((Real.sqrt (α₀*(1-α₀)/2):ℂ)⁻¹*actualFresnelConstant)):=by
    apply hm'.congr'
    exact Eventually.of_forall (fun L=>by
      dsimp only
      rw [←actualFullOscillation_center_dephase (α L) (s L) (γ L) (κ L) (τ L) (N L) L]
      unfold actualFractionalDephase
      ring)
  let K:=fun L=>actualFractionalDephase (α L) L
  have h1:=actualFractionalDephase_varying_mul_zero α (low 1 (Or.inl rfl))
  have h2:=actualFractionalDephase_varying_mul_zero α (low (-1) (Or.inr rfl))
  have h3:=actualFractionalDephase_varying_mul_zero α (high 1 (Or.inl rfl))
  have h4:=actualFractionalDephase_varying_mul_zero α (high (-1) (Or.inr rfl))
  have h5:=actualFractionalDephase_varying_mul_zero α hp
  have H:=(((((h1.add h2).add h3).add h4).add h5).add hm)
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  let f:=actualFullOscillation (α L) 1 (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  let g:=actualFullOscillation (α L) (-1) (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  have hαL:0<α L:=ha.trans_le (hAB L hL).1
  have hF:=actualFullOscillation_continuous hαL 1 (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  have hG:=actualFullOscillation_continuous hαL (-1) (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  have hFsplit:(∫y in 0..5/4,f y)=(∫y in 0..3/4,f y)+(∫y in 3/4..5/4,f y):=
    (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have hGsplit:(∫y in 0..5/4,g y)=(∫y in 0..3/4,g y)+(∫y in 3/4..5/4,g y):=
    (intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)).symm
  let A:=actualFullOscillationRay (α L) 1 (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  let B:=actualFullOscillationRay (α L) (-1) (s L) (γ L) (κ L) (τ L) (N L) (L^2)
  change K L*((L:ℂ)*(∫y in 0..3/4,f y))+K L*((L:ℂ)*(∫y in 0..3/4,g y))+
    K L*((L:ℂ)*(A-(∫y in 0..5/4,f y)))+K L*((L:ℂ)*(B-(∫y in 0..5/4,g y)))+
    K L*((L:ℂ)*(∫y in 3/4..5/4,f y))+K L*((L:ℂ)*(∫y in 3/4..5/4,g y))=K L*((L:ℂ)*(A+B))
  rw [hFsplit,hGsplit]
  ring

end
end R532
