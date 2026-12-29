module
public import R532.ActualFractionalVaryingTaylor
public import R532.ActualLogWeightStationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualWeightAmplitude_varying_limit {N s γ κ τ:ℝ→ℝ}{s₀ γ₀ κ₀ τ₀:ℝ}
    (hN:Tendsto N atTop atTop)(hs:Tendsto s atTop (𝓝 s₀))(hγ:Tendsto γ atTop (𝓝 γ₀))
    (hκ:Tendsto κ atTop (𝓝 κ₀))(hτ:Tendsto τ atTop (𝓝 τ₀))(z:ℝ):
    Tendsto (fun L:ℝ=>actualWeightAmplitude (s L) (γ L) (κ L) (τ L) (N L) (z/L)) atTop (𝓝 1):=by
  have hY:Tendsto (fun L:ℝ=>1+z/L) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (actualStationary_scale_zero z)
  have hJ:=actualJapanese_scaled_limit hN hY
  have hJ':Tendsto (fun L:ℝ=>(actualJapanese (N L*(1+z/L))/N L)^(-s L)) atTop (𝓝 1):=by
    simpa using hJ.rpow hs.neg (Or.inl one_ne_zero)
  have h₁:Tendsto (fun L:ℝ=>(actualLogLevel 1 (N L*(1+z/L))/actualLogLevel 1 (N L))^(γ L)) atTop (𝓝 1):=by
    simpa using (actualLogLevel_ratio_limit hN hY 1).rpow hγ (Or.inl one_ne_zero)
  have h₂:Tendsto (fun L:ℝ=>(actualLogLevel 2 (N L*(1+z/L))/actualLogLevel 2 (N L))^(κ L)) atTop (𝓝 1):=by
    simpa using (actualLogLevel_ratio_limit hN hY 2).rpow hκ (Or.inl one_ne_zero)
  have h₃:Tendsto (fun L:ℝ=>(actualLogLevel 3 (N L*(1+z/L))/actualLogLevel 3 (N L))^(τ L)) atTop (𝓝 1):=by
    simpa using (actualLogLevel_ratio_limit hN hY 3).rpow hτ (Or.inl one_ne_zero)
  have H:=hJ'.div ((h₁.mul h₂).mul h₃) (by norm_num)
  simp only [mul_one,div_one] at H
  apply H.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop (1:ℝ))] with L hL
  dsimp only [Pi.div_apply,Pi.mul_apply]
  rw [actualWeightAmplitude_exact (s L) (γ L) (κ L) (τ L) hL]
  simp only [Real.div_rpow (actualLogLevel_pos 1 _).le (actualLogLevel_pos 1 _).le,
    Real.div_rpow (actualLogLevel_pos 2 _).le (actualLogLevel_pos 2 _).le,
    Real.div_rpow (actualLogLevel_pos 3 _).le (actualLogLevel_pos 3 _).le,
    actualLogWeight]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem actual_fractional_weighted_varying_stationary {a b α₀ s₀ γ₀ κ₀ τ₀ D:ℝ}
    (ha:0<a)(hb:b<1)(hα₀:α₀∈Icc a b)(hD:0≤D)
    (α s γ κ τ N:ℝ→ℝ)(hα:Tendsto α atTop (𝓝 α₀))(hs:Tendsto s atTop (𝓝 s₀))
    (hγ:Tendsto γ atTop (𝓝 γ₀))(hκ:Tendsto κ atTop (𝓝 κ₀))(hτ:Tendsto τ atTop (𝓝 τ₀))
    (hAB:∀L≥1,α L∈Icc a b)
    (hDB:∀L≥1,|s L|+|γ L|+|κ L|+|τ L|≤D)
    (hN:∀L≥1,1≤N L)(hNinf:Tendsto N atTop atTop):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫x in -1/4..1/4,
      (actualWeightAmplitude (s L) (γ L) (κ L) (τ L) (N L) x:ℂ)*
      actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw (α L) y-(1-α L))) x)) atTop
      (𝓝 ((Real.sqrt (α₀*(1-α₀)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  let M:=Real.exp (2*D)*(1+2*D)
  let k:=a*(1-b)*(5/4:ℝ)^(-2:ℝ)
  have hk:0<k:=by dsimp[k];positivity
  have hc:0<α₀*(1-α₀)/2:=by have h1:=ha.trans_le hα₀.1;have h2:=hα₀.2.trans_lt hb;positivity
  have hM:0≤M:=by dsimp[M];positivity
  let A:ℝ→ℝ→ℂ:=fun L x=>(actualWeightAmplitude (s L) (γ L) (κ L) (τ L) (N L) x:ℂ)
  let f:=fun L=>actualFractionalStationaryPhase (α L)
  have hA (L:ℝ):ContDiff ℝ 1 (A L):=
    (Complex.ofRealCLM.contDiff.comp (actualWeightAmplitude_smooth (s L) (γ L) (κ L) (τ L) (N L))).of_le (by simp)
  have hB(L:ℝ)(hL:1≤L)(x:ℝ)(hx:x∈Icc (-(1/4):ℝ) (1/4)):
      ‖A L x‖≤M∧‖deriv (A L) x‖≤M:=by
    have hx':x∈Icc (-1/4:ℝ) (1/4):=by simpa only [show (-(1/4):ℝ)=-1/4 by ring] using hx
    have H:=actualWeightAmplitude_bounds (s L) (γ L) (κ L) (τ L) (hN L hL) hx'
    have HD:HasDerivAt (A L) ((deriv (actualWeightAmplitude (s L) (γ L) (κ L) (τ L) (N L)) x:ℝ):ℂ) x:=
      ((actualWeightAmplitude_smooth (s L) (γ L) (κ L) (τ L) (N L)).differentiable (by simp) x).hasDerivAt.ofReal_comp
    rw [HD.deriv]
    change ‖(actualWeightAmplitude (s L) (γ L) (κ L) (τ L) (N L) x:ℂ)‖≤M ∧
      ‖((deriv (actualWeightAmplitude (s L) (γ L) (κ L) (τ L) (N L)) x:ℝ):ℂ)‖≤M
    simp only [Complex.norm_real,Real.norm_eq_abs]
    let d:=2*(|s L|+|γ L|+|κ L|+|τ L|)
    have hd:0≤d:=by dsimp[d];positivity
    have hle:d≤2*D:=mul_le_mul_of_nonneg_left (hDB L hL) (by norm_num)
    have hM':Real.exp d*(1+d)≤M:=mul_le_mul (Real.exp_le_exp.mpr hle) (by linarith) (by linarith) (Real.exp_pos _).le
    exact ⟨H.1.trans hM',H.2.trans hM'⟩
  have hLim(z:ℝ):Tendsto (fun L:ℝ=>A L (z/L)) atTop (𝓝 (1:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (actualWeightAmplitude_varying_limit hNinf hs hγ hκ hτ z)
  have hK(L:ℝ)(hL:1≤L)(x:ℝ)(hx:x∈Icc (-(1/4):ℝ) (1/4)):
      deriv (deriv (f L)) x≤ -k:=
    actualFractional_stationary_varying_curvature ha hb (hAB L hL).1 (hAB L hL).2
      (by simpa only [show (-(1/4):ℝ)=-1/4 by ring] using hx)
  have H:=actual_stationary_phase_varying (d:=1/4) (by norm_num) hk hc hM f
    (fun L=>actualFractionalStationaryPhase_smooth _) (fun L=>actualFractionalStationaryPhase_first _)
    (actualFractional_stationary_varying_phase α hα) hK A 1 hA hB hLim
  simp only [one_mul] at H
  apply H.congr'
  apply Eventually.of_forall
  intro L
  change (L:ℂ)*(∫x in -(1/4)..1/4,actualStationaryIntegrand (f L) A L x)=_
  simp only [show (-(1/4):ℝ)=-1/4 by ring]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hX:|x|<1/2:=by
    rw [uIcc_of_le (by norm_num : (-1/4:ℝ)≤1/4)] at hx
    exact abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2])
  have hZ:f L 0=1-α L:=by
    rw [show f L 0=actualFractionalStationaryPhase (α L) 0 from rfl,
      actualFractionalStationaryPhase_value (α L) (x:=0) (by norm_num)]
    simp [actualFractionalStationaryRaw]
  unfold actualStationaryIntegrand actualPhaseExp
  dsimp only
  rw [hZ,show f L x=actualFractionalStationaryRaw (α L) x from actualFractionalStationaryPhase_value (α L) hX]

end
end R532
