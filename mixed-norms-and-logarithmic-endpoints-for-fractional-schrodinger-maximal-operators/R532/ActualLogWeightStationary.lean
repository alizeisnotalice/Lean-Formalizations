module
public import R532.ActualLogWeightAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualWeightAmplitude_bounds (s γ κ τ:ℝ){N x:ℝ}(hN:1≤N)(hx:x∈Icc (-1/4) (1/4)):
    let C:=2*(|s|+|γ|+|κ|+|τ|)
    |actualWeightAmplitude s γ κ τ N x|≤Real.exp C*(1+C) ∧
      |deriv (actualWeightAmplitude s γ κ τ N) x|≤Real.exp C*(1+C):=by
  dsimp only
  let C:=2*(|s|+|γ|+|κ|+|τ|)
  let B:=actualWeightLogAmplitude s γ κ τ N
  have hB:|B x|≤C:=actualWeightLogAmplitude_bound s γ κ τ hN hx
  have hD:|deriv B x|≤C:=actualWeightLogAmplitude_deriv_bound s γ κ τ (zero_lt_one.trans_le hN) hx
  have hC:0≤C:=by dsimp[C];positivity
  have hE:Real.exp (B x)≤Real.exp C:=Real.exp_le_exp.mpr ((le_abs_self _).trans hB)
  have hDer:HasDerivAt (actualWeightAmplitude s γ κ τ N) (Real.exp (B x)*deriv B x) x:=by
    unfold actualWeightAmplitude
    exact ((actualWeightLogAmplitude_smooth s γ κ τ N).differentiable (by simp) x).hasDerivAt.exp
  constructor
  · unfold actualWeightAmplitude
    rw [abs_of_pos (Real.exp_pos _)]
    exact hE.trans (by change Real.exp C≤Real.exp C*(1+C);nlinarith [Real.exp_pos C])
  · rw [hDer.deriv,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp C*C:= mul_le_mul hE hD (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by dsimp[C];nlinarith [Real.exp_pos (2*(|s|+|γ|+|κ|+|τ|))]

theorem actualWeightLogDifference_ratio (j:ℕ){N:ℝ}(hN:1≤N)(x:ℝ):
    actualWeightLogDifference j N x=
      Real.log (actualLogLevel j (N*(1+x))/(if j=0 then N else actualLogLevel j N)):=by
  unfold actualWeightLogDifference
  by_cases hj:j=0
  · simp only [hj,if_pos,max_eq_right hN]
    rw [Real.log_div (actualLogLevel_pos 0 _).ne' (zero_lt_one.trans_le hN).ne']
  · simp only [hj,if_false]
    rw [Real.log_div (actualLogLevel_pos j _).ne' (actualLogLevel_pos j _).ne']

theorem actualWeightAmplitude_exact (s γ κ τ:ℝ){N:ℝ}(hN:1≤N)(x:ℝ):
    actualWeightAmplitude s γ κ τ N x=
      (actualJapanese (N*(1+x))/N)^(-s)*
      (actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*(1+x))):=by
  unfold actualWeightAmplitude actualWeightLogAmplitude
  simp only [actualWeightLogDifference_ratio _ hN, show (1:ℕ)≠0 by decide,
    show (2:ℕ)≠0 by decide,show (3:ℕ)≠0 by decide,if_false,if_pos rfl]
  change Real.exp (-s*Real.log (actualJapanese (N*(1+x))/N)-
    γ*Real.log (actualLogLevel 1 (N*(1+x))/actualLogLevel 1 N)-
    κ*Real.log (actualLogLevel 2 (N*(1+x))/actualLogLevel 2 N)-
    τ*Real.log (actualLogLevel 3 (N*(1+x))/actualLogLevel 3 N))=_
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub]
  have H (j:ℕ)(r:ℝ):Real.exp (r*Real.log (actualLogLevel j (N*(1+x))/actualLogLevel j N))=
      (actualLogLevel j (N*(1+x)))^r/(actualLogLevel j N)^r:=by
    rw [mul_comm,←Real.rpow_def_of_pos (div_pos (actualLogLevel_pos j _) (actualLogLevel_pos j _)),
      Real.div_rpow (actualLogLevel_pos j _).le (actualLogLevel_pos j _).le]
  have hJ:0<actualJapanese (N*(1+x)):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  rw [H 1 γ,H 2 κ,H 3 τ,mul_comm (-s),←Real.rpow_def_of_pos (div_pos hJ (zero_lt_one.trans_le hN))]
  unfold actualLogWeight
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem actualWeightAmplitude_limit {N:ℝ→ℝ}(hN:Tendsto N atTop atTop)
    (s γ κ τ z:ℝ):
    Tendsto (fun L:ℝ=>actualWeightAmplitude s γ κ τ (N L) (z/L)) atTop (𝓝 1):=by
  have hY:Tendsto (fun L:ℝ=>1+z/L) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (actualStationary_scale_zero z)
  have hJ:=actualJapanese_scaled_limit hN hY
  have hJ':Tendsto (fun L:ℝ=>(actualJapanese (N L*(1+z/L))/N L)^(-s)) atTop (𝓝 1):=by
    simpa using hJ.rpow_const (p:= -s) (Or.inl one_ne_zero)
  have hW:=actualLogWeight_ratio_limit hN hY γ κ τ
  have hW':Tendsto (fun L:ℝ=>actualLogWeight γ κ τ (N L)/actualLogWeight γ κ τ (N L*(1+z/L)))
      atTop (𝓝 1):=by
    have HH:=hW.inv₀ one_ne_zero
    rw [inv_one] at HH
    apply HH.congr'
    exact Eventually.of_forall (fun L=>inv_div _ _)
  have H:=hJ'.mul hW'
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop (1:ℝ))] with L hL
  exact (actualWeightAmplitude_exact s γ κ τ hL (z/L)).symm

/-- The actual original Japanese-bracket and three nested-log weights
in the fractional stationary annulus have the full leading constant.
The high-frequency relation N=N(L) may be arbitrary with N→∞,
so in particular it includes all fixed positive times. -/
theorem actual_fractional_weighted_stationary {α:ℝ}(hα:0<α)(hα1:α<1)
    (s γ κ τ:ℝ)(N:ℝ→ℝ)(hN:∀L≥1,1≤N L)(hNinf:Tendsto N atTop atTop):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫x in -1/4..1/4,
      (actualWeightAmplitude s γ κ τ (N L) x:ℂ)*
      actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x)) atTop
    (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  let C:=2*(|s|+|γ|+|κ|+|τ|)
  let M:=Real.exp C*(1+C)
  let A:=fun L x=>(actualWeightAmplitude s γ κ τ (N L) x:ℂ)
  have hC:0≤C:=by dsimp[C];positivity
  have hM:0≤M:=mul_nonneg (Real.exp_pos _).le (by linarith)
  have hA (L:ℝ):ContDiff ℝ 1 (A L):=
    (Complex.ofRealCLM.contDiff.comp (actualWeightAmplitude_smooth s γ κ τ (N L))).of_le (by simp)
  have hB L (hL:1≤L) x (hx:x∈Icc (-1/4) (1/4)):
      ‖A L x‖≤M ∧ ‖deriv (A L) x‖≤M:=by
    have H:=actualWeightAmplitude_bounds s γ κ τ (hN L hL) hx
    have HD:HasDerivAt (A L) ((deriv (actualWeightAmplitude s γ κ τ (N L)) x:ℝ):ℂ) x:=
      ((actualWeightAmplitude_smooth s γ κ τ (N L)).differentiable (by simp) x).hasDerivAt.ofReal_comp
    rw [HD.deriv]
    change ‖(actualWeightAmplitude s γ κ τ (N L) x:ℂ)‖≤M ∧ ‖((deriv (actualWeightAmplitude s γ κ τ (N L)) x:ℝ):ℂ)‖≤M
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact H
  have hLim(z:ℝ):Tendsto (fun L:ℝ=>A L (z/L)) atTop (𝓝 (1:ℂ)):=by
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (actualWeightAmplitude_limit hNinf s γ κ τ z)
  simpa [A] using actual_fractional_stationary_local hα hα1 hM A 1 hA hB hLim

end
end R532
