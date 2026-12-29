module
public import R532.ActualGammaLaplace

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualGammaLaplace_real {r a:ℝ}(hr: -1<r)(ha:0<a):
    actualGammaLaplace r (a:ℂ)=((1/(a:ℂ))^((r+1:ℝ):ℂ))*(Real.Gamma (r+1):ℂ):=by
  unfold actualGammaLaplace
  have H:(∫x in Ioi (0:ℝ),actualGammaLaplaceIntegrand r (a:ℂ) x)=
      Complex.ofReal (∫x in Ioi (0:ℝ),x^r*Real.exp (-(a*x))):=by
    calc
      _ = ∫x in Ioi (0:ℝ),Complex.ofReal (x^r*Real.exp (-(a*x))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        unfold actualGammaLaplaceIntegrand
        dsimp only
        rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul]
      _ = _ := integral_ofReal (𝕜:=ℂ)
  rw [H]
  have HE:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=r+1) (r:=a) (by linarith) ha
  rw [show r+1-1=r by ring] at HE
  rw [HE,Complex.ofReal_mul,Complex.ofReal_cpow (one_div_nonneg.mpr ha.le)]
  norm_cast

theorem actualGammaLaplace_reference_analytic (r:ℝ):
    AnalyticOnNhd ℂ (fun b:ℂ=>(1/b)^((r+1:ℝ):ℂ)*(Real.Gamma (r+1):ℂ)) {b|0<b.re}:=by
  apply DifferentiableOn.analyticOnNhd _ (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)
  intro b hb
  have hB:0<b.re:=hb
  have hn:b≠0:=by intro h;rw [h] at hB;simp at hB
  have hD:DifferentiableAt ℂ (fun z:ℂ=>1/z) b:=(differentiableAt_const _).div differentiableAt_id hn
  have hSlit:1/b∈Complex.slitPlane:=by
    apply Or.inl
    rw [one_div,Complex.inv_re]
    exact div_pos hB (Complex.normSq_pos.mpr hn)
  exact ((hD.cpow_const hSlit).mul (differentiableAt_const _)).differentiableWithinAt

/-- Actual complex Laplace-Gamma formula by holomorphic differentiation
under the integral and the identity theorem, extending the verified
positive-real formula. -/
theorem actualGammaLaplace_identity {r:ℝ}(hr: -1<r){b:ℂ}(hb:0<b.re):
    actualGammaLaplace r b=(1/b)^((r+1:ℝ):ℂ)*(Real.Gamma (r+1):ℂ):=by
  let U:Set ℂ:={z|0<z.re}
  have hOpen:IsOpen U:=Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hA:AnalyticOnNhd ℂ (actualGammaLaplace r) U:=by
    apply DifferentiableOn.analyticOnNhd _ hOpen
    exact fun z hz=>(actualGammaLaplace_differentiableAt hr hz).differentiableWithinAt
  have hB:=actualGammaLaplace_reference_analytic r
  have hFreq:∃ᶠ z:ℂ in 𝓝[≠] (1:ℂ),actualGammaLaplace r z=
      (1/z)^((r+1:ℝ):ℂ)*(Real.Gamma (r+1):ℂ):=by
    let a:ℕ→ℝ:=fun n=>1+actualFresnelEps n
    let z:ℕ→ℂ:=fun n=>(a n:ℂ)
    have hT:Tendsto a atTop (𝓝 1):=by
      simpa [a] using (tendsto_const_nhds (x:=(1:ℝ))).add actualFresnelEps_tendsto
    have hT':Tendsto z atTop (𝓝 (1:ℂ)):=by
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hT
    have hP:Tendsto z atTop (𝓝[≠] (1:ℂ)):=by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT'
      apply Eventually.of_forall
      intro n
      change z n≠1
      have H:1<a n:=by dsimp[a];linarith [actualFresnelEps_pos n]
      intro he
      change ((a n:ℝ):ℂ)=1 at he
      have he':a n=1:=by exact_mod_cast he
      linarith
    apply hP.frequently
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    have H:0<a n:=by dsimp[a];linarith [actualFresnelEps_pos n]
    exact actualGammaLaplace_real hr H
  exact hA.eqOn_of_preconnected_of_frequently_eq hB (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ)∈U by simp [U]) hFreq hb

end
end R532
