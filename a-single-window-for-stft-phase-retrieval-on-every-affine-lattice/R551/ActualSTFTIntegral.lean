module
public import R551.ActualSTFTExpansion
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

def chirpComponent {d : ℕ} (f : Space d → ℂ) (s : ℝ) (x ξ : Space d) :=
  angularFourier (fun t => f t*signedAmplitude s x t) ξ

theorem chirpComponent_integrable {d : ℕ} (f : Space d → ℂ)
    (hf : AEStronglyMeasurable f volume) (σ s : ℝ) (hm : exponentialMoment σ f)
    (x ξ : Space d) (hbound : ∀ t, Real.exp (decay x-decay (x-t))≤Real.exp (σ*‖t‖)) :
    Integrable (fun t => f t*signedAmplitude s x t*angularModulation ξ t) := by
  apply Integrable.mono' hm ((hf.mul (signedAmplitude_continuous _ _).aestronglyMeasurable).mul
    (angularModulation_continuous _).aestronglyMeasurable)
  filter_upwards with t
  change ‖f t*signedAmplitude s x t*angularModulation ξ t‖ ≤ _
  rw [norm_mul,norm_mul,signedAmplitude_norm,angularModulation_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _)

theorem normalized_window_stft_integral {d : ℕ} (f : Space d → ℂ)
    (hf : AEStronglyMeasurable f volume) (σ : ℝ) (hm : exponentialMoment σ f)
    (x ξ : Space d) (hbound : ∀ t, Real.exp (decay x-decay (x-t))≤Real.exp (σ*‖t‖)) :
    (Real.exp (decay x):ℂ) * actualSTFT (fun t => (explicitWindow t:ℂ)) f (x,ξ) =
      2*chirpComponent f 0 x ξ +
      ((1/2:ℂ)*unitPhase (phase x))*chirpComponent f 1 x (ξ+phaseGradient x) +
      ((1/2:ℂ)*unitPhase (-phase x))*chirpComponent f (-1) x (ξ-phaseGradient x) := by
  let A (t : Space d) := f t*signedAmplitude 0 x t*angularModulation ξ t
  let B (t : Space d) := f t*signedAmplitude 1 x t*angularModulation (ξ+phaseGradient x) t
  let C (t : Space d) := f t*signedAmplitude (-1) x t*angularModulation (ξ-phaseGradient x) t
  have ha : Integrable A := chirpComponent_integrable f hf σ 0 hm x ξ hbound
  have hb : Integrable B := chirpComponent_integrable f hf σ 1 hm x _ hbound
  have hc : Integrable C := chirpComponent_integrable f hf σ (-1) hm x _ hbound
  let c₁ := (1/2:ℂ)*unitPhase (phase x)
  let c₂ := (1/2:ℂ)*unitPhase (-phase x)
  change (Real.exp (decay x):ℂ) * (∫ t, f t*(explicitWindow (t-x):ℂ)*angularModulation ξ t) =
    2*(∫ t,A t)+c₁*(∫ t,B t)+c₂*(∫ t,C t)
  have hab : Integrable (fun t => 2*A t+c₁*B t) :=
    (ha.const_mul 2).add (hb.const_mul c₁)
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add (ha.const_mul 2) (hb.const_mul c₁)]
  rw [←integral_add hab (hc.const_mul c₂)]
  apply integral_congr_ae
  filter_upwards with t
  have he := congrArg (fun z : ℂ => f t * z) (normalized_window_expansion x ξ t)
  change (Real.exp (decay x):ℂ) * (f t * (explicitWindow (t-x):ℂ)*angularModulation ξ t) =
    2*A t+c₁*B t+c₂*C t
  dsimp only [A,B,C,c₁,c₂]
  linear_combination he

theorem chirpComponent_error {d : ℕ} (f : Space d → ℂ)
    (hf : AEStronglyMeasurable f volume) (σ : ℝ) (hm : exponentialMoment σ f)
    (x ξ : ℕ → Space d) (k : ℕ → ℕ) (v : Space d) (θ s : ℝ)
    (hθ : 0<θ) (hθ' : θ<1/100) (hb : 6*θ≤σ) (hv : ‖v‖=1)
    (hN : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ)) :
    Tendsto (fun j => chirpComponent f s (x j) (ξ j) -
      fourierLaplace f (ξ j) (slopeAngle θ • v)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ j in atTop, ∀ t, ‖signedAmplitude s (x j) t‖≤Real.exp (σ*‖t‖) := by
    filter_upwards [explicit_amplitude_uniform_dom x k hθ hθ' hR hlog] with j hj t
    rw [signedAmplitude_norm]
    exact (hj t).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  have hθabs : |slopeAngle θ|≤5*θ :=
    slopeAngle_small hθ hθ' (by rw [abs_of_pos hθ]; linarith)
  have hB (t:Space d) : ‖(Real.exp (slopeAngle θ*⟪v,t⟫):ℂ)‖≤Real.exp (σ*‖t‖) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have h1 : |⟪v,t⟫| ≤ ‖t‖ := by
      simpa [hv,Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) v t
    calc slopeAngle θ*⟪v,t⟫ ≤ |slopeAngle θ*⟪v,t⟫| := le_abs_self _
      _ ≤ 5*θ*‖t‖ := by rw [abs_mul]; gcongr
      _ ≤ σ*‖t‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have ht := modulated_l1_difference f hf (fun j => signedAmplitude s (x j))
    (fun t => (Real.exp (slopeAngle θ*⟪v,t⟫):ℂ))
    (fun j => signedAmplitude_continuous _ _) (by fun_prop) σ hm hbound hB
    (fun t => signedAmplitude_limit x k v t θ s hN hR hlog) ξ
  have heq : tiltedSignal f (slopeAngle θ • v) = fun t => f t*(Real.exp (slopeAngle θ*⟪v,t⟫):ℂ) := by
    funext t
    simp [tiltedSignal,real_inner_smul_left]
  simpa only [chirpComponent,fourierLaplace,heq] using ht

end R551
