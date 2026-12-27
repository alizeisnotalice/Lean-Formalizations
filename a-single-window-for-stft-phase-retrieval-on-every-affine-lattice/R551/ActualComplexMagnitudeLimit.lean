module
public import R551.ActualEscapingFrequencies
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

theorem actual_normalized_stft_limit {d : ℕ} (f : Space d → ℂ)
    (hf : AEStronglyMeasurable f volume) (σ : ℝ) (hm : exponentialMoment σ f)
    (x ξ : ℕ → Space d) (k : ℕ → ℕ) (v lam : Space d) (θ : ℝ)
    (hθ : 0<θ) (hθ' : θ<1/100) (hb : 6*θ≤σ) (hv : ‖v‖=1)
    (hN : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ))
    (hξ : Tendsto (fun j => ξ j+phaseGradient (x j)) atTop (𝓝 lam)) :
    Tendsto (fun j => 2*Real.exp (decay (x j)) *
      ‖actualSTFT (fun t => (explicitWindow t:ℂ)) f (x j,ξ j)‖)
      atTop (𝓝 ‖fourierLaplace f lam (slopeAngle θ • v)‖) := by
  let a := slopeAngle θ • v
  have ha : ‖a‖≤σ := by
    rw [norm_smul,Real.norm_eq_abs,hv,mul_one]
    exact (slopeAngle_small hθ hθ' (by rw [abs_of_pos hθ]; linarith)).trans (by linarith)
  have htilt := tiltedSignal_integrable hf hm ha
  obtain ⟨hξ₀,hξMinus⟩ := escape_both_frequencies x ξ lam hR hξ
  have h0 : Tendsto (fun j => chirpComponent f 0 (x j) (ξ j)) atTop (𝓝 0) := by
    have he := chirpComponent_error f hf σ hm x ξ k v θ 0 hθ hθ' hb hv hN hR hlog
    have ht := angularFourier_vanishes (tiltedSignal f a) ξ hξ₀
    have hc := he.add ht
    apply (show Tendsto (fun j => chirpComponent f 0 (x j) (ξ j) -
      fourierLaplace f (ξ j) a + fourierLaplace f (ξ j) a) atTop (𝓝 0) by
      simpa only [a,fourierLaplace,add_zero] using hc).congr
    intro j; ring
  have hMinus : Tendsto (fun j => chirpComponent f (-1) (x j) (ξ j-phaseGradient (x j))) atTop (𝓝 0) := by
    have he := chirpComponent_error f hf σ hm x (fun j => ξ j-phaseGradient (x j)) k v θ (-1)
      hθ hθ' hb hv hN hR hlog
    have ht := angularFourier_vanishes (tiltedSignal f a) (fun j => ξ j-phaseGradient (x j)) hξMinus
    have hc := he.add ht
    apply (show Tendsto (fun j => chirpComponent f (-1) (x j) (ξ j-phaseGradient (x j)) -
      fourierLaplace f (ξ j-phaseGradient (x j)) a +
        fourierLaplace f (ξ j-phaseGradient (x j)) a) atTop (𝓝 0) by
      simpa only [a,fourierLaplace,add_zero] using hc).congr
    intro j; ring
  have hPlus : Tendsto (fun j => chirpComponent f 1 (x j) (ξ j+phaseGradient (x j)))
      atTop (𝓝 (fourierLaplace f lam a)) := by
    have he := chirpComponent_error f hf σ hm x (fun j => ξ j+phaseGradient (x j)) k v θ 1
      hθ hθ' hb hv hN hR hlog
    have ht := ((angularFourier_continuous htilt).tendsto lam).comp hξ
    have hc := he.add ht
    apply (show Tendsto (fun j => chirpComponent f 1 (x j) (ξ j+phaseGradient (x j)) -
      fourierLaplace f (ξ j+phaseGradient (x j)) a +
        fourierLaplace f (ξ j+phaseGradient (x j)) a) atTop (𝓝 (fourierLaplace f lam a)) by
      simpa only [a,fourierLaplace,zero_add,Function.comp_apply] using hc).congr
    intro j; ring
  let F (j:ℕ) : ℂ := (Real.exp (decay (x j)):ℂ) *
    actualSTFT (fun t => (explicitWindow t:ℂ)) f (x j,ξ j)
  let G (j:ℕ) : ℂ := ((1/2:ℂ)*unitPhase (phase (x j))) *
    chirpComponent f 1 (x j) (ξ j+phaseGradient (x j))
  let H (j:ℕ) : ℂ := ((1/2:ℂ)*unitPhase (-phase (x j))) *
    chirpComponent f (-1) (x j) (ξ j-phaseGradient (x j))
  have hh : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := hMinus.norm.const_mul (1/2:ℝ)
    apply (show Tendsto (fun j => (1/2:ℝ)*‖chirpComponent f (-1) (x j) (ξ j-phaseGradient (x j))‖) atTop (𝓝 0) by simpa using ht).congr
    intro j; simp [H,norm_mul]
  have herror : Tendsto (fun j => F j-G j) atTop (𝓝 0) := by
    have he := (h0.const_mul (2:ℂ)).add hh
    apply (show Tendsto (fun j => 2*chirpComponent f 0 (x j) (ξ j)+H j) atTop (𝓝 0) by simpa using he).congr'
    filter_upwards [explicit_amplitude_uniform_dom x k hθ hθ' hR hlog] with j hj
    have hdom (t:Space d) := (hj t).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (norm_nonneg t)))
    have h := normalized_window_stft_integral f hf σ hm (x j) (ξ j) hdom
    change _ = F j-G j
    dsimp [F,G,H]
    rw [h]
    ring
  have hnorm : Tendsto (fun j => ‖F j‖-‖G j‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using herror.norm) (fun _ => norm_nonneg _) (fun j => ?_)
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  have hG : Tendsto (fun j => ‖G j‖) atTop (𝓝 ((1/2:ℝ)*‖fourierLaplace f lam a‖)) := by
    exact (hPlus.norm.const_mul (1/2:ℝ)).congr (fun j => by simp [G,norm_mul])
  have hF : Tendsto (fun j => ‖F j‖) atTop (𝓝 ((1/2:ℝ)*‖fourierLaplace f lam a‖)) := by
    exact (show Tendsto (fun j => ‖F j‖-‖G j‖+‖G j‖) atTop
      (𝓝 ((1/2:ℝ)*‖fourierLaplace f lam a‖)) by simpa using hnorm.add hG).congr
      (fun j => by ring)
  have hh' := hF.const_mul (2:ℝ)
  convert hh' using 1
  · ext j
    dsimp [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    ring
  · dsimp [a]
    ring

end R551
