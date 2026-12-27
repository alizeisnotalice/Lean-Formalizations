module
public import R551.ActualModulationLimit
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

def scaledAmplitude {d : ℕ} (x t : Space d) : ℂ :=
  (Real.exp (decay x-decay (x-t)):ℂ)

def phaseError {d : ℕ} (x t : Space d) : ℝ :=
  phase (x-t)-phase x+⟪phaseGradient x,t⟫

def signedAmplitude {d : ℕ} (s : ℝ) (x t : Space d) : ℂ :=
  scaledAmplitude x t * unitPhase (s*phaseError x t)

theorem scaledAmplitude_continuous {d : ℕ} (x : Space d) :
    Continuous (scaledAmplitude x) := by
  have hd := (decay_temperate (d:=d)).1.continuous
  unfold scaledAmplitude
  fun_prop

theorem signedAmplitude_continuous {d : ℕ} (s : ℝ) (x : Space d) :
    Continuous (signedAmplitude s x) := by
  have hc := scaledAmplitude_continuous x
  have hp := (phase_temperate (d:=d)).1.continuous
  have he : Continuous (phaseError x) := by unfold phaseError; fun_prop
  unfold signedAmplitude
  exact hc.mul (unitPhase_continuous.comp (continuous_const.mul he))

@[simp] theorem signedAmplitude_norm {d : ℕ} (s : ℝ) (x t : Space d) :
    ‖signedAmplitude s x t‖ = Real.exp (decay x-decay (x-t)) := by
  rw [signedAmplitude,norm_mul,unitPhase_norm,mul_one,scaledAmplitude,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]

theorem signedAmplitude_limit {d : ℕ} (x : ℕ → Space d)
    (k : ℕ → ℕ) (v t : Space d) (θ s : ℝ)
    (hN : Tendsto (fun j => (radius (x j))⁻¹ • x j) atTop (𝓝 v))
    (hR : Tendsto (fun j => radius (x j)) atTop atTop)
    (hlog : Tendsto (fun j => Real.log (radius (x j))-2*Real.pi*k j) atTop (𝓝 θ)) :
    Tendsto (fun j => signedAmplitude s (x j) t)
      atTop (𝓝 (↑(Real.exp (slopeAngle θ*⟪v,t⟫)) : ℂ)) := by
  have ha := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (explicit_amplitude_limit x k v t θ hN hR hlog)
  have hp := ray_phase_error_limit x t hR
  have hp' : Tendsto (fun j => unitPhase (s*phaseError (x j) t)) atTop (𝓝 1) := by
    have hh : Tendsto (fun j => s*phaseError (x j) t) atTop (𝓝 0) := by
      simpa [phaseError] using tendsto_const_nhds.mul hp
    have hz : unitPhase 0=1 := by simp [unitPhase]
    have hh' := (unitPhase_continuous.tendsto 0).comp hh
    rw [hz] at hh'
    exact hh'.congr (fun j => rfl)
  simpa [signedAmplitude,scaledAmplitude] using ha.mul hp'

theorem normalized_window_expansion {d : ℕ} (x ξ t : Space d) :
    (Real.exp (decay x):ℂ) * (explicitWindow (t-x):ℂ) * angularModulation ξ t =
      2 * (signedAmplitude 0 x t*angularModulation ξ t) +
      (1/2:ℂ)*unitPhase (phase x)*
        (signedAmplitude 1 x t*angularModulation (ξ+phaseGradient x) t) +
      (1/2:ℂ)*unitPhase (-phase x)*
        (signedAmplitude (-1) x t*angularModulation (ξ-phaseGradient x) t) := by
  have he : explicitWindow (t-x)=explicitWindow (x-t) := by
    rw [←explicitWindow_neg (t-x),neg_sub]
  rw [he]
  have hc : (Real.cos (phase (x-t)):ℂ) =
      (unitPhase (phase (x-t))+unitPhase (-phase (x-t)))/2 := by
    rw [Complex.ofReal_cos,Complex.cos]
    unfold unitPhase
    congr 2
    congr 1
    push_cast
    ring
  have hplus :
      unitPhase (phase x) * unitPhase (phaseError x t) *
        angularModulation (phaseGradient x) t = unitPhase (phase (x-t)) := by
    rw [angularModulation_eq_phase,←unitPhase_add,←unitPhase_add]
    congr 1
    unfold phaseError; ring
  have hminus :
      unitPhase (-phase x) * unitPhase (-phaseError x t) *
        angularModulation (-phaseGradient x) t = unitPhase (-phase (x-t)) := by
    rw [angularModulation_eq_phase,inner_neg_left,←unitPhase_add,←unitPhase_add]
    congr 1
    unfold phaseError; ring
  have hzero : unitPhase (0:ℝ)=1 := by simp [unitPhase]
  rw [show ξ-phaseGradient x = ξ+(-phaseGradient x) by abel]
  simp only [signedAmplitude,zero_mul,one_mul,neg_one_mul,hzero,mul_one,
    angularModulation_add]
  rw [show (explicitWindow (x-t):ℂ) =
    (Real.exp (-decay (x-t)):ℂ)*(2+(Real.cos (phase (x-t)):ℂ)) by
      simp [explicitWindow]]
  rw [hc]
  have hscale : (Real.exp (decay x):ℂ)*(Real.exp (-decay (x-t)):ℂ)=scaledAmplitude x t := by
    rw [←Complex.ofReal_mul,←Real.exp_add]; rfl
  rw [show (Real.exp (decay x):ℂ)*((Real.exp (-decay (x-t)):ℂ)*
    (2+(unitPhase (phase (x-t))+unitPhase (-phase (x-t)))/2)) =
      scaledAmplitude x t*(2+(unitPhase (phase (x-t))+unitPhase (-phase (x-t)))/2) by
        rw [←mul_assoc,hscale]]
  rw [←hplus,←hminus]
  ring

end R551
