module

public import Gap.Recovery.Section10.ActualRetainedDisplacementLaw
public import Gap.Endpoint.ActualFrequencyAverage

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit
open scoped ENNReal ContDiff NNReal Topology

namespace RecoveryGradientList

variable {n : ℕ}{ι : Type*}(L : RecoveryGradientList n ι)

local instance (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

def physicalPhaseLaw (h : ℝ) : Measure ℝ :=
  roundHeatDisplacementLaw L.indices L.weight L.T (weighted L.ρ)
    L.displacementActivation L.f h

def physicalFrequencyBracket (h freq : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ L.indices,L.weight i * ∫⁻ t,∫⁻ y,∫⁻ x,
    ENNReal.ofReal (kernel n (h*t) x y)*(L.displacementActivation i t y)^2*
    cosineDefect freq (L.f i x-L.f i y) ∂round n∂weighted L.ρ∂logTime L.T

theorem physicalPhaseLaw_mass (hn : 0<n){h : ℝ}(hh : 0<h):
    L.physicalPhaseLaw h univ = L.mass := by
  unfold physicalPhaseLaw
  have hSupp : ∀ᵐ y ∂weighted L.ρ, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le (round_support n)
  rw [roundHeatDisplacementLaw_univ hn L.indices L.weight L.T (weighted L.ρ) hSupp _ _ hh
    L.displacementActivation_measurable (fun i=>(L.f_smooth i).continuous.measurable)]
  exact L.displacement_mass_activation.symm

set_option maxHeartbeats 600000 in
theorem physicalPhaseLaw_frequency (h freq : ℝ):
    (∫⁻ z,cosineDefect freq z ∂L.physicalPhaseLaw h)=L.physicalFrequencyBracket h freq := by
  exact lintegral_heatDisplacementLaw L.indices L.weight L.T (round n) (weighted L.ρ)
    (fun t x y=>ENNReal.ofReal (kernel n t x y)) L.displacementActivation L.f h
    (measurable_round_kernel_lintegral n h) L.displacementActivation_measurable
    (fun i=>(L.f_smooth i).continuous.measurable) (cosineDefect freq)
    (measurable_cosineDefect.comp (measurable_const.prodMk measurable_id))

end RecoveryGradientList

/-- The exact M28 conclusion from the true fixed-frequency estimate in P30–31.
This is a receiver, not a proof of its still-unproved analytic hypothesis.
Unlike abstract heat laws, the event here is the native detector's actual
displacement, the initial weights and activation are from its same list. -/
theorem actual_m28_of_physical_frequency
    (n : ℕ→ℕ)(hn:∀ k,0<n k)(L:∀k,RecoveryGradientList (n k) ℕ)
    {M:ℝ≥0∞}(hM:M≠(∞:ℝ≥0∞))(hMass:∀k,(L k).mass≤M)
    {C:ℝ}(hC:0≤C)
    (hF:∀ h,0<h→h≤1/2→∀ freq:ℝ,
      limsup (fun k=>(L k).physicalFrequencyBracket h freq) atTop≤
        ENNReal.ofReal (C*h^(49/200:ℝ))):
    ∃ G≥0,∀ d>0,∀ h∈Ioc (0:ℝ) (1/2),
      limsup (fun k=>(L k).displacement d h) atTop≤ENNReal.ofReal (G*h^(49/200:ℝ)):=by
  refine ⟨2*C,by positivity,?_⟩
  let law (h:ℝ)(k:ℕ):Measure ℝ := (L k).physicalPhaseLaw h
  have hm : ∀ h,0<h→h≤1/2→∀ k,law h k univ≤M:=by
    intro h hh _ k
    exact ((L k).physicalPhaseLaw_mass (hn k) hh).le.trans (hMass k)
  have hf : ∀ h,0<h→h≤1/2→∀ freq:ℝ,
      limsup (fun k=>∫⁻ z,cosineDefect freq z ∂law h k) atTop≤
        ENNReal.ofReal (C*h^((49/100:ℝ)/2)):=by
    intro h hh hhalf freq
    simp only [law,RecoveryGradientList.physicalPhaseLaw_frequency]
    simpa only [show ((49/100:ℝ)/2)=(49/200:ℝ) by norm_num] using hF h hh hhalf freq
  have he:=tolerance_independent_heat_displacement law hM hm hf
  intro d hd h hh
  specialize he h hh.1 hh.2 d hd
  have heq (k:ℕ): (L k).displacement d h=law h k {z | d < |z|}:=
    (L k).displacement_pushforward (hn k) hh.1 d
  simpa only [←heq,show ((49/100:ℝ)/2)=(49/200:ℝ) by norm_num] using he

end YauGap.Recovery
