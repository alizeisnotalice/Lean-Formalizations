module

public import Gap.Recovery.WeakDisplacementTrace
public import Gap.Recovery.ClippedDisagreement

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Heat Endpoint Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The same physical cutoff displacement estimate holds for a closed
scalar H¹ jet. The exact plateau conditions need only hold almost
everywhere under the corresponding physical laws. -/
theorem observed_cutoff_disagreement_mass_weak (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) (hAc : μ ≪ round n)
    {β ψ : Amb n → ℝ} {dψ : Amb n → Amb n} (hψ : VolumeHOne ψ dψ)
    (hStart : ∀ᵐ y ∂μ, ψ y = 1)
    (hCut : ∀ᵐ x ∂round n, β x ≠ 1 → ψ x = 0)
    {D γ q : ℝ} (hD : 0 ≤ D) (hγ : γ < 1) (hq : 0 < q)
    (hDens : ∀ l > 0, l ≤ q → ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y,kernel n l y x ∂μ) ≤ D*l^(-γ)) :
    (heatObservationLaw μ q).real {x | β x ≠ 1} ≤
      (2+2/(1-(2:ℝ)^(-((1-γ)/2)))^2)*D*q^(1-γ)*(∫ x,‖dψ x‖^2 ∂round n) := by
  let v := round n
  let ν := heatObservationLaw μ q
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  let G := fun x => (ψ x-1)^2
  let d := fun x => ∫ y,kernel n q y x ∂μ
  obtain ⟨hI,hR⟩ := round_heat_displacement_trace_weak hn hμ hAc hψ hD hγ hq le_rfl hDens
  have hEq : (fun p : Amb n × Amb n => kernel n q p.1 p.2*(ψ p.2-ψ p.1)^2) =ᵐ[μ.prod v]
      fun p => kernel n q p.1 p.2*G p.2 :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := v)).ae hStart).mono fun p hp => by
      simp only [G,hp]
  have hPair : Integrable (fun p : Amb n × Amb n => kernel n q p.1 p.2*G p.2) (μ.prod v) :=
    hI.congr hEq
  have hdM : Measurable d :=
    ((actual_heat_kernel hn).1 q hq).continuous.measurable.stronglyMeasurable.integral_prod_left'.measurable
  have hd₀ : ∀ᵐ x ∂v, 0 ≤ d x := (round_support n).mono fun x hx =>
    integral_nonneg_of_ae (hμ.mono fun y hy => (kernel_positive hn hq hy hx).le)
  have hνDom : ν ≤ ENNReal.ofReal (D*q^(-γ)) • v := by
    rw [← withDensity_const]
    apply withDensity_mono
    exact (round_support n).mono fun x hx => ENNReal.ofReal_le_ofReal (hDens q hq le_rfl x hx)
  have hG : Integrable G ν :=
    ((hψ.1.sub (memLp_const (1:ℝ))).integrable_sq).of_measure_le_smul ENNReal.ofReal_ne_top hνDom
  have hAi : {x | β x ≠ 1} ≤ᵐ[ν] {x | 1 ≤ G x} := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hCut] with x hx hβx
    change 1 ≤ (ψ x-1)^2
    rw [hx hβx]
    norm_num
  have hM := ENNReal.toReal_mono (measure_ne_top ν {x | 1 ≤ G x}) (measure_mono_ae hAi)
  have hMG := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := G)
    (Eventually.of_forall fun _ => sq_nonneg _) hG 1
  rw [one_mul] at hMG
  have hInt : (∫ x,G x ∂ν) = ∫ p : Amb n × Amb n,kernel n q p.1 p.2*G p.2 ∂μ.prod v := by
    rw [integral_prod_symm _ hPair]
    change (∫ x,G x ∂v.withDensity (fun x => ENNReal.ofReal (d x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hdM.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [integral_mul_const]
    exact integral_congr_ae (hd₀.mono fun x hx => by
      change (ENNReal.ofReal (d x)).toReal • G x = d x*G x
      rw [ENNReal.toReal_ofReal hx,smul_eq_mul])
  rw [← integral_congr_ae hEq,integral_prod _ hI] at hInt
  exact hM.trans (hMG.trans (hInt.le.trans hR))

end YauGap.Recovery
