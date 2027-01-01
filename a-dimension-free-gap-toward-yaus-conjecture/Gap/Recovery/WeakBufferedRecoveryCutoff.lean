module

public import Gap.Recovery.WeakBufferedCutoffJet
public import Gap.Recovery.WeakRecoveryCutoffBracket
public import Gap.Recovery.RecoveryDetectorLoss

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

/-- The genuine buffered cutoff probability estimate in the joint
bracket holds for bounded weak H¹ cutoffs and their physical jets. -/
theorem bufferedDetectorCutoff_observation_mass_weak_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (hn : 0 < n) (ι : Type*)
      [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
      (L : RecoveryGradientList n ι) (ψ : ι → ℝ → Amb n → ℝ) (dψ : ι → ℝ → Amb n → Amb n),
      (∀ i,Measurable (Function.uncurry (ψ i))) →
      (∀ i,Measurable (Function.uncurry (dψ i))) →
      (∀ i t,VolumeHOne (ψ i t) (dψ i t)) →
      (∀ i t,∀ᵐ x ∂round n,ψ i t x ∈ Icc (0:ℝ) 1) →
      (∀ i ∈ L.indices,∀ᵐ t ∂logTime L.T,∀ᵐ y ∂L.patch i t,ψ i t y = 1) →
      ∀ {h u D B : ℝ}, 0 < h → 0 < u → 0 ≤ D → 0 ≤ B →
      recoveryBracket L.indices L.weight L.T (fun i t => ENNReal.ofReal (L.s*(∫ x,‖dψ i t x‖^2 ∂round n))) ≤
        ENNReal.ofReal B →
      (∀ i ∈ L.indices,∀ᵐ t ∂logTime L.T,∀ l ∈ Ioc 0 (u*(2*h)*t),
        ∀ x,‖x‖ = Real.sqrt n → (∫ y,kernel n l y x ∂L.patch i t) ≤ D*(L.s/t)*(t/l)^(51/100 : ℝ)) →
      L.observationLaw h u (detectorCutoffBad ψ) ≤ ENNReal.ofReal (K*D*(u*(2*h))^(49/100 : ℝ)*B) := by
  obtain ⟨K₀,hK₀,hD₀⟩ := detectorCutoffProfile_derivative_bound
  let C := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*K₀^2,mul_nonneg hC (sq_nonneg K₀),?_⟩
  intro n hn ι iM iC iS L ψ dψ hψm hdψm hψ hBox hAt h u D B hh hu hD hB hCost hHeat
  let α := fun i t => detectorBufferedCutoff 2 (ψ i t)
  let ζ := fun i t => detectorBufferedCutoff 3 (ψ i t)
  let dζ := fun i t x => deriv (detectorCutoffProfile 3) (ψ i t x) • dψ i t x
  have hαm (i : ι) : Measurable (Function.uncurry (α i)) :=
    (detectorCutoffProfile_smooth 2).continuous.measurable.comp (hψm i)
  have hζj (i : ι) (t : ℝ) : VolumeHOne (ζ i t) (dζ i t) :=
    detectorBufferedCutoff_weak_jet 3 (hψ i t) (hBox i t)
  have hProfile : ContDiff ℝ ((∞ : ℕ∞ω)+1) (detectorCutoffProfile 3) := by
    simpa using detectorCutoffProfile_smooth 3
  have hDeriv : Continuous (deriv (detectorCutoffProfile 3)) := hProfile.deriv'.continuous
  have hdζm (i : ι) : Measurable (Function.uncurry (dζ i)) :=
    (hDeriv.measurable.comp (hψm i)).smul (hdψm i)
  let E := fun i t => ENNReal.ofReal (L.s*(∫ x,‖dψ i t x‖^2 ∂round n))
  let F := fun i t => ENNReal.ofReal (L.s*(∫ x,‖dζ i t x‖^2 ∂round n))
  have hEm (i : ι) : Measurable (E i) :=
    ((((hdψm i).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable).const_mul L.s).ennreal_ofReal
  have hFm (i : ι) : Measurable (F i) :=
    ((((hdζm i).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable).const_mul L.s).ennreal_ofReal
  have hFE : recoveryBracket L.indices L.weight L.T F ≤ ENNReal.ofReal (K₀^2*B) := by
    have he : recoveryBracket L.indices L.weight L.T F ≤
        recoveryBracket L.indices L.weight L.T (fun i t => ENNReal.ofReal (K₀^2)*E i t) := by
      apply recoveryBracket_mono_ae
      intro i hi
      apply ae_of_all
      intro t
      change F i t ≤ ENNReal.ofReal (K₀^2)*E i t
      unfold F E
      rw [← ENNReal.ofReal_mul (sq_nonneg K₀)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm (K₀^2) L.s]
      apply mul_le_mul_of_nonneg_left _ L.scale_pos.le
      rw [← integral_const_mul]
      refine integral_mono ((hζj i t).2.1.integrable_norm_pow (p := 2) (by norm_num))
        (((hψ i t).2.1.integrable_norm_pow (p := 2) (by norm_num)).const_mul (K₀^2)) ?_
      intro x
      dsimp only [dζ]
      rw [norm_smul,Real.norm_eq_abs,← mul_pow]
      have hAbs : |deriv (detectorCutoffProfile 3) (ψ i t x)| * ‖dψ i t x‖ ≤ K₀ * ‖dψ i t x‖ :=
        mul_le_mul_of_nonneg_right (hD₀ 3 (ψ i t x)) (norm_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hAbs 2
    rw [recoveryBracket_const_mul _ _ _ (F := E) (fun i _ => hEm i)] at he
    rw [ENNReal.ofReal_mul (sq_nonneg K₀)]
    exact he.trans (mul_le_mul_of_nonneg_left hCost bot_le)
  have hOb := L.observationLaw_cutoff_mass_weak_le hn hh hu hD α ζ dζ hαm hζj (fun i _ => hFm i)
    (fun i hi => (hAt i hi).mono fun _ ht => ht.mono fun y hy =>
      detectorBufferedCutoff_one (d := 3) (x := y) (by rw [hy]; norm_num))
    (fun i _ => ae_of_all _ fun t => ae_of_all _ fun x hx => detectorBufferedCutoff_witness hx) hHeat
  change _ ≤ ENNReal.ofReal (C*K₀^2*D*(u*(2*h))^(49/100 : ℝ)*B)
  refine hOb.trans ((mul_le_mul_of_nonneg_left hFE bot_le).trans_eq ?_)
  have hC' : 0 ≤ C*D*(u*(2*h))^(49/100 : ℝ) := by positivity
  rw [← ENNReal.ofReal_mul hC']
  congr 1
  ring

end RecoveryGradientList

end YauGap.Recovery
