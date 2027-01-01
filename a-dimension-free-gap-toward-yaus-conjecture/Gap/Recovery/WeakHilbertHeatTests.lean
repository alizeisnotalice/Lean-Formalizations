module

public import Gap.Recovery.WeakHeatObservation
public import Gap.Recovery.WeakHilbertDisplacements

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat
open scoped ContDiff Topology ENNReal

variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [CompleteSpace V] in
theorem fixedSpaceHeat_borel (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : Measurable F) :
    Measurable (fixedSpaceHeat n t F) := by
  let G := fun p : Amb n × Amb n => kernel n t p.1 p.2 • F p.2
  have hG : Measurable G := ((actual_heat_kernel hn).1 t ht).continuous.measurable.smul
    (hF.comp measurable_snd)
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem fixedSpaceHeat_norm_weak (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖fixedSpaceHeat n t F x‖ ≤ heatApply (kernel n) t (fun y => ‖F y‖) x := by
  unfold fixedSpaceHeat
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [heatApply,ite_eq_right ht.ne']
  apply integral_congr_ae
  exact (round_support n).mono fun y hy => by
    change ‖kernel n t x y • F y‖ = kernel n t x y * ‖F y‖
    rw [norm_smul,Real.norm_of_nonneg (kernel_positive hn ht hx hy).le]

omit [CompleteSpace V] in
/-- A true L¹ Jensen step on the two physical observation laws for a
Borel round integrable input. -/
theorem fixedSpaceHeat_observed_norm_weak (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ,‖y‖ = Real.sqrt n)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {F : Amb n → V} (hFm : Measurable F) (hF : Integrable F (round n)) :
    Integrable (fun x => ‖fixedSpaceHeat n t F x‖) (heatObservationLaw μ s) ∧
      (∫ x,‖fixedSpaceHeat n t F x‖ ∂heatObservationLaw μ s) ≤
        ∫ x,‖F x‖ ∂heatObservationLaw μ (s+t) := by
  let ν := heatObservationLaw μ s
  let : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hs
  have hν := heatObservationLaw_support μ s
  have hComp := heatObservationLaw_integral_weak hn hν ht hF.norm
  have hP : Integrable (heatApply (kernel n) t (fun y => ‖F y‖)) ν := by
    have hP' : ContDiff ℝ ∞ (heatApply (kernel n) t (fun y => ‖F y‖)) :=
      round_heatApply_smooth_integrable hn ht hF.norm
    exact (memLp_roundSupport hν hP'.continuous).integrable (by norm_num)
  have hA : ∀ᵐ x ∂ν,‖fixedSpaceHeat n t F x‖ ≤ heatApply (kernel n) t (fun y => ‖F y‖) x :=
    hν.mono fun x hx => fixedSpaceHeat_norm_weak hn ht hx
  have hI : Integrable (fun x => ‖fixedSpaceHeat n t F x‖) ν := by
    refine hP.mono' (fixedSpaceHeat_borel hn ht hFm).norm.aestronglyMeasurable (hA.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hx
  refine ⟨hI,(integral_mono_ae hI hP hA).trans_eq ?_⟩
  exact hComp.2.symm.trans (congrArg (fun m : Measure (Amb n) => ∫ x,‖F x‖ ∂m)
    (heatObservationLaw_comp hn μ hμ hs ht))

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem fixedSpaceHeat_differenceSq_weak (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : MemLp F 2 (round n)) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖F x-fixedSpaceHeat n t F x‖^2 ≤ ∫ y,kernel n t x y*‖F y-F x‖^2 ∂round n := by
  let k := fun y => kernel n t x y
  let G := fun y => F y-F x
  have hK := (kernel_slice hn ht x).continuous
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) hK.continuousOn
  have hFi := hF.integrable (by norm_num)
  have hFheat : Integrable (fun y => k y • F y) (round n) := by
    apply (hFi.norm.const_mul B).mono' (hK.aestronglyMeasurable.smul hFi.aestronglyMeasurable)
    filter_upwards [hB] with y hy
    change ‖k y • F y‖ ≤ B*‖F y‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hConst : Integrable (fun y => k y • F x) (round n) :=
    (Smoothing.round_param n).integrable (hK.smul continuous_const)
  have hEq : fixedSpaceHeat n t G x = fixedSpaceHeat n t F x-F x := by
    unfold fixedSpaceHeat
    change (∫ y,k y • (F y-F x) ∂round n) = _
    simp_rw [smul_sub]
    rw [integral_sub hFheat hConst,integral_smul_const,kernel_mass hn ht hx,one_smul]
  rw [norm_sub_rev,← hEq]
  have hG : MemLp G 2 (round n) := hF.sub (memLp_const (F x))
  have hk : Integrable k (round n) := (Smoothing.round_param n).integrable hK
  have hk₀ : 0 ≤ᵐ[round n] k :=
    (round_support n).mono fun _ hy => (kernel_positive hn ht hx hy).le
  have hj := weighted_square_jensen hk hk₀ (kernel_mass hn ht hx)
    (integrable_heatKernel_times (hG.norm.integrable (by norm_num)) hn ht x)
    (integrable_heatKernel_times (hG.integrable_norm_pow (p := 2) (by norm_num)) hn ht x)
  have hNorm := fixedSpaceHeat_norm_weak hn ht (F := G) hx
  rw [heatApply,ite_eq_right ht.ne'] at hNorm
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hj

end YauGap.Recovery
