module

public import Gap.Recovery.DisplacementNear
public import Gap.Recovery.SupportedHeatTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Metric
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- Observe an ambient two-point function under the actual scalar heat pair. -/
def pairHeat (n : ℕ) (t : ℝ) (F : Amb n → Amb n → ℝ) (r : ℝ) (y : Amb n) : ℝ :=
  ∫ x, kernel n (r*t) y x * F y x ∂round n

theorem pairHeat_measurable (n : ℕ) (t : ℝ) {F : Amb n → Amb n → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × Amb n => pairHeat n t F p.1 p.2) := by
  let f : (ℝ × Amb n) × Amb n → ℝ := fun p =>
    kernel n (p.1.1*t) p.1.2 p.2 * F p.1.2 p.2
  have hk : Measurable (fun p : (ℝ × Amb n) × Amb n => kernel n (p.1.1*t) p.1.2 p.2) :=
    (measurable_round_kernel n).comp
      ((measurable_fst.fst.mul_const t).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hfm : Measurable f := hk.mul (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  exact hfm.stronglyMeasurable.integral_prod_right'.measurable

theorem pairHeat_abs_le (hn : 0 < n) {t r : ℝ} (hrt : 0 < r*t) {y : Amb n}
    (hy : ‖y‖ = Real.sqrt (n : ℝ)) {F : Amb n → Amb n → ℝ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hBound : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |F y x| ≤ B) :
    |pairHeat n t F r y| ≤ B := by
  have hf : Measurable (F y) := hF.comp (measurable_const.prodMk measurable_id)
  have hfi : Integrable (F y) (round n) :=
    (bounded_round_measurable_toLp hf hBound).integrable (by norm_num)
  let k := kernel n (r*t) y
  have hi : Integrable (fun x => k x * F y x) (round n) :=
    integrable_heatKernel_times hfi hn hrt y
  have hi' := (round_integrable_of_continuous (kernel_slice hn hrt y).continuous).mul_const B
  have h := integral_mono_ae hi.norm hi' ((round_support n).mono fun x hx => by
    change |k x * F y x| ≤ k x*B
    have hk : 0 ≤ k x := (kernel_positive hn hrt hy hx).le
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hBound x hx) hk)
  rw [integral_mul_const, kernel_mass hn hrt hy, one_mul] at h
  unfold pairHeat
  exact (norm_integral_le_integral_norm _).trans h

theorem pairHeat_integrable (hn : 0 < n) (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) {F : Amb n → Amb n → ℝ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hBound : ∀ y x, ‖y‖ = Real.sqrt (n : ℝ) → ‖x‖ = Real.sqrt (n : ℝ) →
      |F y x| ≤ B) :
    Integrable (fun p : ℝ × Amb n => pairHeat n t F p.1 p.2)
      ((volume.restrict (Ioc h (2*h))).prod μ) := by
  let ν := volume.restrict (Ioc h (2*h))
  have hν : IsFiniteMeasure ν :=
    ⟨by rw [show ν Set.univ = volume (Ioc h (2*h)) by simp [ν]]
        exact measure_Ioc_lt_top⟩
  have hP : ∀ᵐ p : ℝ × Amb n ∂ν.prod μ,
      p ∈ (Ioc h (2*h)) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)} := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Ioc.prod (isClosed_eq continuous_norm continuous_const).measurableSet)).2
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hμ.mono fun y hy =>
      show (r,y) ∈ Ioc h (2*h) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)} from ⟨hr,hy⟩
  apply Integrable.of_bound (pairHeat_measurable n t hF).aestronglyMeasurable B
  exact hP.mono fun _ hp => pairHeat_abs_le hn (mul_pos (hh.trans hp.1.1) ht) hp.2 hF
    (fun x hx => hBound _ x hp.2 hx)

theorem nearDisplacement_pair_measurable {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (d : ℝ) :
    Measurable (fun p : Amb n × Amb n => nearDisplacementGradient f d (f p.1) p.2) := by
  let S := {p : Amb n × Amb n | |f p.2 - f p.1| ≤ d}
  have hS : MeasurableSet S :=
    measurableSet_le (((hf.continuous.comp continuous_snd).sub
      (hf.continuous.comp continuous_fst)).abs.measurable) measurable_const
  exact (((contDiff_gradS hf).continuous.comp continuous_snd).norm.pow 2).measurable.indicator hS

/-- The averaged narrow-displacement estimate with a genuine finite starting
measure whose centre value varies with the starting point. -/
theorem narrow_displacement_heat_average {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < n →
      ∀ (μ : Measure (Amb n)) [IsFiniteMeasure μ],
      (∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) →
      ∀ {f ρ b : Amb n → ℝ}, ContDiff ℝ ∞ f → Continuous ρ → Continuous b →
      (∀ᵐ y ∂μ, f y ∈ Icc c C) →
      ∀ (s t h : ℝ), 0 < s → 0 < t → 0 < h →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * b x = -s * lapS f x) →
      ∀ (d : ℝ), 0 < d → d < c/8 →
      t * (∫ r in h..2*h, ∫ y, pairHeat n t (fun y => nearDisplacementGradient f d (f y)) r y ∂μ) ≤
        2*K*d*(μ Set.univ).toReal + (K*d*t) *
          ∫ r in h..2*h, ∫ y, pairHeat n t (fun _ => displacementRangeError f ρ b s c C) r y ∂μ := by
  obtain ⟨K,hK,hEst⟩ := narrow_displacement_heat_bound hc hC
  refine ⟨K,hK,?_⟩
  intro n hn μ hFinite hμ f ρ b hf hρ hb hAmp s t h hs ht hh hCharge d hd hd'
  let N := pairHeat n t (fun y => nearDisplacementGradient f d (f y))
  let E := pairHeat n t (fun _ => displacementRangeError f ρ b s c C)
  let ν := volume.restrict (Ioc h (2*h))
  let P := fun x => ‖gradS f x‖ ^ 2 + |ρ x*b x|/s
  have hP : Continuous P := ((contDiff_gradS hf).continuous.norm.pow 2).add
    ((hρ.mul hb).abs.div_const s)
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hP.continuousOn
  have hIntN : Integrable (Function.uncurry N) (ν.prod μ) :=
    pairHeat_integrable hn hμ ht hh (F := fun y => nearDisplacementGradient f d (f y))
      (nearDisplacement_pair_measurable hf d) (B := B)
      (fun y x _ hx => by
        have hBx := hB x (mem_sphere_zero_iff_norm.mpr hx)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ P x)] at hBx
        unfold nearDisplacementGradient
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
          apply le_trans _ hBx
          exact le_add_of_nonneg_right (by positivity)
        · rw [abs_zero]
          exact (show 0 ≤ P x by positivity).trans hBx)
  have hMeasE : Measurable (displacementRangeError f ρ b s c C) := by
    let A := {x : Amb n | f x ∈ Icc (c/2) (2*C)}
    have hA : MeasurableSet A := measurableSet_Icc.preimage hf.continuous.measurable
    have hEq : displacementRangeError f ρ b s c C = A.indicator P := by
      funext x
      by_cases hx : f x ∈ Icc (c/2) (2*C)
      · rw [indicator_of_mem (show x ∈ A from hx)]
        simp [displacementRangeError,hx,P]
      · rw [indicator_of_notMem (show x ∉ A from hx)]
        simp [displacementRangeError,hx]
    rw [hEq]
    exact hP.measurable.indicator hA
  have hIntE : Integrable (Function.uncurry E) (ν.prod μ) :=
    pairHeat_integrable hn hμ ht hh (F := fun _ => displacementRangeError f ρ b s c C)
      (hMeasE.comp measurable_snd) (B := B)
      (fun _ x _ hx => by
        have hBx := hB x (mem_sphere_zero_iff_norm.mpr hx)
        rw [Real.norm_eq_abs] at hBx
        unfold displacementRangeError
        split_ifs
        · exact hBx
        · rw [abs_zero]
          exact (abs_nonneg (P x)).trans hBx)
  have hh' : h ≤ 2*h := by linarith only [hh]
  simp only [intervalIntegral.integral_of_le hh']
  change t*(∫ r, ∫ y, N r y ∂μ ∂ν) ≤
    2*K*d*(μ Set.univ).toReal + (K*d*t)*(∫ r, ∫ y, E r y ∂μ ∂ν)
  rw [integral_integral_swap hIntN, integral_integral_swap hIntE,
    ← integral_const_mul, ← integral_const_mul]
  let A := fun y => t*∫ r, N r y ∂ν
  let B' := fun y => (K*d*t)*∫ r, E r y ∂ν
  have hIntA : Integrable A μ := (hIntN.swap.integral_prod_left).const_mul t
  have hIntB' : Integrable B' μ := (hIntE.swap.integral_prod_left).const_mul (K*d*t)
  have hpoint : ∀ᵐ y ∂μ, A y ≤ 2*K*d+B' y := by
    filter_upwards [hμ,hAmp] with y hy hz
    have hEq {F : Amb n → ℝ} :
        (∫ r, pairHeat n t (fun _ => F) r y ∂ν) =
          ∫ r, heatApply (kernel n) (r*t) F y ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := h) (b := 2*h))] with r hr
      unfold pairHeat
      rw [heatApply, ite_eq_right (mul_pos (hh.trans hr.1) ht).ne']
    have hN := hEq (F := nearDisplacementGradient f d (f y))
    change (∫ r, N r y ∂ν) = _ at hN
    have hE := hEq (F := displacementRangeError f ρ b s c C)
    change (∫ r, E r y ∂ν) = _ at hE
    dsimp only [A,B']
    rw [hN,hE, ← intervalIntegral.integral_of_le hh', ← intervalIntegral.integral_of_le hh']
    exact hEst n hn hf hρ hb s t h hs ht hh hCharge d hd hd' (f y) hz y hy
  change (∫ y, A y ∂μ) ≤ _ + ∫ y, B' y ∂μ
  have hm := integral_mono_ae hIntA ((integrable_const (2*K*d)).add hIntB') hpoint
  change (∫ y, A y ∂μ) ≤ ∫ y, 2*K*d+B' y ∂μ at hm
  rw [integral_add (integrable_const (2*K*d)) hIntB', integral_const, smul_eq_mul] at hm
  simpa only [measureReal_def, mul_comm ((μ Set.univ).toReal)] using hm

end YauGap.Recovery
