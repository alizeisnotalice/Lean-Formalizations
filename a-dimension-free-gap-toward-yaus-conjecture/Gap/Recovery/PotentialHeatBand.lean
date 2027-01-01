module

public import Gap.Recovery.WeightedSourceHeat
public import Gap.Endpoint.WeakRoundChain
public import Gap.Moving.MovingHeatJets
public import Gap.Moving.SpatialTimeTransport

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Moving Endpoint Metric InnerProductSpace
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- Genuine spatial jets of heat on a compact positive-time interval. -/
theorem actual_heat_spatial_jets_on (hn : 0 < n) {a b : ℝ} (ha : 0 < a)
    {f : Amb n → ℝ} (hf : Continuous f) :
    let D := (univ : Set (Amb n)) ×ˢ Icc a b
    ContinuousOn (fun p : Amb n × ℝ => heatApply (kernel n) p.2 f p.1) D ∧
    ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (heatApply (kernel n) p.2 f) p.1) D := by
  let ρ := fun _ : Amb n => (1 : ℝ)
  let τ := weighted ρ
  have hτ : τ = round n := weighted_one_eq_round n
  let _ : IsProbabilityMeasure τ := (isotropic_round_smoothPair hn).2.2.1.1
  have hSupp : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt (n : ℝ) := by rw [hτ]; exact round_support n
  let hfLp := memLp_roundSupport hSupp hf
  let F := hfLp.toLp f
  have hJets := moving_heat_spatial_jets (U := b) hn (isotropic_round_smoothPair hn) ha
    (F := fun _ => F) continuousOn_const
  have hEq (r : ℝ) (hr : a ≤ r) :
      stressHeatApply τ F r = heatApply (kernel n) r f := by
    have hr' : 0 < r := ha.trans_le hr
    funext x
    rw [stressHeatApply,heatApply,ite_eq_right hr'.ne',← hτ]
    apply integral_congr_ae
    exact hfLp.coeFn_toLp.mono fun y hy => congrArg (kernel n r x y * ·) hy
  exact ⟨hJets.1.congr (fun p hp => congrFun (hEq p.2 hp.2.1).symm p.1),
    hJets.2.1.congr (fun p hp => by
      change fderiv ℝ (heatApply (kernel n) p.2 f) p.1 = fderiv ℝ (stressHeatApply τ F p.2) p.1
      rw [hEq p.2 hp.2.1])⟩

/-- Gradient of a positive-time heat annulus is the literal vector integral
of the heat gradient, with no limit or regularity assertion at time zero. -/
theorem round_annular_heat_gradient (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (fun y => ∫ r in a..b, heatApply (kernel n) r f y) x =
      ∫ r in a..b, gradS (heatApply (kernel n) r f) x := by
  have hJets := actual_heat_spatial_jets_on (b := b) hn ha hf.continuous
  exact roundGrad_time_integral hab
    (fun r hr => ((heat_solves hn hf).2.1 r (ha.trans_le hr.1)).differentiable (by simp))
    hJets.1 hJets.2 x

/-- The gradient integrand varies jointly on the genuine heat annulus. -/
theorem round_annular_heat_gradient_continuous (hn : 0 < n) {a b : ℝ} (ha : 0 < a)
    {f : Amb n → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p : Amb n × ℝ => gradS (heatApply (kernel n) p.2 f) p.1)
      (univ ×ˢ Icc a b) := by
  let L := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  exact (contDiff_proj.continuous.comp_continuousOn continuousOn_fst).clm_apply
    (L.continuous.comp_continuousOn (actual_heat_spatial_jets_on (b := b) hn ha hf).2)

/-- Push the observation measure through the actual round scalar heat. -/
def heatObservationLaw (μ : Measure (Amb n)) (r : ℝ) : Measure (Amb n) :=
  (round n).withDensity (fun x => ENNReal.ofReal (∫ y, kernel n r y x ∂μ))

theorem heatObservationLaw_support (μ : Measure (Amb n)) (r : ℝ) :
    ∀ᵐ x ∂heatObservationLaw μ r, ‖x‖ = Real.sqrt (n : ℝ) :=
  (withDensity_absolutelyContinuous _ _).ae_le (round_support n)

theorem heatObservationLaw_finite (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (heatObservationLaw μ r) :=
  isFiniteMeasure_withDensity_ofReal ((supported_heat_prod_integrable hμ
    ((actual_heat_kernel hn).1 r hr).continuous).integral_prod_right).2

theorem heatObservationLaw_integral (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {r : ℝ} (hr : 0 < r)
    {f : Amb n → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂heatObservationLaw μ r) =
      ∫ y, heatApply (kernel n) r f y ∂μ := by
  let d := fun x => ∫ y, kernel n r y x ∂μ
  have hd : Measurable d :=
    ((actual_heat_kernel hn).1 r hr).continuous.measurable.stronglyMeasurable.integral_prod_left'.measurable
  have hd₀ : ∀ᵐ x ∂round n, 0 ≤ d x := (round_support n).mono fun x hx =>
    integral_nonneg_of_ae (hμ.mono fun y hy => (kernel_positive hn hr hy hx).le)
  rw [integral_heat_on_supported_eq_density hn hμ hf hr, heatObservationLaw]
  change (∫ x, f x ∂(round n).withDensity (fun x => ENNReal.ofReal (d x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hd₀.mono fun x hx => by
    change (ENNReal.ofReal (d x)).toReal • f x = d x*f x
    rw [ENNReal.toReal_ofReal hx,smul_eq_mul])

set_option maxHeartbeats 800000 in
/-- Time-averaging the annular primitive preserves the true observed
gradient square bound with the squared interval length. -/
theorem heat_gradient_band_square (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ν : Measure (Amb n)) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {Q : ℝ}
    (hSlice : ∀ t ∈ Icc a b, (∫ x, ‖gradS (heatApply (kernel n) t f) x‖^2 ∂ν) ≤ Q) :
    (∫ x, ‖gradS (fun y => ∫ t in a..b, heatApply (kernel n) t f y) x‖^2 ∂ν)
      ≤ (b-a)^2*Q := by
  let κ := volume.restrict (Ioc a b)
  let T := Icc a b
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  let G := fun (x : Amb n) (t : ℝ) => gradS (heatApply (kernel n) (max a (min b t)) f) x
  have hGc : Continuous (Function.uncurry G) := by
    have hC := round_annular_heat_gradient_continuous (b := b) hn ha hf.continuous
    let m := fun p : Amb n × ℝ => (p.1,max a (min b p.2))
    have hm : Continuous m := continuous_fst.prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
    have hmap : MapsTo m Set.univ ((Set.univ : Set (Amb n)) ×ˢ Icc a b) :=
      fun p _ => ⟨mem_univ _,le_max_left _ _,max_le hab (min_le_left _ _)⟩
    have he := hC.comp hm.continuousOn hmap
    exact continuousOn_univ.mp he
  have hκ : IsFiniteMeasure κ := ⟨by
    change volume.restrict (Ioc a b) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  have hGeq (x : Amb n) (t : ℝ) (ht : t ∈ T) :
      G x t = gradS (heatApply (kernel n) t f) x := by
    unfold G
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hGInt (x : Amb n) :
      (∫ t, G x t ∂κ) =
        gradS (fun y => ∫ t in a..b, heatApply (kernel n) t f y) x := by
    rw [round_annular_heat_gradient hn ha hab hf,intervalIntegral.integral_of_le hab]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht => hGeq x t ⟨ht.1.le,ht.2⟩)
  have hκT : ∀ᵐ t ∂κ, t ∈ T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le,ht.2⟩
  have hGIntLp (x : Amb n) : MemLp (G x) 2 κ := by
    let m : ℝ → Amb n × ℝ := fun t => (x,t)
    have hm : Continuous m := (continuous_const (y := x)).prodMk continuous_id
    have he : Continuous ((Function.uncurry G) ∘ m) := hGc.comp hm
    have hC : Continuous (G x) := by
      simpa only [Function.comp_def, Function.uncurry, m] using he
    obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hC.continuousOn
    exact MemLp.of_bound hC.aestronglyMeasurable R (hκT.mono hR)
  have hJensen (x : Amb n) : ‖∫ t, G x t ∂κ‖^2 ≤ (b-a)*(∫ t, ‖G x t‖^2 ∂κ) := by
    have hC := integral_abs_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ) (μ := κ) (p := 2))
      (hGIntLp x).norm
    simp only [abs_one,abs_of_nonneg (norm_nonneg _),one_mul,one_pow] at hC
    have hSq := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hC) 2
    have h₁ : (∫ _ : ℝ, (1 : ℝ) ∂κ) = b-a := by
      rw [integral_const,smul_eq_mul,mul_one]
      change (volume.restrict (Ioc a b)).real Set.univ = b-a
      rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hab]
    rw [h₁,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hab),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hSq
    exact hSq
  let H := fun p : Amb n × ℝ => ‖G p.1 p.2‖^2
  have hHc : Continuous H := hGc.norm.pow 2
  have hs : MeasurableSet S := isClosed_sphere.measurableSet
  have hνS : ∀ᵐ x ∂ν, x ∈ S := hν.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  have hPairSupp : ∀ᵐ p ∂ν.prod κ, p ∈ S ×ˢ T :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hs.prod measurableSet_Icc)).2
      (hνS.mono fun x hx => hκT.mono fun t ht => show (x,t) ∈ S ×ˢ T from ⟨hx,ht⟩)
  have hRect : IsCompact (S ×ˢ T) :=
    (isCompact_sphere (0 : Amb n) (Real.sqrt n)).prod isCompact_Icc
  have hHInt := hHc.continuousOn.integrableOn_compact (μ := ν.prod κ) hRect
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hPairSupp] at hHInt
  have hHInt' : Integrable (fun x => ∫ t, ‖G x t‖^2 ∂κ) ν := hHInt.integral_prod_left
  have hMeas := hGc.measurable.stronglyMeasurable.integral_prod_right' (ν := κ)
  have hGI : Integrable (fun x => ‖∫ t, G x t ∂κ‖^2) ν := by
    apply (hHInt'.const_mul (b-a)).mono' ((hMeas.norm.pow 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖‖∫ t, G x t ∂κ‖^2‖ ≤ (b-a)*(∫ t, ‖G x t‖^2 ∂κ)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hJensen x
  have hFinal : (∫ x, ‖∫ t, G x t ∂κ‖^2 ∂ν) ≤
      (b-a)*(∫ t, ∫ x, ‖G x t‖^2 ∂ν ∂κ) := by
    have hI := integral_mono hGI (hHInt'.const_mul (b-a)) hJensen
    change _ ≤ ∫ x, (b-a)*(∫ t, ‖G x t‖^2 ∂κ) ∂ν at hI
    rw [integral_const_mul] at hI
    exact hI.trans_eq (congrArg ((b-a)*·) (integral_integral_swap hHInt))
  have hQ : (∫ t, ∫ x, ‖G x t‖^2 ∂ν ∂κ) ≤ (b-a)*Q := by
    have hI := integral_mono_ae hHInt.integral_prod_right (integrable_const Q) <|
      hκT.mono fun t ht => by
        change (∫ x, ‖G x t‖^2 ∂ν) ≤ Q
        simp_rw [hGeq _ t ht]
        exact hSlice t ht
    rw [integral_const,smul_eq_mul,show κ.real Set.univ = volume.real (Ioc a b) from
      measureReal_restrict_apply_univ (Ioc a b),Real.volume_real_Ioc_of_le hab] at hI
    exact hI
  simp_rw [← hGInt]
  exact hFinal.trans ((mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hab)).trans_eq (by ring))

end YauGap.Recovery
