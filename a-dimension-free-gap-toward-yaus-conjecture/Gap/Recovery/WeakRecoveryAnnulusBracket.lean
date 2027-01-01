module

public import Gap.Recovery.WeakRecoveryListFields
public import Gap.Recovery.WeakRecoveryBracketTransport

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakRecoveryAnnulusBracketMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance weakRecoveryAnnulusBracketBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩
local instance weakRecoveryAnnulusBracketWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

set_option maxHeartbeats 600000 in
private theorem round_annular_heat_gradient_function_continuous_weak (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) :
    Continuous (gradS (fun y => ∫ w in a..b,heatApply (kernel n) w f y)) := by
  let ν := volume.restrict (Ioc a b)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let q := fun t : ℝ => max a (min b t)
  let H := fun (x : Amb n) (t : ℝ) => gradS (heatApply (kernel n) (q t) f) x
  have hq : Continuous q := continuous_const.max (continuous_const.min continuous_id)
  let M := fun p : Amb n × ℝ => (p.1,q p.2)
  have hM : Continuous M := continuous_fst.prodMk (hq.comp continuous_snd)
  have hMap : MapsTo M univ ((univ : Set (Amb n)) ×ˢ Icc a b) :=
    fun p _ => ⟨mem_univ _,le_max_left _ _,max_le hab (min_le_left _ _)⟩
  let F₀ := fun p : Amb n × ℝ => gradS (heatApply (kernel n) p.2 f) p.1
  have hCont : ContinuousOn F₀ ((univ : Set (Amb n)) ×ˢ Icc a b) :=
    round_annular_heat_gradient_continuous_weak (b := b) hn ha hf
  have hH : Continuous (Function.uncurry H) := continuousOn_univ.mp
    (show ContinuousOn (F₀ ∘ M) univ from hCont.comp hM.continuousOn hMap)
  have hν : Smoothing.CompactParam ν (fun t => t) :=
    ⟨aestronglyMeasurable_id,Icc a b,isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht⟩
  refine (hν.continuous_integral hH).congr ?_
  intro x
  rw [round_annular_heat_gradient_weak hn ha hab hf,intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
  change gradS (heatApply (kernel n) (q t) f) x = _
  rw [show q t = t by change max a (min b t) = t; rw [min_eq_right ht.2,max_eq_right ht.1.le]]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakLocalAnnulusField_ae_repr (hn : 0 < n) {g : ι → ℝ → Amb n → ℝ}
    (J : L.WeakRecoveryJets hn g) (i : ι) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (fun x => weakLocalAnnulusField J (i,t,r,x)) =ᵐ[round n]
      fun x => (Real.sqrt t/L.s) • sphereBivector n x
        (gradS (fun y => ∫ w in t..(1+r)*t,heatApply (kernel n) w (fun z => L.ρ z*g i t z) y) x) := by
  let F := fun x => L.ρ x*g i t x
  have hTimes : t ≤ (1+r)*t := by nlinarith only [mul_pos hr ht]
  have hEnd : t+r*t = (1+r)*t := by ring
  let U := fun q (hq : 0 ≤ q) => closedRecoveryPrimitive hn hq (J.source i t)
  have hG₁ : J.grad i (t,t) =ᵐ[round n] roundH2Gradient (U t ht.le) := by
    have h := J.grad_repr i t t
    have hEq : closedRecoveryPrimitive hn (le_max_left 0 t) (J.source i t) = U t ht.le := by
      let X := fun q : NNReal => closedRecoveryPrimitive hn q.val_nonneg (J.source i t)
      change X ⟨max 0 t,le_max_left _ _⟩ = X ⟨t,ht.le⟩
      exact congrArg X (NNReal.eq (max_eq_right ht.le))
    rwa [hEq] at h
  have hG₂ : J.grad i (t,t+r*t) =ᵐ[round n] roundH2Gradient (U ((1+r)*t) (ht.le.trans hTimes)) := by
    rw [hEnd]
    have h := J.grad_repr i t ((1+r)*t)
    have hEq : closedRecoveryPrimitive hn (le_max_left 0 ((1+r)*t)) (J.source i t) =
        U ((1+r)*t) (ht.le.trans hTimes) := by
      let X := fun q : NNReal => closedRecoveryPrimitive hn q.val_nonneg (J.source i t)
      change X ⟨max 0 ((1+r)*t),le_max_left _ _⟩ = X ⟨(1+r)*t,ht.le.trans hTimes⟩
      exact congrArg X (NNReal.eq (max_eq_right (ht.le.trans hTimes)))
    rwa [hEq] at h
  have hDiff := roundPrimitiveGraphMap_gradient_difference hn ht hTimes (J.source i t)
  change roundH2Gradient (U ((1+r)*t) (ht.le.trans hTimes)-U t ht.le) =ᵐ[round n] _ at hDiff
  rw [map_sub] at hDiff
  filter_upwards [hG₁,hG₂,hDiff,Lp.coeFn_sub (roundH2Gradient (U ((1+r)*t) (ht.le.trans hTimes)))
    (roundH2Gradient (U t ht.le))] with x h₁ h₂ h₃ h₄
  rw [h₄,Pi.sub_apply] at h₃
  let B := sphereBivectorCLM n x
  change (Real.sqrt t/L.s) • B (J.grad i (t,t+r*t) x)-(Real.sqrt t/L.s) • B (J.grad i (t,t) x) = _
  rw [h₂,h₁,← smul_sub,← map_sub,h₃]
  rfl

set_option maxHeartbeats 1100000 in
/-- The full bracket form of the annulus error (M:34) with the
measurable actual primitive. -/
theorem observationLaw_weakLocalAnnulus_normSq_le (hn : 0 < n)
    {A : Amb n → End n} (hPair : SmoothPair L.ρ A) {h D₁ D₂ B : ℝ}
    (hh : 0 < h) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hB : 0 ≤ B)
    {g : ι → ℝ → Amb n → ℝ} (J : L.WeakRecoveryJets hn g) (V : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i)))
    (hV : ∀ i, Measurable (Function.uncurry (V i)))
    (hVData : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
      Integrable (V i t) (weighted L.ρ) ∧ (0 ≤ᵐ[weighted L.ρ] V i t) ∧
      (∀ᵐ y ∂weighted L.ρ, V i t y = 0 → g i t y = 0) ∧
      Integrable (fun y => g i t y^2/V i t y) (weighted L.ρ))
    (hBudget : recoveryBracket L.indices L.weight L.T (fun i t =>
      ENNReal.ofReal (∫ y,g i t y^2/V i t y ∂weighted L.ρ)) ≤ ENNReal.ofReal B)
    (hSource : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ r ∈ Ioc h (2*h), ∀ w ∈ Icc t ((1+r)*t),
      ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
        (∫ x, kernel n (w/3) x y ∂((weighted L.ρ).withDensity fun x => ENNReal.ofReal (V i t x))) ≤ D₁*L.s/t)
    (hTarget : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ r ∈ Ioc h (2*h), ∀ w ∈ Icc t ((1+r)*t),
      ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
        (∫ y, kernel n (r*t+w/3) y x ∂L.patch i t) ≤ D₂*L.s/t) :
    let Z := fun p => ‖weakLocalAnnulusField J p‖^2
    let ν := L.observationLaw h 1
    Integrable Z ν ∧ (∫ p,Z p ∂ν) ≤ (6*D₁*D₂*h^2)*B := by
  let C := 6*D₁*D₂*h^2
  let Q := fun i t => ∫ y,g i t y^2/V i t y ∂weighted L.ρ
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hQ (i : ι) : Measurable (fun t => ENNReal.ofReal (Q i t)) :=
    (((hG i).pow_const (2:ℕ)).div (hV i)).stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  have hXm := weakLocalAnnulusField_measurable J
  have hXI (i : ι) (t r : ℝ) (ht : 0 < t) (hr : r ∈ Ioc h (2*h)) :
      Integrable (fun x => ‖weakLocalAnnulusField J (i,t,r,x)‖^2)
        (heatObservationLaw (L.patch i t) ((1*r)*t)) := by
    have hr₀ := hh.trans hr.1
    let ν := heatObservationLaw (L.patch i t) (r*t)
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn (L.patch i t) (L.patch_support i t) (mul_pos hr₀ ht)
    have hνC : ν ≪ round n := withDensity_absolutelyContinuous _ _
    have hAe := hνC.ae_le (weakLocalAnnulusField_ae_repr L hn J i ht hr₀)
    let U := fun x => (Real.sqrt t/L.s) • sphereBivector n x
      (gradS (fun y => ∫ w in t..(1+r)*t, heatApply (kernel n) w (fun z => L.ρ z*g i t z) y) x)
    have hM : (fun x => weakLocalAnnulusField J (i,t,r,x)) =ᵐ[ν] U := hAe
    have hGrad : Continuous (gradS (fun y => ∫ w in t..(1+r)*t,
        heatApply (kernel n) w (fun z => L.ρ z*g i t z) y)) :=
      round_annular_heat_gradient_function_continuous_weak hn ht
        (by nlinarith only [mul_pos hr₀ ht]) (J.source i t)
    have hU : Continuous U := by
      exact (sphereBivector_continuous continuous_id hGrad).const_smul (Real.sqrt t/L.s)
    have h₂ : Integrable (fun x => ‖U x‖^2) ν :=
      (memLp_roundSupport (heatObservationLaw_support (L.patch i t) (r*t)) (hU.norm.pow 2)).integrable (by norm_num)
    simpa only [one_mul] using h₂.congr (hM.symm.mono fun x hx => congrArg (fun a => ‖a‖^2) hx)
  refine observationLaw_integrable_of_weak_row_budgets hn L hh (by norm_num : (0:ℝ) < 1)
    (mul_nonneg hC₀ hB) (hXm.norm.pow_const (2:ℕ)) (fun _ => sq_nonneg _)
    (fun i _ => (logTime_ae_pos L.T).mono fun t ht r hr => hXI i t r ht hr)
    (fun i t => ENNReal.ofReal C*ENNReal.ofReal (Q i t)) ?_ ?_
  · rw [recoveryBracket_const_mul _ _ _ (F := fun i t => ENNReal.ofReal (Q i t)) (fun i _ => hQ i),
      ENNReal.ofReal_mul hC₀]
    exact mul_le_mul_of_nonneg_left hBudget bot_le
  · intro i hi
    filter_upwards [logTime_ae_pos L.T,hVData i hi,hSource i hi,hTarget i hi] with t ht hVt hS hT
    obtain ⟨hVI,hVP,hZero,hI⟩ := hVt
    intro r hr
    have hr₀ := hh.trans hr.1
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    have hA := actual_local_charge_short_annulus_weak hn hPair
      ((hG i).comp (measurable_const.prodMk measurable_id)) (J.source i t)
      ((hV i).comp (measurable_const.prodMk measurable_id)) hVI hVP hZero hI
      (L.patch i t) (L.patch_support i t) L.scale_pos ht hr₀ hD₁ hD₂ (hS r hr) (hT r hr)
    rw [one_mul,← ENNReal.ofReal_mul hC₀]
    apply ENNReal.ofReal_le_ofReal
    let ν := heatObservationLaw (L.patch i t) (r*t)
    let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn (L.patch i t) (L.patch_support i t) (mul_pos hr₀ ht)
    let G := gradS (fun y => ∫ w in t..(1+r)*t, heatApply (kernel n) w (fun z => L.ρ z*g i t z) y)
    have hP : ∀ᵐ x ∂ν,‖weakLocalAnnulusField J (i,t,r,x)‖^2 ≤ (t/L.s^2)*‖G x‖^2 := by
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (weakLocalAnnulusField_ae_repr L hn J i ht hr₀),
        heatObservationLaw_support (L.patch i t) (r*t)] with x hx hsx
      rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt ht.le]
      exact mul_le_mul_of_nonneg_left (sphereBivector_norm_sq_le_unit hn hsx _) (by positivity)
    have hCont : Continuous G := round_annular_heat_gradient_function_continuous_weak hn ht
      (by nlinarith only [mul_pos hr₀ ht]) (J.source i t)
    have hGInt : Integrable (fun x => ‖G x‖^2) ν :=
      (memLp_roundSupport (heatObservationLaw_support (L.patch i t) (r*t)) (hCont.norm.pow 2)).integrable (by norm_num)
    have hXI' := hXI i t r ht hr
    rw [one_mul] at hXI'
    have hEst := integral_mono_ae hXI' (hGInt.const_mul (t/L.s^2)) hP
    rw [integral_const_mul] at hEst
    refine (hEst.trans hA).trans ?_
    have hQt : 0 ≤ Q i t := integral_nonneg_of_ae (hVP.mono fun y hy => div_nonneg (sq_nonneg _) hy)
    have hR := pow_le_pow_left₀ hr₀.le hr.2 2
    calc
      _ ≤ (3/2)*(2*h)^2*D₁*D₂*Q i t := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hD₁) hD₂) hQt
      _ = _ := by unfold C; ring

end RecoveryGradientList

end YauGap.Recovery
