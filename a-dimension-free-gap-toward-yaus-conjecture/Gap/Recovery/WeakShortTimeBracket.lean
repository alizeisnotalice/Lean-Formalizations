module

public import Gap.Recovery.WeakRecoveryListFields
public import Gap.Recovery.WeakShortTimeIdentity
public import Gap.Recovery.WeakRecoveryBracketTransport

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat Endpoint TensorProduct
open scoped ContDiff Topology ENNReal TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance weakShortTimeBracketMeasurableSpace : MeasurableSpace (FixedBivectors n) := borel _
local instance weakShortTimeBracketBorelSpace : BorelSpace (FixedBivectors n) := ⟨rfl⟩

namespace RecoveryGradientList

variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakPotentialBivector_slice_repr (J : L.WeakRecoveryJets hn g) (q : ℝ → ℝ → ℝ)
    (i : ι) (t r : ℝ) (hq : 0 ≤ q t r) :
    (fun x => weakPotentialBivector J q (i,t,r,x)) =ᵐ[round n]
      fun x => (Real.sqrt t/L.s) • sphereBivector n x
        (roundH2Gradient (closedRecoveryPrimitive hn hq (J.source i t)) x) := by
  let U := fun a : NNReal => closedRecoveryPrimitive hn a.val_nonneg (J.source i t)
  have hE : U ⟨max 0 (q t r),le_max_left _ _⟩ = U ⟨q t r,hq⟩ :=
    congrArg U (NNReal.eq (max_eq_right hq))
  apply (J.grad_repr i t (q t r)).mono
  intro x hx
  change (Real.sqrt t/L.s) • sphereBivector n x (J.grad i (t,q t r) x) = _
  rw [hx]
  change (Real.sqrt t/L.s) • sphereBivector n x (roundH2Gradient (U ⟨max 0 (q t r),le_max_left _ _⟩) x) = _
  rw [hE]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakPotentialBivector_slice_memLp (J : L.WeakRecoveryJets hn g) (q : ℝ → ℝ → ℝ)
    (i : ι) (t r : ℝ) :
    MemLp (fun x => weakPotentialBivector J q (i,t,r,x)) 2 (round n) := by
  let U := closedRecoveryPrimitive hn (le_max_left 0 (q t r)) (J.source i t)
  have h := (roundH2_fixedBivector_jet hn U (Real.sqrt t/L.s)).1
  refine h.ae_eq ((J.grad_repr i t (q t r)).mono fun x hx => ?_)
  change _ = (Real.sqrt t/L.s) • sphereBivector n x (J.grad i (t,q t r) x)
  rw [hx]

theorem weakClippedField_slice_integrable (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    {h : ℝ} (hh : 0 < h) (i : ι) (t r : ℝ) :
    Integrable (fun x => weakClippedField J β h (i,t,r,x)) (round n) := by
  let K := h^(-1/16 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos hh _
  have hY : Measurable (fun x => weakClippedField J β h (i,t,r,x)) :=
    (weakClippedField_measurable J hβ hh).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  refine Integrable.of_bound hY.aestronglyMeasurable (2*K) ((hBox i t).mono fun x hx => ?_)
  change ‖β i t x • radialDetector K (weakInitialLocalField J (i,t,r,x))‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans (radialDetector_norm_le hK _)

set_option maxHeartbeats 1300000 in
/-- The slice identity survives passage to the physical weighted
observation bracket for genuine weak potentials and cutoffs. -/
theorem weakShortLocalField_decomposition (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1) {h : ℝ} (hh : 0 < h) :
    let z := weakPotentialBivector J (fun t _ => t)
    let y := weakInitialLocalField J
    let Y := weakClippedField J β h
    ∀ᵐ p ∂L.observationLaw h 1, weakShortLocalField J p =
      y p-Y p+(Y p-observeHeat Y p)+observeHeat (fun w => Y w+z w) p-weakLocalAnnulusField J p := by
  intro z y Y
  let R := fun p => y p-Y p+(Y p-observeHeat Y p)+observeHeat (fun w => Y w+z w) p-weakLocalAnnulusField J p
  have hz : Measurable z := weakPotentialBivector_measurable J (q := fun t _ => t) measurable_fst
  have hy : Measurable y := weakInitialLocalField_measurable J
  have hY : Measurable Y := weakClippedField_measurable J hβ hh
  have ha := weakLocalAnnulusField_measurable J
  have hR : Measurable R := ((hy.sub hY).add (hY.sub (observeHeat_measurable hY))).add
    (observeHeat_measurable (hY.add hz)) |>.sub ha
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply recoveryBracketAreaLaw_ae L.indices L.weight L.T h (round n)
    (measurableSet_eq_fun (weakShortLocalField_measurable J) hR)
  intro i hi
  filter_upwards [logTime_ae_pos L.T] with t ht
  have hα : ∀ᵐ r ∂recoveryAverageLaw h, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  filter_upwards [hα] with r hr
  let q := r*t
  have hq : 0 < q := mul_pos (hh.trans hr.1) ht
  let f := (J.source i t).toLp (fun x => L.ρ x*g i t x)
  have hD := actual_short_time_bivector_identity_weak hn f (s := L.s) ht hq (L.f i)
  let U := roundPrimitiveGraphMap hn ht.le f
  let z₀ := fun x => (Real.sqrt t/L.s) • sphereBivector n x (roundH2Gradient U x)
  have hZR : (fun x => z (i,t,r,x)) =ᵐ[round n] z₀ :=
    weakPotentialBivector_slice_repr J (fun t _ => t) i t r ht.le
  have hZQ := weakPotentialBivector_slice_repr J (fun t r => r*t) i t r hq.le
  have hZW := weakPotentialBivector_slice_repr J (fun t r => t+r*t) i t r (add_nonneg ht.le hq.le)
  have hHeatR (x : Amb n) : fixedBivectorHeat n q z₀ x = observeHeat z (i,t,r,x) := by
    apply integral_congr_ae
    exact hZR.symm.mono fun y hy => congrArg (fun w => kernel n q x y • w) hy
  let Y₀ := fun x => Y (i,t,r,x)
  let Z₀ := fun x => z (i,t,r,x)
  have hyInt : Integrable Y₀ (round n) := weakClippedField_slice_integrable J hβ hBox hh i t r
  have hzInt : Integrable Z₀ (round n) :=
    (weakPotentialBivector_slice_memLp J (fun t _ => t) i t r).integrable (by norm_num)
  have hAdd (x : Amb n) : observeHeat (fun w => Y w+z w) (i,t,r,x) =
      observeHeat Y (i,t,r,x)+observeHeat z (i,t,r,x) := by
    let K := fun w => kernel n q x w
    have hK : Continuous K := (kernel_slice hn hq x).continuous
    obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) (show ContinuousOn K _ from hK.continuousOn)
    change (∫ w,K w • (Y₀ w+Z₀ w) ∂round n) =
      (∫ w,K w • Y₀ w ∂round n)+(∫ w,K w • Z₀ w ∂round n)
    simp_rw [smul_add]
    exact integral_add (hyInt.bdd_smul B hK.aestronglyMeasurable hB)
      (hzInt.bdd_smul B hK.aestronglyMeasurable hB)
  filter_upwards [hZR,hZQ,hZW,hD] with x h₁ h₂ h₃ hx
  let B := sphereBivectorCLM n x
  let V := L.scaledGradient (i,t,r,x)
  change V-weakPotentialBivector J (fun t r => r*t) (i,t,r,x) = R (i,t,r,x)
  change V-weakPotentialBivector J (fun t r => r*t) (i,t,r,x) =
    (V-z (i,t,r,x))-Y (i,t,r,x)+(Y (i,t,r,x)-observeHeat Y (i,t,r,x))+
      observeHeat (fun p => Y p+z p) (i,t,r,x)-
        (weakPotentialBivector J (fun t r => t+r*t) (i,t,r,x)-z (i,t,r,x))
  change V-(Real.sqrt t/L.s) • B (roundH2Gradient (roundPrimitiveGraphMap hn hq.le f) x) =
    V-z₀ x+fixedBivectorHeat n q z₀ x-
      (Real.sqrt t/L.s) • B (roundH2Gradient (roundPrimitiveGraphMap hn (add_nonneg ht.le hq.le) f) x-
        roundH2Gradient U x) at hx
  rw [hAdd x,h₁,h₂,h₃,← hHeatR x]
  refine hx.trans ?_
  rw [map_sub,smul_sub]
  change V-z₀ x+fixedBivectorHeat n q z₀ x-
    ((Real.sqrt t/L.s) • B (roundH2Gradient (roundPrimitiveGraphMap hn (add_nonneg ht.le hq.le) f) x)-z₀ x) = _
  abel

/-- Quantitative weak probability estimate on one paired bracket. -/
theorem weakShortLocalField_probability (J : L.WeakRecoveryJets hn g)
    {β : ι → ℝ → Amb n → ℝ} (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    (hBox : ∀ i t,∀ᵐ x ∂round n,0 ≤ β i t x ∧ β i t x ≤ 1)
    {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (hMass : L.mass ≠ (⊤ : ℝ≥0∞)) :
    let ν := L.observationLaw h 1
    let z := weakPotentialBivector J (fun t _ => t)
    let y := weakInitialLocalField J
    let Y := weakClippedField J β h
    let A := weakLocalAnnulusField J
    let D := fun p => Y p-observeHeat Y p
    let E := observeHeat (fun w => Y w+z w)
    Integrable (fun p => ‖D p‖^2) ν →
    Integrable (fun p => ‖A p‖^2) ν →
    Integrable (fun p => ‖E p‖) ν →
    ν.real {p | η < ‖weakShortLocalField J p‖} ≤ ν.real {p | y p ≠ Y p}+
      (9/η^2)*((∫ p,‖D p‖^2 ∂ν)+(∫ p,‖A p‖^2 ∂ν))+(3/η)*(∫ p,‖E p‖ ∂ν) := by
  dsimp only
  intro hD hA hE
  let : IsFiniteMeasure (L.observationLaw h 1) :=
    ⟨(L.observationLaw_univ hn hh (by norm_num)).trans_lt (lt_top_iff_ne_top.2 hMass)⟩
  exact short_time_probability_bound _ (weakShortLocalField_decomposition J hβ hBox hh)
    (ae_of_all _ fun _ hx => not_not.mp hx) hη hD hA hE

end RecoveryGradientList

end YauGap.Recovery
