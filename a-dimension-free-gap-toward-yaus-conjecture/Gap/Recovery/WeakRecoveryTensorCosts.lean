module

public import Gap.Recovery.WeakRecoveryListFields
public import Gap.Recovery.RecoveryDetectorFractionBudgets

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Moving Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

def weakRemainderTensor (J : L.WeakRecoveryJets hn g) (A : Amb n → End n)
    (i : ι) (t q : ℝ) (x : Amb n) : End n :=
  J.hess i (t,q) x+normalChargeTensor L.ρ A (g i t) x-
    tensorRotationHeat hn q.toNNReal (normalChargeTensor L.ρ A (g i t)) x

def weakRemainderCost (J : L.WeakRecoveryJets hn g) (A : Amb n → End n)
    (i : ι) (t q : ℝ) : ℝ :=
  L.s⁻¹*(∫ x,hsSq (weakRemainderTensor J A i t q x) ∂round n)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakRemainderTensor_ae_repr (J : L.WeakRecoveryJets hn g) (A : Amb n → End n)
    (i : ι) (t : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    weakRemainderTensor J A i t q =ᵐ[round n]
      fun x => roundH2Hess (closedRecoveryPrimitive hn hq (J.source i t)) x+
        normalChargeTensor L.ρ A (g i t) x-tensorRotationHeat hn q.toNNReal
          (normalChargeTensor L.ρ A (g i t)) x := by
  have he := J.hess_repr i t q
  let U := fun a : NNReal => closedRecoveryPrimitive hn a.val_nonneg (J.source i t)
  have hEq : U ⟨max 0 q,le_max_left _ _⟩ = U ⟨q,hq⟩ := congrArg U (NNReal.eq (max_eq_right hq))
  filter_upwards [he] with x hx
  change J.hess i (t,q) x+normalChargeTensor L.ρ A (g i t) x-
    tensorRotationHeat hn q.toNNReal (normalChargeTensor L.ρ A (g i t)) x = _
  rw [hx]
  change roundH2Hess (U ⟨max 0 q,le_max_left _ _⟩) x+normalChargeTensor L.ρ A (g i t) x-
    tensorRotationHeat hn q.toNNReal (normalChargeTensor L.ρ A (g i t)) x = _
  rw [hEq]

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakRemainderTensor_measurable (J : L.WeakRecoveryJets hn g) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) (hG : ∀ i,Measurable (Function.uncurry (g i))) (i : ι) :
    Measurable (fun p : (ℝ × ℝ) × Amb n => weakRemainderTensor J A i p.1.1 p.1.2 p.2) := by
  let f := fun (q : ℝ × ℝ) x => g i q.1 x
  have hf : Measurable (Function.uncurry f) :=
    (hG i).comp (measurable_fst.fst.prodMk measurable_snd)
  have hQ := normalChargeTensor_borel_family hPair hf
  have hH := tensorRotationHeat_borel_family hn (P := fun q => normalChargeTensor L.ρ A (f q))
    hQ (t := fun q => q.2) measurable_snd
  exact ((J.hess_measurable i).add hQ).sub hH

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem weakRemainderCost_measurable (J : L.WeakRecoveryJets hn g) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) (hG : ∀ i,Measurable (Function.uncurry (g i))) (i : ι) :
    Measurable (Function.uncurry (weakRemainderCost J A i)) := by
  have h := (continuous_hsSq.measurable.comp (weakRemainderTensor_measurable J hPair hG i)).stronglyMeasurable
  exact h.integral_prod_right'.measurable.const_mul L.s⁻¹

theorem weakRemainderCost_fraction_bracket (J : L.WeakRecoveryJets hn g) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) (hG : ∀ i,Measurable (Function.uncurry (g i))) {h B : ℝ}
    (hh : 0 < h)
    (hBound : ∀ r ∈ Ioc h (2*h),
      recoveryBracket L.indices L.weight L.T (fun i t => ENNReal.ofReal (weakRemainderCost J A i t (r*t))) ≤
        ENNReal.ofReal B) :
    (∫⁻ p : DetectorSample ι,ENNReal.ofReal (weakRemainderCost J A p.1 p.2.1 (p.2.2.1*p.2.1))
      ∂L.detectorLaw h) ≤ ENNReal.ofReal B := by
  let F := fun p : DetectorSample ι => ENNReal.ofReal (weakRemainderCost J A p.1 p.2.1 (p.2.2.1*p.2.1))
  have hF : Measurable F :=
    measurable_from_prod_countable_right fun i =>
      ((weakRemainderCost_measurable J hPair hG i).comp
        (measurable_fst.prodMk (measurable_snd.fst.mul measurable_fst))).ennreal_ofReal
  rw [L.detectorLaw_fraction_lintegral h hF]
  let α := recoveryAverageLaw h
  let : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  have hα : ∀ᵐ r ∂α,r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  exact (lintegral_mono_ae (hα.mono hBound)).trans_eq
    (by rw [lintegral_const,IsProbabilityMeasure.measure_univ,mul_one])

end RecoveryGradientList

end YauGap.Recovery
