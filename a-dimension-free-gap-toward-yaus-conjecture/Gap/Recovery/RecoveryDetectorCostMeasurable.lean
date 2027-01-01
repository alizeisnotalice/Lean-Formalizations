module

public import Gap.Recovery.RecoveryDetectorObservedEvents
public import Gap.Geometry.LocalCorrectedTensorMeasurable

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryDetectorCostMeasurableMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryDetectorCostMeasurableBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩
local instance recoveryDetectorCostMeasurableWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

theorem detectorArea_measurable {β : ι → ℝ → Amb n → ℝ}
    (hβ : ∀ i, Measurable (Function.uncurry (β i))) : Measurable (L.detectorArea β) := by
  apply measurable_from_prod_countable_right
  intro i
  let B := {p : ℝ × Amb n | 0 < β i p.1 p.2}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hβ i)
  have hm0 : Measurable (fun t => ∫⁻ x,(B.indicator (fun _ => (1:ℝ≥0∞))) (t,x) ∂round n) :=
    (measurable_const.indicator hB).lintegral_prod_right'
  have hm : Measurable (fun t => (round n) {x | 0 < β i t x}) := by
    convert hm0 using 1
    funext t
    exact (lintegral_indicator_one (hB.preimage (measurable_const.prodMk measurable_id))).symm
  exact (measurable_const.max (measurable_const.div measurable_fst)).mul
    (hm.ennreal_toReal.comp measurable_fst)

theorem detectorGradient_measurable {ψ : ι → ℝ → Amb n → ℝ}
    (hm : ∀ i, Measurable (Function.uncurry (ψ i))) (hψ : ∀ i t, ContDiff ℝ ∞ (ψ i t)) :
    Measurable (L.detectorGradient ψ) := by
  apply measurable_from_prod_countable_right
  intro i
  have hG := (gradS_parameter_measurable (hm i) (hψ i)).norm.pow_const (2:ℕ)
  exact (hG.stronglyMeasurable.integral_prod_right'.measurable.const_mul L.s).comp measurable_fst

theorem detectorOriginal_measurable {A : Amb n → End n} (hPair : SmoothPair L.ρ A)
    {β : ι → ℝ → Amb n → ℝ} (hβ : ∀ i, Measurable (Function.uncurry (β i))) :
    Measurable (L.detectorOriginal A β) := by
  apply measurable_from_prod_countable_right
  intro i
  let Z := correctedTensor L.ρ A L.s (L.f i) (L.b i)
  have hZ : Continuous Z :=
    ((contDiff_covD (contDiff_gradS (L.f_smooth i))).continuous.const_smul L.s).add
      ((L.density_continuous.mul (L.b_continuous i)).smul (continuous_complement hPair.2.1.continuous))
  let B := {p : ℝ × Amb n | 0 < β i p.1 p.2}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hβ i)
  have h₁ : Measurable (fun t => ∫ x,B.indicator (fun p => hsSq (Z p.2)) (t,x) ∂round n) :=
    ((((continuous_hsSq.comp hZ).measurable.comp measurable_snd).indicator hB).stronglyMeasurable.integral_prod_right').measurable
  have h₂ : Measurable (fun t => ∫ x in {x | 0 < β i t x},hsSq (Z x) ∂round n) := by
    convert h₁ using 1
    funext t
    exact (integral_indicator (hB.preimage (measurable_const.prodMk measurable_id))).symm
  exact (h₂.const_mul L.s⁻¹).comp measurable_fst

set_option maxHeartbeats 3000000 in
theorem detectorRemainder_measurable (hn : 0 < n) {A : Amb n → End n}
    (hPair : SmoothPair L.ρ A) {g : ι → ℝ → Amb n → ℝ}
    (hgm : ∀ i, Measurable (Function.uncurry (g i))) (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) :
    Measurable (L.detectorRemainder hn A g) := by
  let X := DetectorSample ι
  let q := fun p : X => p.2.2.1*p.2.1
  let g₀ := fun p : X => g p.1 p.2.1
  have hq : Measurable q := measurable_snd.snd.fst.mul measurable_snd.fst
  have hgm₀ : Measurable (Function.uncurry g₀) := by
    have hgg : Measurable (fun p : ι × (ℝ × Amb n) => g p.1 p.2.1 p.2.2) :=
      measurable_from_prod_countable_right fun i => hgm i
    exact hgg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  let positiveTime := fun p : X => if 0 < q p then q p else 1
  have hpositiveTime : Measurable positiveTime := Measurable.ite (measurableSet_lt measurable_const hq) hq measurable_const
  have hqP (p : X) : 0 < positiveTime p := by unfold positiveTime; split_ifs with h; exact h; norm_num
  let W := fun p : X => (∫ x,hsSq (localHeatCorrectedTensor hn hPair (hg p.1 p.2.1)
    L.scale_pos (hqP p) x) ∂round n)
  have hm : Measurable W := local_corrected_mass_measurable hn hPair hgm₀
    (fun p => hg p.1 p.2.1) L.scale_pos hpositiveTime hqP
  have hMeas : Measurable (fun p => if 0 < q p then L.s⁻¹*W p else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hq) (hm.const_mul _) measurable_const
  have hEq : L.detectorRemainder hn A g = fun p => if 0 < q p then L.s⁻¹*W p else 0 := by
    funext p
    let F := fun x => L.ρ x*g p.1 p.2.1 x
    let J := L.s⁻¹ • recoveryHeatPrimitive hn F (q p)
    let S := tensorRotationHeat hn (q p).toNNReal (normalChargeTensor L.ρ A (g p.1 p.2.1))
    change L.s⁻¹*(∫ x,hsSq ((correctedTensor L.ρ A L.s J (g p.1 p.2.1)-S) x) ∂round n) = _
    by_cases h : 0 < q p
    · rw [ite_eq_left h]
      have heQ : positiveTime p = q p := ite_eq_left h
      have hF : ContDiff ℝ ∞ F := hPair.1.mul (hg p.1 p.2.1)
      have hJ : ContDiff ℝ ∞ J := (recoveryHeatPrimitive_smooth hn hF (q p)).const_smul L.s⁻¹
      let U := Transfer.primitiveAt hn hF L.scale_pos (hqP p)
      have hU : ContDiff ℝ ∞ U := Transfer.smooth_primitiveAt hn hF L.scale_pos (hqP p)
      have hEqU (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : U x = J x := by
        unfold U
        rw [Transfer.primitiveAt_value hn hF L.scale_pos (hqP p) hx,heQ]
        change _ = L.s⁻¹*recoveryHeatPrimitive hn F (q p) x
        rw [recoveryHeatPrimitive_value hn hF.continuous h hx]
      congr 1
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      unfold localHeatCorrectedTensor S correctedTensor
      change hsSq (L.s • hessS J x+normalChargeTensor L.ρ A (g p.1 p.2.1) x -
          tensorRotationHeat hn (q p).toNNReal (normalChargeTensor L.ρ A (g p.1 p.2.1)) x) =
        hsSq (L.s • hessS U x+normalChargeTensor L.ρ A (g p.1 p.2.1) x -
          tensorRotationHeat hn (positiveTime p).toNNReal (normalChargeTensor L.ρ A (g p.1 p.2.1)) x)
      rw [hessS_eqOn_round hn hJ hU (fun y hy => (hEqU y hy).symm) hx,heQ]
    · rw [ite_eq_right h]
      have hJ : J = 0 := by
        funext x
        unfold J recoveryHeatPrimitive scalarRotationPrimitive
        rw [max_eq_left (le_of_not_gt h)]
        simp
      have hS : S = normalChargeTensor L.ρ A (g p.1 p.2.1) := by
        unfold S
        rw [Real.toNNReal_of_nonpos (le_of_not_gt h),tensorRotationHeat_zero]
      rw [hJ,hS]
      have hZ (x : Amb n) : hessS (0 : Amb n → ℝ) x = 0 := by
        have hG : gradS (0 : Amb n → ℝ) = 0 := by
          funext y
          have he : _root_.gradient (0 : Amb n → ℝ) y = 0 := gradient_const y 0
          simp [gradS,he]
        rw [hessS,hG]
        simp [covD]
      simp only [Pi.sub_apply,correctedTensor,hZ,smul_zero,zero_add,normalChargeTensor,sub_self]
      simp [hsSq]
  rw [hEq]
  exact hMeas

theorem detectorLoss_measurable (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    {g ψ : ι → ℝ → Amb n → ℝ} {ε : ι → ℝ → Measure (Amb n)} (c γ : ℝ)
    (hgm : ∀ i, Measurable (Function.uncurry (g i))) (hψm : ∀ i, Measurable (Function.uncurry (ψ i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hε : ∀ i, Measurable (fun t => (ε i t).real univ)) :
    Measurable (L.detectorLoss hn g ψ ε c γ) := by
  let X := Sample n ι
  let χ := fun p : X => detectorBufferedCutoff 2 (ψ p.1 p.2.1) p.2.2.2
  let B := {p : X | χ p ≠ 1}
  let C := {p : X | γ < ‖L.shortLocalField hn g p‖}
  have hψ : Measurable (fun p : X => ψ p.1 p.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right fun i => (hψm i).comp (measurable_fst.prodMk measurable_snd.snd)
  have hχ : Measurable χ := Real.smoothTransition.continuous.measurable.comp
    ((hψ.const_mul (4:ℝ)).sub_const 2)
  have hB : MeasurableSet B := (measurableSet_eq_fun hχ measurable_const).compl
  have hc : Measurable (L.shortLocalField hn g) :=
    L.scaledGradient_measurable.sub
      (L.potentialBivector_measurable hn hgm hg hρ (q := fun t r => r*t)
        (measurable_snd.mul measurable_fst))
  have hC : MeasurableSet C := measurableSet_lt measurable_const hc.norm
  have hB' := (L.detectorObservedEvent_measurable 1 hB).ennreal_toReal.const_mul c
  have hC' := (L.detectorObservedEvent_measurable 1 hC).ennreal_toReal.const_mul c
  have hε' : Measurable (fun p : DetectorSample ι => (ε p.1 p.2.1).real univ) :=
    measurable_from_prod_countable_right fun i => (hε i).comp measurable_fst
  have hg₀ (i : ι) : Measurable (fun t => ∫ y, max (-g i t y) 0 ∂weighted L.ρ) :=
    ((hgm i).neg.max measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hg' : Measurable (fun p : DetectorSample ι => ∫ y,max (-g p.1 p.2.1 y) 0 ∂weighted L.ρ) :=
    measurable_from_prod_countable_right fun i => (hg₀ i).comp measurable_fst
  convert ((hB'.add hC').add hε').add hg' using 1
  funext p
  unfold detectorLoss detectorObservedEvent Measure.real
  simp only [Pi.add_apply,one_mul]
  rfl

end RecoveryGradientList

end YauGap.Recovery
