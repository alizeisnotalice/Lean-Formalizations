module
public import Gap.Recovery.ActualRecoveryM27RowBound

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

def recoveryEtaGradient (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ)
    (dη : ℕ→ℝ→Amb n→Amb n) (i : ℕ) (t : ℝ) (x : Amb n) : Amb n :=
  L.b i x • dη i t x+η i t x • gradS (L.b i) x

def recoveryEtaCurrent (Q : ℕ→CommonPhysicalSources hn p pair s ι)
    (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ)
    (dη : ℕ→ℝ→Amb n→Amb n) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x,currentFisher A (recoveryEtaGradient L η dη i t) (Q i).weight x ∂weighted ρ

def recoveryEtaChargeCost (Q : ℕ→CommonPhysicalSources hn p pair s ι)
    (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Components.cost (Q i) (η i t*L.b i)

def recoveryEtaWindowCost (A : Amb n→End n) (ρ : Amb n→ℝ)
    (dη : ℕ→ℝ→Amb n→Amb n) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x,⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ

def recoveryEtaCorrectedCost (A : Amb n→End n) (ρ : Amb n→ℝ) (s : ℝ)
    (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x in {x|0<η i t x},s⁻¹*hsSq (correctedTensor ρ A s (L.f i) (L.b i) x) ∂round n

def recoveryEtaStationaryCost (s : ℝ) (L : RecoveryGradientList n ℕ)
    (η : ℕ→ℝ→Amb n→ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x in {x|0<η i t x},s*‖gradS (L.f i) x‖^2 ∂round n

theorem recovery_eta_cost_measurable (Q : ℕ→CommonPhysicalSources hn p pair s ι)
    (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ) (dη : ℕ→ℝ→Amb n→Amb n)
    (i : ℕ) (hη : Measurable (Function.uncurry (η i)))
    (hdη : Measurable (Function.uncurry (dη i))) (hb : ContDiff ℝ ∞ (L.b i)) :
    Measurable (recoveryEtaCurrent Q L η dη i) ∧
    Measurable (recoveryEtaChargeCost Q L η i) ∧
    Measurable (recoveryEtaWindowCost A ρ dη i) ∧
    Measurable (recoveryEtaCorrectedCost A ρ s L η i) ∧
    Measurable (recoveryEtaStationaryCost s L η i) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hW : Measurable (Q i).weight := by
    unfold CommonPhysicalSources.weight commonWeight obstacleWeight
    exact Finset.measurable_sum _ fun j _=>((((Lp.stronglyMeasurable
      (weightedH2Value p ((Q i).component j).u)).measurable.sub_const _).max measurable_const).pow_const (4:ℕ)).const_mul _
  have hG : Measurable (Function.uncurry (recoveryEtaGradient L η dη i)) :=
    ((hb.continuous.measurable.comp measurable_snd).smul hdη).add
      (hη.smul ((contDiff_gradS hb).continuous.measurable.comp measurable_snd))
  let E := fun z : ℝ×Amb n=>A z.2
  have hA : Measurable E := pair.2.1.continuous.measurable.comp measurable_snd
  have hAct := (continuous_fst.clm_apply continuous_snd : Continuous (fun z : End n×Amb n=>z.1 z.2)).measurable
  have h1 : Measurable (fun z : ℝ×Amb n=>currentFisher A (recoveryEtaGradient L η dη i z.1) (Q i).weight z.2) :=
    ((hAct.comp (hA.prodMk hG)).inner hG).div (hW.comp measurable_snd)
  have h2 : Measurable (fun z : ℝ×Amb n=>(η i z.1 z.2*L.b i z.2)^2/(Q i).weight z.2) :=
    ((hη.mul (hb.continuous.measurable.comp measurable_snd)).pow_const (2:ℕ)).div (hW.comp measurable_snd)
  have h3 : Measurable (fun z : ℝ×Amb n=>⟪A z.2 (dη i z.1 z.2),dη i z.1 z.2⟫_ℝ) :=
    (hAct.comp (hA.prodMk hdη)).inner hdη
  let S := {z : ℝ×Amb n|0<η i z.1 z.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hη
  have hZ : Continuous (correctedTensor ρ A s (L.f i) (L.b i)) :=
    Transfer.cont_corr pair (L.f_smooth i) hb
  have h4 : Measurable (fun t=>∫ x,S.indicator (fun z=>s⁻¹*hsSq (correctedTensor ρ A s (L.f i) (L.b i) z.2)) (t,x) ∂round n) :=
    (((continuous_hsSq.comp hZ).measurable.comp measurable_snd).const_mul s⁻¹ |>.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have h5 : Measurable (fun t=>∫ x,S.indicator (fun z=>s*‖gradS (L.f i) z.2‖^2) (t,x) ∂round n) :=
    ((((contDiff_gradS (L.f_smooth i)).continuous.measurable.comp measurable_snd).norm.pow_const (2:ℕ) |>.const_mul s |>.indicator hS).stronglyMeasurable.integral_prod_right').measurable
  refine ⟨h1.stronglyMeasurable.integral_prod_right'.measurable,h2.stronglyMeasurable.integral_prod_right'.measurable,
    h3.stronglyMeasurable.integral_prod_right'.measurable,?_,?_⟩
  · unfold recoveryEtaCorrectedCost
    convert h4 using 1
    funext t
    exact (integral_indicator (hS.preimage (measurable_const.prodMk measurable_id))).symm
  · unfold recoveryEtaStationaryCost
    convert h5 using 1
    funext t
    exact (integral_indicator (hS.preimage (measurable_const.prodMk measurable_id))).symm

end YauGap.Recovery
