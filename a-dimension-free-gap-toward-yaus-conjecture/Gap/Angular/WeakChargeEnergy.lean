module

public import Gap.Angular.RoundPoissonGraph
public import Gap.Angular.Lemma63
public import Gap.Angular.PhysicalCurlApproxHelpers
public import Gap.Geometry.WeakAngularTimeForms
public import Gap.Recovery.RoundPrimitiveGraphMap

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual load ρG and actual complementary tensor ρGB in volume L². -/
def weakChargeLoad (h : SmoothPair ρ A) (G : RoundL2 n) : RoundL2 n :=
  angularScalarSource h (G,0)

def weakChargeTensor (h : SmoothPair ρ A) (G : RoundL2 n) : Lp (TensorCoordinates n) 2 (round n) :=
  angularTensorSource h (G,0)

theorem weakChargeLoad_continuous (h : SmoothPair ρ A) : Continuous (weakChargeLoad h) :=
  (angularScalarSource_continuous h).comp (continuous_id.prodMk continuous_const)

theorem weakChargeTensor_continuous (h : SmoothPair ρ A) : Continuous (weakChargeTensor h) :=
  (angularTensorSource_continuous h).comp (continuous_id.prodMk continuous_const)

theorem weakCharge_representatives (h : SmoothPair ρ A) {G : RoundL2 n} {g : Amb n → ℝ}
    (hg : G =ᵐ[round n] g) :
    (weakChargeLoad h G =ᵐ[round n] ρ*g) ∧
    (weakChargeTensor h G =ᵐ[round n] fun x ↦ tensorCoordinates (normalChargeTensor ρ A g x)) := by
  obtain ⟨hS,_,hT,_,_⟩ := angularVolumeJet_representatives (j := (G,0)) h hg (Lp.coeFn_zero (Amb n) 2 (round n))
  exact ⟨hS,hT⟩

def weakChargeCorrected (hn : 0 < n) (h : SmoothPair ρ A) (G : RoundL2 n) :
    Lp (TensorCoordinates n) 2 (round n) :=
  roundHessTensorLp (centeredRoundPoisson hn (weakChargeLoad h G)).val + weakChargeTensor h G

theorem weakChargeCorrected_continuous (hn : 0 < n) (h : SmoothPair ρ A) :
    Continuous (weakChargeCorrected hn h) :=
  (roundHessTensorLp.continuous.comp (continuous_subtypeVal.comp
    ((centeredRoundPoisson hn).continuous.comp (weakChargeLoad_continuous h)))).add
    (weakChargeTensor_continuous h)

def weakChargeAngular (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal) (G : RoundL2 n) : ℝ :=
  angularScalarPair (tensorHeatLaw n hn t) (weakChargeLoad h G) (weakChargeLoad h G) -
    angularTensorPair (tensorHeatLaw n hn t) (weakChargeTensor h G) (weakChargeTensor h G)

theorem weakChargeAngular_continuous (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal) :
    Continuous (weakChargeAngular hn h t) := by
  let M := tensorHeatLaw n hn t
  have hScalar := weakChargeLoad_continuous h
  have hTensor := weakChargeTensor_continuous h
  have hS : Continuous (fun G ↦ angularScalarPair M (weakChargeLoad h G) (weakChargeLoad h G)) :=
    ((angularScalarPair M).continuous.comp hScalar).clm_apply hScalar
  have hT : Continuous (fun G ↦ angularTensorPair M (weakChargeTensor h G) (weakChargeTensor h G)) :=
    ((angularTensorPair M).continuous.comp hTensor).clm_apply hTensor
  exact hS.sub hT

theorem weakChargeAngular_continuous_charge (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal)
    {G : RoundL2 n} {g : Amb n → ℝ} (hg : G =ᵐ[round n] g) (hc : Continuous g) :
    weakChargeAngular hn h t G = chargeAngularAt hn t ρ A g := by
  obtain ⟨hS,hT⟩ := weakCharge_representatives h hg
  have hF := h.1.continuous.mul hc
  have hTensor : Continuous (normalChargeTensor ρ A g) :=
    hF.smul (continuous_complement h.2.1.continuous)
  change angularScalarPair (tensorHeatLaw n hn t) (weakChargeLoad h G) (weakChargeLoad h G) -
    angularTensorPair (tensorHeatLaw n hn t) (weakChargeTensor h G) (weakChargeTensor h G) = _
  rw [angularScalarPair_heat hn t hF hF hS hS, angularTensorPair_heat hn t hTensor hTensor hT hT]
  rfl

/-- Mixed energy against a physical second-order test, defined on L² charges
by the stationary integration by parts identity. -/
def weakChargeMixed (h : SmoothPair ρ A) (G : RoundL2 n) (J : RoundDomain n) : ℝ :=
  ⟪weakChargeLoad h G, roundH2L A h.2.1.continuous J⟫_ℝ

theorem weakChargeMixed_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {G : RoundL2 n} {g j : Amb n → ℝ} (hG : G =ᵐ[round n] g)
    (hg : ContDiff ℝ ∞ g) (hj : ContDiff ℝ ∞ j) :
    weakChargeMixed h G (smoothRoundH2 (round n) (round_support n) j hj) =
      mixedEnergy (weighted ρ) A g j := by
  rw [mixedEnergy_symm_smoothPair h g j,mixedEnergy_eq_integral_Lop hn h hj hg,
    weighted_integral_eq_mul h,weakChargeMixed,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weakCharge_representatives h hG).1,roundH2L_smooth_ae
    (τ := round n) (hτ := round_support n) hj h.2.1.continuous] with x hx hy
  change ⟪weakChargeLoad h G x, roundH2L A h.2.1.continuous
    (smoothRoundH2 (round n) (round_support n) j hj) x⟫_ℝ = ρ x*(g x*Lop A j x)
  rw [hx,hy]
  change Lop A j x*(ρ x*g x) = ρ x*(g x*Lop A j x)
  ring

end YauGap.Geometry
