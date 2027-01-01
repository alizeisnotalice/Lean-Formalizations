module
public import Gap.Recovery.Section10.PhaseProductScalarCosts
public import Gap.Recovery.ActualPhaseDefectCoefficientEq
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)




set_option maxHeartbeats 3200000 in
theorem coefficient_exterior_family (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(hℓ:0<ℓ)
    (hZero:∀l≥P.O.N ℓ,P.O.up ℓ l=0∧P.O.un ℓ l=0)(hh:0≤h)
    {Φ ζ:ℝ→ℝ}(hΦ:ContDiff ℝ 2 Φ)(hζ:ContDiff ℝ 2 ζ)
    {D U V E:ℝ}(hD:1≤D)(hU:0≤U)(hV:0≤V)(hE:0≤E)
    (hProf:∀v,|χ32 v|≤D∧|deriv χ32 v|≤D∧|Φ v|≤D∧|deriv Φ v|≤D∧|ζ v|≤D∧|deriv ζ v|≤D)
    (hBase:MemLp (Y.base S) 2 ((round (I k).dim).prod (dyadicLogTime P.indices T)))
    (hVol:r.s k*(∫z,‖Y.base S z‖^2∂(round (I k).dim).prod (dyadicLogTime P.indices T))≤U)
    (hStress:(∫z,⟪(I k).A z.1 (Y.base S z),Y.base S z⟫_ℝ∂(weighted (I k).ρ).prod (dyadicLogTime P.indices T))≤V)
    (hW:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*Y.unweightedWedgeCost S ℓ i t x)∂round (I k).dim)≤ENNReal.ofReal E):
    let ν:=dyadicLogTime P.indices T
    ∃ X:DyadicExteriorFamily (I k).dim P.indices T,
      X.form=Y.coefficientForm S ℓ Φ ζ∧X.derivative=Y.coefficientDerivative S ℓ Φ ζ∧
      r.s k*(∫z,‖X.form z‖^2∂(round (I k).dim).prod ν)≤D^4*U∧
      r.s k*(∫z,‖X.derivative z‖^2∂(round (I k).dim).prod ν)≤4*(D^3)^2*E∧
      (∫z,⟪(I k).A z.1 (X.form z),X.form z⟫_ℝ∂(weighted (I k).ρ).prod ν)≤D^4*V:=by
  intro ν
  let n:=(I k).dim
  let μ:=round n
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  have hD₀:0≤D:=zero_le_one.trans hD
  have hEbound (z:PhaseProduct n):|phaseCoefficientValue P ℓ Φ ζ z|≤D^2:=by
    unfold phaseCoefficientValue
    rw [abs_mul,pow_two]
    exact mul_le_mul ((hProf _).2.2.1) ((hProf _).2.2.2.2.1) (abs_nonneg _) hD₀
  obtain ⟨hL,hR,hA⟩:=phase_product_scalar_costs (p k) (I k).pair ν (Y.base_measurable S) hBase
    (phaseCoefficientValue_measurable P ℓ hΦ.continuous hζ.continuous) (sq_nonneg D) hEbound
  change MemLp (Y.coefficientForm S ℓ Φ ζ) 2 (μ.prod ν) at hL
  change (∫z,‖Y.coefficientForm S ℓ Φ ζ z‖^2∂μ.prod ν)≤(D^2)^2*(∫z,‖Y.base S z‖^2∂μ.prod ν) at hR
  change (∫z,⟪(I k).A z.1 (Y.coefficientForm S ℓ Φ ζ z),Y.coefficientForm S ℓ Φ ζ z⟫_ℝ∂(weighted (I k).ρ).prod ν)≤
    (D^2)^2*(∫z,⟪(I k).A z.1 (Y.base S z),Y.base S z⟫_ℝ∂(weighted (I k).ρ).prod ν) at hA
  have hR':(∫z,‖Y.coefficientForm S ℓ Φ ζ z‖^2∂μ.prod ν)≤D^4*U/s:=by
    refine hR.trans ?_
    rw [←pow_mul,show (2*2:ℕ)=4 by norm_num]
    apply (le_div_iff₀ hs).mpr
    calc
      _ = D^4*(s*(∫z,‖Y.base S z‖^2∂μ.prod ν)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hVol (pow_nonneg hD₀ _)
  have hV':(∫⁻z,ENNReal.ofReal (‖Y.coefficientForm S ℓ Φ ζ z‖^2)∂μ.prod ν)≤ENNReal.ofReal (D^4*U/s):=by
    rw [←ofReal_integral_eq_lintegral_ofReal (hL.integrable_norm_pow (p:=2) (by norm_num))
      (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hR'
  obtain ⟨hFm,hDm⟩:=Y.coefficientFields_measurable S ℓ hΦ hζ
  obtain ⟨X,hX,hXD,hVx,hDx⟩:=phase_exterior_from_actual_product P.indices _ _ hFm hDm
    (fun i hi t ht=>Y.coefficientSlice S ℓ hℓ hZero hΦ hζ hD₀ (fun v=>(hProf v).2.2.1)
      (fun v=>(hProf v).2.2.2.2.1) i hi t (mul_nonneg hh ht.1.le))
    (div_nonneg (mul_nonneg (pow_nonneg hD₀ _) hU) hs.le)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE) hs.le)
    hV' (Y.derivative_product_budget S ℓ hΦ hζ hD hE hProf hW)
  refine ⟨X,hX,hXD,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hVx hs.le).trans_eq (by field_simp [hs.ne'])
  · exact (mul_le_mul_of_nonneg_left hDx hs.le).trans_eq (by field_simp [hs.ne'])
  · rw [hX]
    refine hA.trans ?_
    rw [←pow_mul,show (2*2:ℕ)=4 by norm_num]
    exact mul_le_mul_of_nonneg_left hStress (pow_nonneg hD₀ _)
end ActualPhaseP32BaseData
end YauGap.Recovery
