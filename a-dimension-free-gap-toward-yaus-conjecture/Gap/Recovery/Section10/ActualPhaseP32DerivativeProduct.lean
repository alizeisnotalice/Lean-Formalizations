module
public import Gap.Recovery.Section10.PhaseProductExteriorReceiver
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




set_option maxHeartbeats 1600000 in
theorem derivative_product_budget (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ){Φ ζ:ℝ→ℝ}
    (hΦ:ContDiff ℝ 2 Φ)(hζ:ContDiff ℝ 2 ζ){D E:ℝ}(hD:1≤D)(hE:0≤E)
    (hProf:∀v,|χ32 v|≤D∧|deriv χ32 v|≤D∧|Φ v|≤D∧|deriv Φ v|≤D∧|ζ v|≤D∧|deriv ζ v|≤D)
    (hW:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*Y.unweightedWedgeCost S ℓ i t x)∂round (I k).dim)≤ENNReal.ofReal E):
    (∫⁻z,ENNReal.ofReal (‖Y.coefficientDerivative S ℓ Φ ζ z‖^2)∂(round (I k).dim).prod (dyadicLogTime P.indices T))≤
      ENNReal.ofReal ((4*(D^3)^2*E)/(r.s k)):=by
  let μ:=round (I k).dim
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let C₀:=4*(D^3)^2/s
  have hC₀:0≤C₀:=by unfold C₀;positivity
  let U i t:=∫⁻x,ENNReal.ofReal (s*Y.unweightedWedgeCost S ℓ i t x)∂μ
  have hU (i:ℕ):Measurable (U i):=
    ((Y.unweightedWedgeCost_measurable S ℓ i).const_mul s).ennreal_ofReal.lintegral_prod_right'
  have hMeas:Measurable (Y.coefficientDerivative S ℓ Φ ζ):=(Y.coefficientFields_measurable S ℓ hΦ hζ).2
  rw [lintegral_prod_symm _ (hMeas.norm.pow_const (2:ℕ)).ennreal_ofReal.aemeasurable]
  have hW':recoveryBracket P.indices P.list.weight T U≤ENNReal.ofReal E:=hW
  have hWeight (i:ℕ):P.list.weight i=ENNReal.ofReal ((amplitudeLevel i)^2):=by
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  have hB:=dyadic_integral_dom_recoveryBracket P.indices T P.list.weight (C:=ENNReal.ofReal C₀) U hU hW'
    (fun z=>∫⁻x,ENNReal.ofReal (‖Y.coefficientDerivative S ℓ Φ ζ (x,z)‖^2)∂μ) ?_
  · rw [←ENNReal.ofReal_mul hC₀] at hB
    refine hB.trans_eq ?_
    congr 1
    unfold C₀
    ring
  · intro i hi t ht
    rw [hWeight,←ENNReal.ofReal_mul hC₀,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    rw [←ENNReal.ofReal_mul (mul_nonneg hC₀ (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hh:=Y.coefficientDerivative_bound S ℓ hD hProf i t x
    refine hh.trans_eq ?_
    unfold C₀
    field_simp [hs.ne']
end ActualPhaseP32BaseData
end YauGap.Recovery
