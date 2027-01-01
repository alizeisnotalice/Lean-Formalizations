module
public import Gap.Recovery.Section10.PhaseP32PointwiseWedge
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




def unweightedWedgeCost (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)
    (i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=
    ‖wedgeComponents (phaseProductGradient S (x,i,t)) (Y.grad i (t,x))‖^2+
    ‖wedgeComponents (roundH2Gradient (P.O.signedDomain ℓ i) x) (Y.grad i (t,x))‖^2+
    ‖wedgeComponents (roundH2Gradient (P.O.tailDomain ℓ i) x) (Y.grad i (t,x))‖^2

theorem unweightedWedgeCost_measurable (S:ActualPhaseP18Data P δ C hδ)(ℓ i:ℕ):
    Measurable (Function.uncurry (Y.unweightedWedgeCost S ℓ i)):=by
  let n:=(I k).dim
  have hF:Measurable (fun z:ℝ×Amb n=>phaseProductGradient S (z.2,i,z.1)):=
    (phaseProductGradient_measurable S).comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hJ:Measurable (fun z:ℝ×Amb n=>roundH2Gradient (P.O.signedDomain ℓ i) z.2):=
    (Lp.stronglyMeasurable (roundH2Gradient (P.O.signedDomain ℓ i))).measurable.comp measurable_snd
  have hH:Measurable (fun z:ℝ×Amb n=>roundH2Gradient (P.O.tailDomain ℓ i) z.2):=
    (Lp.stronglyMeasurable (roundH2Gradient (P.O.tailDomain ℓ i))).measurable.comp measurable_snd
  have hG:=Y.grad_measurable i
  have hW (f:ℝ×Amb n→Amb n)(hf:Measurable f):
      Measurable (fun z=>‖wedgeComponents (f z) (Y.grad i z)‖^2):=
    ((continuous_wedgeComponents (n:=n)).measurable.comp (hf.prodMk hG)).norm.pow_const _
  exact ((hW _ hF).add (hW _ hJ)).add (hW _ hH)

set_option maxHeartbeats 1200000 in
theorem coefficientDerivative_bound (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)
    {Φ ζ:ℝ→ℝ}{D:ℝ}(hD:1≤D)
    (hProf:∀v,|χ32 v|≤D∧|deriv χ32 v|≤D∧|Φ v|≤D∧|deriv Φ v|≤D∧|ζ v|≤D∧|deriv ζ v|≤D)
    (i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    ‖Y.coefficientDerivative S ℓ Φ ζ (x,i,t)‖^2≤
      4*(amplitudeLevel i)^2*(D^3)^2*Y.unweightedWedgeCost S ℓ i t x:=by
  let F:=phaseProductValue S (x,i,t)
  let J₀:=roundH2Value (P.O.signedDomain ℓ i) x
  let H₀:=roundH2Value (P.O.tailDomain ℓ i) x
  have hD₀:0≤D:=zero_le_one.trans hD
  have ha:|Φ J₀*ζ H₀*deriv χ32 F|≤D^3:=by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (hProf J₀).2.2.1 (hProf H₀).2.2.2.2.1 (abs_nonneg _) hD₀)
      (hProf F).2.1 (abs_nonneg _) (mul_nonneg hD₀ hD₀)
  have hb:|χ32 F*ζ H₀*deriv Φ J₀|≤D^3:=by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (hProf F).1 (hProf H₀).2.2.2.2.1 (abs_nonneg _) hD₀)
      (hProf J₀).2.2.2.1 (abs_nonneg _) (mul_nonneg hD₀ hD₀)
  have hc:|χ32 F*Φ J₀*deriv ζ H₀|≤D^3:=by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (hProf F).1 (hProf J₀).2.2.1 (abs_nonneg _) hD₀)
      (hProf H₀).2.2.2.2.2 (abs_nonneg _) (mul_nonneg hD₀ hD₀)
  have he: Y.coefficientDerivative S ℓ Φ ζ (x,i,t)=
    amplitudeLevel i • wedgeComponents
      ((Φ J₀*ζ H₀*deriv χ32 F) • phaseProductGradient S (x,i,t)+
        (χ32 F*ζ H₀*deriv Φ J₀) • (roundH2Gradient (P.O.signedDomain ℓ i) x)+
        (χ32 F*Φ J₀*deriv ζ H₀) • (roundH2Gradient (P.O.tailDomain ℓ i) x))
      (Y.grad i (t,x)):=by
    unfold coefficientDerivative phaseCoefficientValue phaseCoefficientGradient defectCoefficientGradient
      weakProfileGradient weakProfile
    congr 2
    simp only [smul_add,smul_smul]
    dsimp only [F,J₀,H₀]
    module
  rw [he]
  exact phaseP32_three_wedge_bound _ _ _ _ _ _ _ _ (pow_nonneg hD₀ _) ha hb hc

end ActualPhaseP32BaseData
end YauGap.Recovery
