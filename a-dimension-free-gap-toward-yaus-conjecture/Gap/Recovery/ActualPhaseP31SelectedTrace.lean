module
public import Gap.Recovery.ActualPhaseP31SelectedCostData

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256:ℝ) 64 T}
  {Pgrad Pang:ℝ}

def P31FisherBudget (D Pgrad:ℝ):ℝ:=
  2*commonBandLength (1/256) 64*72+8*D^2*Pgrad

set_option maxHeartbeats 2000000 in
theorem P31SelectedCosts.fisher_bound (Y:P31SelectedCosts P Bwide Pgrad Pang)
    (hPg:0≤Pgrad){D:ℝ}(hD:∀x,|deriv phaseP31CommonProfile x|≤D):
    (∑i∈P.indices.attach,P.list.weight i.val*actualP31CommonFisher P.Q (Y.J₀ i.val i.property))≤ENNReal.ofReal (P31FisherBudget D Pgrad)∧
    (∑i∈P.indices.attach,P.list.weight i.val*sourceCost (P.Q i.val) T
        (actualP31CommonDerivative (Y.J₀ i.val i.property)))≤ENNReal.ofReal (P31FisherBudget D Pgrad)∧
    ∀i(hi:i∈P.indices),sourceCost (P.Q i) T (actualP31CommonDerivative (Y.J₀ i hi))≠⊤:=by
  have hP:=phaseP31CommonProfile_requirements
  have hL:=commonBandLength_nonneg (show (0:ℝ)<1/256 by norm_num) (show (1/256:ℝ)≤64 by norm_num)
  have H:=actual_P31_common_fisher_family P.indices P.list.weight P.Q Bwide
    hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hD Y.J₀ (K₀:=72) (by simpa using Y.base) Y.gradient
  unfold P31FisherBudget
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity :0≤2*commonBandLength (1/256) 64),
    ENNReal.ofReal_mul (by norm_num :0≤(2:ℝ)),ENNReal.ofReal_mul (by positivity :0≤8*D^2),
    ENNReal.ofReal_mul (by norm_num :0≤(8:ℝ))] 
  simpa only [ENNReal.ofReal_ofNat] using H

end YauGap.Recovery
