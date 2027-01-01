module
public import Gap.Recovery.Section10.ActualPhaseP30RowPair
public import Gap.Recovery.Section10.PhaseNonnegativeDyadic
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
open ActualPhaseP18Data

def phaseRowEnergyBracket {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h:ℝ):ℝ≥0∞:=
  recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal |phaseRowPair (P:=P) hφ hφB u h i t|)

def phaseRowAnnulusBracket {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h h':ℝ):ℝ≥0∞:=
  recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal |∫x,⟪(I k).A x (u i t x),
    roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t-phaseScaledGraph (P:=P) hφ hφB h' i t) x⟫_ℝ∂weighted (I k).ρ|)

set_option maxHeartbeats 1300000 in
theorem phaseRowEnergy_step {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h h':ℝ)(hh':0≤h')
    (hu:∀i∈P.indices,Measurable (Function.uncurry (u i)))
    (hU:∀i∈P.indices,∀ᵐ t∂logTime T,MemLp (u i t) 2 (round (I k).dim)):
    phaseRowEnergyBracket (P:=P) hφ hφB u h≤phaseRowAnnulusBracket (P:=P) hφ hφB u h h'+
      phaseRowEnergyBracket (P:=P) hφ hφB u h':=by
  let A i t:=ENNReal.ofReal |∫x,⟪(I k).A x (u i t x),
    roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t-phaseScaledGraph (P:=P) hφ hφB h' i t) x⟫_ℝ∂weighted (I k).ρ|
  let B i t:=ENNReal.ofReal |phaseRowPair (P:=P) hφ hφB u h' i t|
  unfold phaseRowEnergyBracket phaseRowAnnulusBracket
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>A i t+B i t) ?_).trans_eq ?_
  · intro i hi
    filter_upwards [hU i hi] with t ht
    unfold A B
    rw [←phaseRowPair_annulus hφ hφB u h h' i t ht,←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [sub_add_cancel] using abs_add_le (phaseRowPair (P:=P) hφ hφB u h i t-phaseRowPair (P:=P) hφ hφB u h' i t)
      (phaseRowPair (P:=P) hφ hφB u h' i t)
  · unfold recoveryBracket
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hAE:AEMeasurable (phaseRowPair (P:=P) hφ hφB u h' i) (logTime T):=phaseRowPair_aemeasurable (P:=P) hφ hφB u h' hh' i (hu i hi)
    have hB:AEMeasurable (B i) (logTime T):=
      (continuous_abs.measurable.ennreal_ofReal.comp_aemeasurable hAE)
    rw [lintegral_add_right' (A i) hB,mul_add]
end YauGap.Recovery
