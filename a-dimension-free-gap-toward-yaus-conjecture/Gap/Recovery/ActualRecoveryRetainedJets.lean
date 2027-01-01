module

public import Gap.Recovery.ActualRecoveryContextJets
public import Gap.Recovery.PhysicalRecoveryWindowBudget
public import Gap.Endpoint.CommonRetainedActivationContext
public import Gap.Angular.ActualClippingMajorant

@[expose] public noncomputable section

namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff NNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- The actual weighted graph representative has exactly its canonical
round gradient, even though the selected L² value is only Borel. -/
theorem recovery_weighted_domain_jet (p : RoundDensityBounds ρ) (u : RoundDomain n) :
    VolumeHOne (weightedH2Value p u) (roundH2Gradient u) := by
  have hV : weightedH2Value p u =ᵐ[round n] roundH2Value u :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (p.volumeToWeighted_ae (roundH2Value u))
  exact volumeHOne_congr_ae (roundDomain_volumeHOne u) hV.symm (EventuallyEq.rfl)

/-- Exact second-order domain of the original base positive-part marker. -/
def recoveryBaseMarkerDomain (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ) : RoundDomain n :=
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let ε := (coefficientOrderParameters L j).ε
  let θ := (coefficientOrderParameters L j).θ
  (LinearEquiv.ofBijective (obstacleZ p pair s (ε/2)).toLinearMap
    (bijective_obstacleZ hn p pair hs (half_pos (coefficientOrderParameters L j).ε_pos))).symm
    (Lp.posPart (weightedH2Value p (O.up j i)-Lp.const 2 (weighted ρ) (2*θ)))

theorem recoveryBaseMarkerDomain_value (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ) :
    let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
    weightedH2Value p (recoveryBaseMarkerDomain O j i) =
      positiveObstacleMarker hn p pair hs (coefficientOrderParameters L j).ε_pos
      (coefficientOrderParameters L j).θ (O.up j i) := rfl

/-- All first derivatives of the literal retained context. In particular
the fourth derivative is of the global majorant divided by the original
amplitude level, not a newly normalized majorant. -/
theorem recovery_retained_context_jets
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ) (m : RoundDomain n)
    (Q : CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))) {T : ℝ} (hTU : 2*T≤Q.U) :
    let ctx := O.retainedContext j i (weightedH2Value p m) Q
    ∃ dc : ℝ → Amb n → Fin 5 → Amb n,
      (∀ k,Measurable (fun z : ℝ × Amb n => dc z.1 z.2 k)) ∧
      (∀ t k,VolumeHOne (fun x=>recoveryContextGate T ctx t x k) (fun x=>dc t x k)) ∧
      (∀ t x,dc t x 0=(amplitudeLevel i)⁻¹ • gradS a x) ∧
      (∀ t x,dc t x 1=roundH2Gradient (recoveryBaseMarkerDomain O j i) x) ∧
      (∀ t x,dc t x 2=roundH2Gradient (O.up j i) x) ∧
      (∀ t x,dc t x 3=(amplitudeLevel i)⁻¹ • roundH2Gradient m x) ∧
      (∀ t∈Ioc 0 T,∀ x,dc t x 4=s⁻¹ • gradS (Q.scale t) x) := by
  intro ctx
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let F := recoveryBaseMarkerDomain O j i
  let c := (amplitudeLevel i)⁻¹
  let f (k : Fin 5) (x : Amb n) := (![c*a x,weightedH2Value p F x,weightedH2Value p (O.up j i) x,c*weightedH2Value p m x,0] : Fin 5 → ℝ) k
  let df (k : Fin 5) (x : Amb n) := (![c • gradS a x,roundH2Gradient F x,roundH2Gradient (O.up j i) x,c • roundH2Gradient m x,0] : Fin 5 → Amb n) k
  have hd (k : Fin 5) (hk : k≠4) : Measurable (df k) := by
    fin_cases k
    · exact (contDiff_gradS ha).continuous.measurable.const_smul c
    · exact (Lp.stronglyMeasurable _).measurable
    · exact (Lp.stronglyMeasurable _).measurable
    · exact (Lp.stronglyMeasurable (roundH2Gradient m)).measurable.const_smul c
    · exact (hk rfl).elim
  have hJ (k : Fin 5) (hk : k≠4) : VolumeHOne (f k) (df k) := by
    fin_cases k
    · exact volumeHOne_smul c (volumeHOne_of_smooth ha)
    · exact recovery_weighted_domain_jet p F
    · exact recovery_weighted_domain_jet p (O.up j i)
    · exact volumeHOne_smul c (recovery_weighted_domain_jet p m)
    · exact (hk rfl).elim
  have hSta (t : ℝ) (x : Amb n) (k : Fin 5) (hk : k≠4) : ctx t x k=f k x := by
    fin_cases k
    · change a x/amplitudeLevel i=c*a x
      rw [div_eq_mul_inv,mul_comm]
    · change positiveObstacleMarker hn p pair hs _ _ (O.up j i) x=weightedH2Value p F x
      rw [recoveryBaseMarkerDomain_value]
    · rfl
    · change weightedH2Value p m x/amplitudeLevel i=c*weightedH2Value p m x
      rw [div_eq_mul_inv,mul_comm]
    · exact (hk rfl).elim
  obtain ⟨dc,hm,hG,hS,hM⟩ := recovery_physical_context_jets Q hs hTU ctx
    (O.retainedContext_measurable j i _ Q) f df hd hJ hSta (fun _ _ => rfl)
  exact ⟨dc,hm,hG,fun t x => hS t x 0 (by decide),fun t x=>hS t x 1 (by decide),
    fun t x=>hS t x 2 (by decide),fun t x=>hS t x 3 (by decide),hM⟩

def recoveryWWindow (K : ℝ) : RecoveryWindow :=
  ⟨3/4,1,2,9/4,7/16,1/2,K,2*K,1/2,1,2,4⟩

theorem recoveryWWindow_valid {K : ℝ} (hK : 0<K) : (recoveryWWindow K).Valid := by
  unfold RecoveryWindow.Valid recoveryWWindow
  norm_num
  linarith

theorem recoveryWWindow_eq (K : ℝ) (z : Fin 5 → ℝ) :
    (recoveryWWindow K).value z=activationWeight K z := by
  simp only [recoveryWWindow,RecoveryWindow.value,activationPlateau,activationWeight]
  ring

end YauGap.Recovery
