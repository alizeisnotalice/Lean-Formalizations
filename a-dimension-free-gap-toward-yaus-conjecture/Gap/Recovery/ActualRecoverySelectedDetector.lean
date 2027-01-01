module
public import Gap.Recovery.ActualRecoverySelectedDiagonal

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology

namespace RecoveryRetainedSelection
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

def η (i : ℕ) (t : ℝ) (x : Amb (I k).dim) := (recoveryEtaWindow K).value (P.ctx i t x)
def g := P.list.localRecoveryCharge P.η
def ψ := recoveryPhysicalGate P.indices T (fun i t x=>(recoveryPsiWindow K).value (P.ctx i t x))
def β := recoveryPhysicalGate P.indices T (fun i t x=>(recoveryBetaWindow K).value (P.ctx i t x))
def ε := P.list.localRecoveryError P.η
def V := fun i=>recoveryBandWeight (P.Q i)

def correctedCost (_P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) : ℝ := ∫ x,(r.s k)⁻¹*hsSq (correctedTensor (I k).ρ (I k).A (r.s k) (r.a k) (r.b k) x) ∂round (I k).dim

def errorCost (_P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) : ℝ := 2*(5*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48))*
        (∫ x,4* |r.a k x| * |r.b k x-r.a k x| ∂weighted (I k).ρ)

theorem correctedCost_nonneg : 0≤P.correctedCost :=
  integral_nonneg fun _=>mul_nonneg (inv_nonneg.mpr (r.scale_pos k).le) (sq_nonneg _)

theorem errorCost_nonneg : 0≤P.errorCost := by
  unfold errorCost
  have hL₁ : 0≤Real.log (128:ℝ) := Real.log_nonneg (by norm_num)
  have hL₂ : 0≤Real.log ((2^52:ℝ)*128) := Real.log_nonneg (by norm_num)
  exact mul_nonneg (by positivity) (integral_nonneg fun _=>by positivity)

end RecoveryRetainedSelection

set_option maxHeartbeats 3500000 in
/-- Uniform exact detector readiness on any of the retained physical
selections, with the original same-family gradient/volume budget and
the same response-chain. The normalized displacement is deliberately
not used here: that is the independent remaining original M:28. -/
theorem selected_recovery_detector_uniform
    (L : NNReal) (j : ℕ) (hj : 2≤j) (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    {K V Pgrad Pvol : ℝ} (hK : 0<K) (hV : 0≤V) (hPgrad : 0≤Pgrad) (hPvol : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) :
    ∃ D≥0,∃ B₀≥0,∃ E>0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (hT : 0<T) (hT₁ : T≤1)
      (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Bwide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (hTail : ∀ i∈P.indices,(2/3:ℝ)*(T^96/(P.Q i).U^144)≤(1/8)/2)
      (hNorm : (graphClipNorm (p k) (I k).pair (r.s k)
        (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
      (hM : (graphClipNorm (p k) (I k).pair (r.s k) (recoverySelectedMajorant I r p k))^2≤V)
      (hB : (graphClipNorm (p k) (I k).pair (r.s k)
        (smoothGraphMap (I k).dim ⟨r.b k,(r.smooth k).2.2.1⟩))^2≤V)
      (hVolume : (∑ i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*
        ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(P.Q i).volumeBandBudget))≤ENNReal.ofReal Pvol)
      (hBand : (∑ i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ t,∫⁻ x in centralBand (1/8) 16 (r.s k) (P.Q i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy (P.Q i) t x) ∂(P.Q i).law ∂logTime T))≤ENNReal.ofReal Pgrad),
      Nonempty (RecoveryDetectorReady P.list (zero_lt_two.trans_le (I k).dim_ge) (I k).A
        P.g P.V P.ψ P.β P.ε D B₀ (E*P.correctedCost) P.errorCost (E*(P.correctedCost+T))) := by
  obtain ⟨D,hD,B₀,hB₀,E,hE,hReady⟩ := actual_recovery_retained_detector_ready L j hj c hc hK hV hPgrad hPvol
  refine ⟨D,hD,B₀,hB₀,E,hE,?_⟩
  intro I B r p Nmin J k T α hJ hT hT₁ P Bwide hTail hNorm hM hB hVolume hBand
  let b : SmoothSphereTests (I k).dim := ⟨r.b k,(r.smooth k).2.2.1⟩
  let d : SmoothSphereTests (I k).dim := ⟨r.c₂ k,(r.smooth k).2.2.2⟩
  have hab := roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
      (r.smooth k).2.1 (r.smooth k).2.2.1 (fun x hx=>(r.chain k x hx).2.1)
  have hbd := roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
      (r.smooth k).2.2.1 (r.smooth k).2.2.2 (fun x hx=>(r.chain k x hx).2.2)
  have hCharge := fun x hx=>potential_charge_of_chain (I k).pair (fun y hy=>(r.chain k y hy).2.1) (x:=x) hx
  exact hReady (zero_lt_two.trans_le (I k).dim_ge) (I k).dim_ge (p k) (I k).pair (r.scale_pos k)
    (r.smooth k).2.1 b d hab hbd hCharge P.O hJ P.indices P.hN P.hq P.Q P.hQ P.hPos hT hT₁
    Bwide hTail hNorm hL hM hB (r.unit_mass k) hVolume hBand

end YauGap.Recovery
