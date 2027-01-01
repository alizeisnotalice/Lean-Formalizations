module
public import Gap.Recovery.ActualPhaseP25Second
public import Gap.Recovery.ActualPhaseM13TailReceiver
public import Gap.Recovery.Section10.ActualM13SelectedTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

theorem actual_phase_P25_combined_from_shared_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hV : 0≤V) (hPg : 0≤Pgrad) (hPv : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {Pang : ℝ} (hPa : 0≤Pang)
    (hShared : ∀ k,∀ η∈Ioc (0:ℝ) 1,
              ∀ W : {i // i∈(Q.row k).indices}→Amb (I (k+Q.offset)).dim→ℝ,
                (∀ i,Charge (W i) ∧ W i =ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i.1).weight ∧
                  raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i.1).law) →
                (∑ i∈(Q.row k).indices.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
                  mixedTime (T₀ (k+Q.offset)) η (RoundNormal.angularI (I (k+Q.offset)).dim
                    (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (I (k+Q.offset)).ρ (I (k+Q.offset)).A)
                    (W i) (W i) (commonScaleFactor ((Q.row k).Q i.1) ((phasePlateauRoot (1/256) (1/8) 16 64)^2)))≤
                        ENNReal.ofReal (Pang*r.s (k+Q.offset)) ∧
                (∑ i∈(Q.row k).indices.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
                  mixedTime (T₀ (k+Q.offset)) η (RoundNormal.angularIHat (I (k+Q.offset)).dim
                    (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (I (k+Q.offset)).ρ (I (k+Q.offset)).A)
                    (W i) (W i) (commonScaleFactor ((Q.row k).Q i.1) ((phasePlateauRoot (1/256) (1/8) 16 64)^2)))≤
                        ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {a M N₀ : ℝ} (ha : 0<a) (hM : 0≤M) (hN₀ : 0≤N₀)
    (m : ∀ k,ℕ→ℝ→Amb (I (k+Q.offset)).dim→ℝ)
    (dm : ∀ k,ℕ→ℝ→Amb (I (k+Q.offset)).dim→Amb (I (k+Q.offset)).dim)
    (hm : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),VolumeHOne (m k i t) (dm k i t))
    (hmB : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),
      ∀ᵐ x ∂round (I (k+Q.offset)).dim,|m k i t x|≤M)
    (hSupp : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),
      ∀ᵐ x ∂round (I (k+Q.offset)).dim,(Q.row k).phaseWeight i t x≤a→m k i t x=0 ∧ dm k i t x=0)
    (hMul : ∀ k i,i∈(Q.row k).indices→∀ t∈Ioc 0 (T₀ (k+Q.offset)),
      ∀ Y : Amb (I (k+Q.offset)).dim→Amb (I (k+Q.offset)).dim,ContDiff ℝ ∞ Y→
      (∀ x,‖x‖=Real.sqrt (I (k+Q.offset)).dim→⟪Y x,x⟫_ℝ=0)→
      (∫ x,‖dm k i t x‖^2*‖Y x‖^2 ∂round (I (k+Q.offset)).dim)≤N₀*roundFieldCost (I (k+Q.offset)).dim t Y)
    (N : ∀ k,PhaseNormalSampling (I (k+Q.offset)).A) :
    Tendsto (fun k=>recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal ((phaseProjectedDualNorm t (phaseProjectedCharge (I (k+Q.offset)).ρ
        (N k) (m k i t) (gradS ((amplitudeLevel i)⁻¹ • r.a (k+Q.offset)))))^2)+
        ENNReal.ofReal ((roundTangentDualNorm (I (k+Q.offset)).dim t
          (fun x=>((amplitudeLevel i)⁻¹*((I (k+Q.offset)).ρ x*m k i t x)) •
            (I (k+Q.offset)).A x (gradS (r.a (k+Q.offset)) x)))^2)) /
      ENNReal.ofReal (r.s (k+Q.offset))) atTop (𝓝 0) := by
  have hAngle := phaseP25_mixed_angle_from_shared Q (fun k η hη W hW => (hShared k η hη W hW).1)
  exact actual_phase_P25_combined_selected_tail Q hZero hj hK hV hPg hPv hL hPa hAngle
    ha hM hN₀ m dm hm hmB hSupp hMul N

/-- One fixed physical Borel normal-sampling witness per true input, independent
of all retained rows, moving times and auxiliary parameters. -/
def recoveryPhaseNormalSampling (I : ℕ→Input) (k : ℕ) : PhaseNormalSampling (I k).A :=
  Classical.choice (exists_phase_normal_sampling (zero_lt_two.trans_le (I k).dim_ge) (I k).pair)

end YauGap.Recovery
