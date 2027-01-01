module
public import Gap.Recovery.ActualPhaseP25SharedTail
public import Gap.Recovery.Section10.ActualPhaseOscillatingMultiplier

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

theorem actual_phase_P26_oscillating_projected_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hV : 0≤V) (hPg : 0≤Pgrad) (hPv : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {Pang : ℝ} (hPa : 0≤Pang)
    (hAngle : ∀ k,∀ ε∈Ioc (0:ℝ) (1/2),
      ∀ W : ℕ→Amb (I (k+Q.offset)).dim→ℝ,
        (∀ i,Charge (W i))→
        (∀ i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
        (∀ i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {θ : ℝ→ℝ} (hθ : ContDiff ℝ ∞ θ) {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hθB : ∀ v,|θ v|≤M) (hθD : ∀ v,|deriv θ v|≤N)
    (N₀ : ∀ k,PhaseNormalSampling (I (k+Q.offset)).A) :
    Tendsto (fun k=>ENNReal.ofReal ((r.s (k+Q.offset))⁻¹)*
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal ((phaseProjectedDualNorm t
        (phaseProjectedCharge (I (k+Q.offset)).ρ (N₀ k)
         (ActualPhaseP18Data.phaseOscillating (P:=Q.row k) θ i t)
         (gradS ((Q.row k).list.f i))))^2))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hP18⟩ := actual_phase_P18_selected_tail Q hj hK hV hPg hPv hL
  let S k : ActualPhaseP18Data (Q.row k) 1 C (by norm_num) := Classical.choice (hP18 k 1 (by norm_num))
  obtain ⟨U,hU,hMult⟩ := selected_phase_oscillating_multiplier L j hj c hc hK hθ hM hN hθB hθD
  let m k := ActualPhaseP18Data.phaseOscillating (P:=Q.row k) θ
  let dm k := (S k).phaseOscillatingD θ
  have h := actual_phase_P25_combined_selected_tail Q hZero hj hK hV hPg hPv hL hPa hAngle
    (show (0:ℝ)<1/4 by norm_num) hM hU m dm
    (fun k i hi t ht=>(S k).phaseOscillating_jet hθ i hi ht)
    (fun k i hi t ht=>Eventually.of_forall fun x=>ActualPhaseP18Data.phaseOscillating_bound hθB i t x)
    (fun k i hi t ht=>(S k).phaseOscillating_support hθ i hi ht)
    (fun k i hi t ht Y hY hTan=>hMult I r p Nmin (Q.hJ k) (Q.row k) (Q.wide k) (Q.normal k)
      (S k) i hi ht (ht.2.trans ((Q.hT k).2.trans (by norm_num))) Y hY hTan) N₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _=>bot_le)
  intro k
  have hs := r.scale_pos (k+Q.offset)
  dsimp only
  rw [ENNReal.ofReal_inv_of_pos hs,div_eq_mul_inv,mul_comm (ENNReal.ofReal (r.s (k+Q.offset)))⁻¹]
  exact mul_le_mul' (recoveryBracket_mono_ae _ _ _ (fun i hi=>Eventually.of_forall fun t=>le_add_of_nonneg_right bot_le)) le_rfl

end YauGap.Recovery
