module
public import Gap.Recovery.ActualPhaseP18Tail
public import Gap.Endpoint.SelectedWeakProjection

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Recovery InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

/-- Original unprojected assertion P25 applied to the SAME actual
retained family, for any bounded weak multiplier obeying the actual
P17 derivative multiplier condition and its original positive w support.
The support in the true amplitude interval and moving normal band is
derived from the literal activationWeight, not an alternate marker. -/
theorem actual_phase_P25_first_selected_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hK : 0<K) {a M N : ℝ} (ha : 0<a) (hM : 0≤M) (hN : 0≤N)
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
      (∫ x,‖dm k i t x‖^2*‖Y x‖^2 ∂round (I (k+Q.offset)).dim)≤N*roundFieldCost (I (k+Q.offset)).dim t Y) :
    Tendsto (fun k=>recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal ((roundTangentDualNorm (I (k+Q.offset)).dim t
        (fun x=>((amplitudeLevel i)⁻¹*((I (k+Q.offset)).ρ x*m k i t x)) •
          (I (k+Q.offset)).A x (gradS (r.a (k+Q.offset)) x)))^2)) /
      ENNReal.ofReal (r.s (k+Q.offset))) atTop (𝓝 0) := by
  let σ := fun k : ℕ=>k+Q.offset
  have hσ : StrictMono σ := fun _ _ h=>Nat.add_lt_add_right h _
  let I' := I∘σ
  let r' := restrictCommonResponses r hσ
  let p' k := p (σ k)
  let R k := (Q.row k).indices
  let T k := T₀ (σ k)
  let S k i := (Q.row k).Q i
  have hTL : Tendsto T atTop (𝓝 0) := Q.hTL.comp (tendsto_add_atTop_nat _)
  have hT₀ k : 0≤T k := (Q.hT k).1.le
  have hTU k i (hi : i∈R k) : 2*T k≤(S k i).U := (Q.wide k i hi).hU
  have hsupp k i (hi : i∈R k) t (ht : t∈Ioc 0 (T k)) :
      ∀ᵐ x ∂round (I' k).dim,¬(r'.a k x/amplitudeLevel i∈Icc (1/2:ℝ) 3 ∧
        x∈centralBand (1/8) 16 (r'.s k) (S k i).scale t)→m k i t x=0 ∧ dm k i t x=0 := by
    filter_upwards [hSupp k i hi t ht] with x hx hNot
    apply hx
    by_contra! hw
    have hw' : activationWeight K ((Q.row k).ctx i t x)≠0 := (ha.trans hw).ne'
    obtain ⟨h₀,_,_,_,h₄⟩ := activationWeight_support hK hw'
    have hA : r'.a k x/amplitudeLevel i∈Icc (1/2:ℝ) 3 :=
      ⟨by change (1/2:ℝ)≤(Q.row k).ctx i t x 0;linarith only [h₀.1],
       by change (Q.row k).ctx i t x 0≤(3:ℝ);linarith only [h₀.2]⟩
    have hSc : (S k i).scale t x/r'.s k∈Icc (1/8:ℝ) 16 :=
      ⟨by change (1/8:ℝ)≤(Q.row k).ctx i t x 4;linarith only [h₄.1],
       by change (Q.row k).ctx i t x 4≤(16:ℝ);linarith only [h₄.2]⟩
    exact hNot ⟨hA,⟨(le_div_iff₀ (r'.scale_pos k)).mp hSc.1,(div_le_iff₀ (r'.scale_pos k)).mp hSc.2⟩⟩
  exact selected_weak_first_projection_tendsto I' r' (fun k=>zero_lt_two.trans_le (I' k).dim_ge) p'
    S R T hT₀ hTL (by norm_num : (0:ℝ)<1/8) (by norm_num : (1/8:ℝ)≤16) hM hN hTU
    m dm hm hmB hsupp hMul

end YauGap.Recovery
