module
public import Gap.Recovery.ActualPhaseM13Receiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

/-- The exact M13 budget of the strengthened common selection is
in the shape required by the full P25 projected assertion. -/
theorem phaseP25_mixed_angle_from_shared (Q :
    RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    {Pang : ℝ}
    (h : ∀ k,∀ η∈Ioc (0:ℝ) 1,
      ∀ W : {i // i∈(Q.row k).indices}→Amb (I (k+Q.offset)).dim→ℝ,
        (∀ i,Charge (W i) ∧ W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i.1).weight ∧
          raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i.1).law)→
        (∑ i∈(Q.row k).indices.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
          mixedTime (T₀ (k+Q.offset)) η (RoundNormal.angularI (I (k+Q.offset)).dim
            (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (I (k+Q.offset)).ρ (I (k+Q.offset)).A)
            (W i) (W i) (commonScaleFactor ((Q.row k).Q i.1) ((phasePlateauRoot (1/256) (1/8) 16 64)^2)))≤
          ENNReal.ofReal (Pang*r.s (k+Q.offset))) :
    ∀ k,∀ ε∈Ioc (0:ℝ) (1/2),
      ∀ W : ℕ→Amb (I (k+Q.offset)).dim→ℝ,
        (∀ i,Charge (W i))→
        (∀ i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
        (∀ i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)) := by
  intro k ε hε W hW hWrep hLaw
  have hε' : 2*ε∈Ioc (0:ℝ) 1 := ⟨mul_pos (by norm_num) hε.1,by linarith only [hε.2]⟩
  exact h k (2*ε) hε' (fun i=>W i.1) (fun i=>⟨hW i.1,hWrep i.1,hLaw i.1⟩)

end YauGap.Recovery
