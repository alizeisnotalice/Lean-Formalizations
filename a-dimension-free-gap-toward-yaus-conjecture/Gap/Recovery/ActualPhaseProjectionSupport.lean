module
public import Gap.Recovery.ActualPhaseCenterWeightSupport
public import Gap.Recovery.ActualPhaseSupportEnergy
public import Gap.Recovery.ActualPhaseResidualPair
public import Gap.Recovery.ActualPhaseBorelSupportRep

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

theorem actual_phase_restricted_weight_lower_round
    (hK : 0<K) (hj : j∈Finset.Icc 2 J)
    {W : ℕ→Amb (I k).dim→ℝ}
    (hWrep : ∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight)
    (i : ℕ) (hi : i∈P.indices) (t : ℝ) {a : ℝ} (ha : 0<a) :
    ∀ᵐ x ∂round (I k).dim,a<P.phaseWeight i t x→c j*(3/16:ℝ)^4≤
      actualPhaseRestrictedWeight (P.Q i) (W i) t x := by
  have hAC : round (I k).dim ≪ weighted (I k).ρ :=
    Measure.absolutelyContinuous_of_le_smul (p k).le_weighted
  have hl := hAC (actual_phase_restricted_weight_lower P hK hj hWrep i hi)
  filter_upwards [hl] with x hx hp
  exact hx t (ha.trans hp)

/-- The exact compact plateau used to split off the residual F-w.
On the true w-support the second multiplier has the sharp linear
bound in |F-w|, not merely a pointwise bound by 1. -/
def phaseP25Cutoff (a : ℝ) := phasePlateauRoot (a/4) (a/2) 1 2

theorem phaseP25Cutoff_smooth (a : ℝ) : ContDiff ℝ ∞ (phaseP25Cutoff a) :=
  phasePlateauRoot_smooth _ _ _ _

theorem phaseP25Cutoff_compact {a : ℝ} (ha : 0<a) : HasCompactSupport (phaseP25Cutoff a) :=
  phasePlateauRoot_compact (by linarith) (by norm_num)

theorem phaseP25Cutoff_zero {a x : ℝ} (ha : 0<a) (hx : x≤a/4) : phaseP25Cutoff a x=0 := by
  simp [phaseP25Cutoff,phasePlateauRoot,risingCutoff_zero (show a/4<a/2 by linarith) hx]

theorem phaseP25Cutoff_between (a x : ℝ) : phaseP25Cutoff a x∈Icc (0:ℝ) 1 :=
  phasePlateauRoot_between _ _ _ _ _

theorem phaseP25Cutoff_one {a x : ℝ} (ha : 0<a) (h₁ : a/2≤x) (h₂ : x≤1) : phaseP25Cutoff a x=1 := by
  simp [phaseP25Cutoff,phasePlateauRoot,risingCutoff_one (show a/4<a/2 by linarith) h₁,
    risingCutoff_zero (show (1:ℝ)<2 by norm_num) h₂]

theorem phaseP25_residual_bound {a w F u M : ℝ} (ha : 0<a) (hM : 0≤M) (hU : |u|≤M)
    (hw : u≠0→a<w) (hF : F∈Icc 0 1) :
    |u*(1-phaseP25Cutoff a F)|≤(2*M/a)*|F-w| := by
  have hχ := phaseP25Cutoff_between a F
  by_cases hu:u=0
  · rw [hu,zero_mul,abs_zero];positivity
  by_cases hF':a/2≤F
  · rw [phaseP25Cutoff_one ha hF' hF.2,sub_self,mul_zero,abs_zero];positivity
  have hGap : a/2≤|F-w| := by
    rw [abs_of_nonpos (by linarith only [ha,hw hu,lt_of_not_ge hF'] : F-w≤0)]
    linarith only [ha,hw hu,lt_of_not_ge hF']
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hχ.2)]
  refine (mul_le_mul hU (sub_le_self _ hχ.1) (sub_nonneg.mpr hχ.2) hM).trans ?_
  rw [mul_one]
  have h := mul_le_mul_of_nonneg_left hGap (show 0≤2*M/a by positivity)
  exact (show M=(2*M/a)*(a/2) by field_simp [ha.ne']).trans_le h

end YauGap.Recovery
