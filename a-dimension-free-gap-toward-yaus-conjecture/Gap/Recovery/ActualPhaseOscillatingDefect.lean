module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryDual
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet
public import Gap.Recovery.Section10.ActualPhaseP27CostLIntegral
public import Gap.Recovery.Section10.ActualPhasePredecessorTail
public import Gap.Recovery.ActualPhaseP25LimitAlgebra

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
set_option maxHeartbeats 2500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

theorem phase_oscillating_normal_defect (hK : 0<K)
    {φ : ℝ→ℝ} (hφ : Continuous φ) (hφB : ∀ v,|φ v|≤1)
    (i : ℕ) (hi : i∈P.indices) {t : ℝ} (ht : t∈Ioc 0 T) :
    normalDefect (I k).ρ (I k).A (phaseOscillating (P:=P) φ i t)≤16*p27Normal (P:=P) i t := by
  let n := (I k).dim
  let m := phaseOscillating (P:=P) φ i t
  let f := P.list.f i
  let ξ := fun x=>m x/f x
  let E := P.phaseSupportBand i t
  have hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
  have hs := r.scale_pos k
  have hm : Measurable m := phaseOscillating_measurable hφ.measurable i t
  have hξ : Measurable ξ := hm.div (P.list.f_smooth i).continuous.measurable
  have hOuter (x : Amb n) (hx : m x≠0) : 1/4<f x ∧ x∈E := by
    have hw : activationWeight K (P.ctx i t x)≠0 := by
      intro hw
      apply hx
      change risingCutoff (1/3) (2/3) (activationWeight K (P.ctx i t x))*φ (f x)=0
      rw [hw,risingCutoff_zero (by norm_num) (by norm_num),zero_mul]
    obtain ⟨hA,_,_,_,hS⟩ := activationWeight_support hK hw
    have e : f x=(P.ctx i t x) 0 := by
      change (amplitudeLevel i)⁻¹*r.a k x=r.a k x/amplitudeLevel i
      rw [div_eq_mul_inv,mul_comm]
    refine ⟨by rw [e];linarith only [hA.1],?_⟩
    have he : (P.ctx i t x) 0=r.a k x/amplitudeLevel i := rfl
    refine ⟨by rw [←he];exact ⟨by linarith only [hA.1],by linarith only [hA.2]⟩,?_⟩
    exact ⟨(le_div_iff₀ hs).mp (by change (1/8:ℝ)≤(P.ctx i t x) 4;linarith only [hS.1]),
      (div_le_iff₀ hs).mp (by change (P.ctx i t x) 4≤(16:ℝ);linarith only [hS.2])⟩
  have hξB : ∀ᵐ x ∂round n,|ξ x|≤4 := Eventually.of_forall fun x=>by
    by_cases hz:m x=0
    · simp [ξ,hz]
    have h := (hOuter x hz).1
    have hb := phaseOscillating_bound (P:=P) hφB i t x
    change |m x|≤1 at hb
    change |m x/f x|≤4
    rw [abs_div,abs_of_nonneg (show 0≤f x by linarith only [h])]
    exact (div_le_iff₀ (show 0<f x by linarith only [h])).mpr (by linarith only [hb,h])
  have hVal : ∀ᵐ x ∂round n,m x=ξ x*f x := Eventually.of_forall fun x=>by
    by_cases hz:m x=0
    · simp [ξ,hz]
    have h := (hOuter x hz).1
    unfold ξ
    field_simp [(by linarith only [h] : 0<f x).ne']
  have hSupp : ∀ᵐ x ∂round n,x∉E→ξ x=0 := Eventually.of_forall fun x hx=>by
    have h : m x=0 := by by_contra h;exact hx (hOuter x h).2
    simp [ξ,h]
  have hρf : MemLp ((I k).ρ*f) 2 (round n) := memLp_roundSupport (round_support n)
    ((I k).pair.1.continuous.mul (P.list.f_smooth i).continuous)
  have h := local_normal_defect_multiplier hn (I k).pair hρf hξ.aestronglyMeasurable hξB
    E (P.phaseSupportBand_measurable i t) hVal hSupp
  exact h.trans_eq (by change (4:ℝ)^2*p27Normal (P:=P) i t=16*p27Normal (P:=P) i t;norm_num)

end YauGap.Recovery
