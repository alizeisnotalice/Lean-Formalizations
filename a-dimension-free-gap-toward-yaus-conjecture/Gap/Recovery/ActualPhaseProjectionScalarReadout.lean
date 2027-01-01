module
public import Gap.Recovery.ActualPhaseP23Tail
public import Gap.Recovery.ActualPhaseSupportEnergy
public import Gap.Recovery.ActualPhaseProjectionDual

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

theorem phaseOriginalBandCost_real_readout {δ C : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) {ε : ℝ} (hε : 0<ε)
    {D : ℕ→Set (ℝ×Amb (I k).dim)} (hD : ∀ i,MeasurableSet (D i))
    {χ : ℝ→ℝ} (hχ : Continuous χ) (hχB : ∀ x,χ x∈Icc 0 1)
    {i : ℕ} (hi : i∈P.indices) {t : ℝ} (ht : 0<t) (lo up : ℝ) :
    let d := gradS ((amplitudeLevel i)⁻¹ • r.a k)
    let R : Set (Amb (I k).dim) := {x|r.a k x/amplitudeLevel i∈Icc lo up}
    let U := fun x=>χ (S.second.F i (t,x))*exceptionalHeat ε (D i) t x*⟪(I k).A x (d x),d x⟫_ℝ
    phaseOriginalBandCost S ε D χ lo up i t=ENNReal.ofReal (∫ x in R,(I k).ρ x*U x ∂round (I k).dim) := by
  intro d R U
  let τ := weighted (I k).ρ
  have hR : MeasurableSet R := measurableSet_Icc.preimage ((r.smooth k).2.1.continuous.measurable.div_const _)
  have hd : Continuous d := (contDiff_gradS ((r.smooth k).2.1.const_smul (amplitudeLevel i)⁻¹)).continuous
  let g x := ⟪(I k).A x (d x),d x⟫_ℝ
  have hg : Continuous g := ((I k).pair.2.1.continuous.clm_apply hd).inner hd
  let q x := χ (S.second.F i (t,x))*exceptionalHeat ε (D i) t x
  have hq : Measurable q := (hχ.measurable.comp ((S.second.fields i hi).1.comp
    (measurable_const.prodMk measurable_id))).mul ((exceptionalHeat_measurable (hD i)).comp
    (measurable_const.prodMk measurable_id))
  have hqB : ∀ᵐ x ∂τ,q x∈Icc 0 1 := (I k).pair.2.2.1.2.1.mono fun x hx=>by
    have hp := exceptionalHeat_bound (zero_lt_two.trans_le (I k).dim_ge) hε (hD i) t hx
    exact ⟨mul_nonneg (hχB _).1 hp.1, (mul_le_of_le_one_right (hχB _).1 hp.2).trans (hχB _).2⟩
  have hqi : ∀ᵐ x ∂τ,‖q x‖≤1 := hqB.mono fun x hx=>by rw [Real.norm_of_nonneg hx.1];exact hx.2
  have hUi : Integrable U τ := by
    have hI := ((I k).pair.2.2.1.integrable hg).mul_bdd hq.aestronglyMeasurable hqi
    have he : (fun x=>g x*q x)=U := by funext x;unfold U g q;ring
    rwa [he] at hI
  have hU₀ : ∀ᵐ x ∂τ,0≤U x := by
    filter_upwards [(I k).pair.2.2.1.2.2.2.1,hqB] with x ha hb
    exact mul_nonneg hb.1 (ha.2.2.1 _)
  have hI0 : ∀ᵐ x ∂τ,0≤R.indicator U x := hU₀.mono fun x hx=>by
    by_cases hxR:x∈R
    · rwa [Set.indicator_of_mem hxR]
    · simp [hxR]
  have hEstate : phaseOriginalBandCost S ε D χ lo up i t =
      ∫⁻ x,ENNReal.ofReal (R.indicator U x) ∂τ := by
    apply lintegral_congr
    intro x
    change R.indicator (fun x=>ENNReal.ofReal (U x)) x=ENNReal.ofReal (R.indicator U x)
    by_cases hx:x∈R <;> simp [hx]
  rw [hEstate,← ofReal_integral_eq_lintegral_ofReal (hUi.indicator hR) hI0,
    weighted_integral_eq_mul (I k).pair,← integral_indicator hR]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by by_cases hx:x∈R <;> simp [hx]

theorem phase_projected_dual_congr_ae {n : ℕ} (t : ℝ) {U V : Amb n→RankThree n}
    (h : U=ᵐ[round n] V) : phaseProjectedDualNorm t U=phaseProjectedDualNorm t V := by
  unfold phaseProjectedDualNorm
  congr 1
  ext x
  have he (Y : SmoothTangentRankThree n) : roundRankThreePair n U Y.val=roundRankThreePair n V Y.val :=
    integral_congr_ae (h.mono fun y hy=>by dsimp only;rw [hy])
  simp_rw [he]

theorem phase_first_dual_congr_ae {n : ℕ} (t : ℝ) {U V : Amb n→Amb n}
    (h : U=ᵐ[round n] V) : roundTangentDualNorm n t U=roundTangentDualNorm n t V := by
  unfold roundTangentDualNorm
  congr 1
  ext x
  have he (Y : Amb n→Amb n) : (∫ x,⟪U x,Y x⟫_ℝ ∂round n)=(∫ x,⟪V x,Y x⟫_ℝ ∂round n) :=
    integral_congr_ae (h.mono fun y hy=>by dsimp only;rw [hy])
  simp_rw [he]

end YauGap.Recovery
