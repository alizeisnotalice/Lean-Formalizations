module
public import Gap.Recovery.ActualPhaseP31CoefficientSupport
public import Gap.Recovery.ActualPhaseP31CommonProfile
public import Gap.Recovery.ActualPhaseP18Tail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem actual_P31_marker_support_multiplier (μ:Measure (Amb n))
    {g W : Amb n→ℝ} {dg:Amb n→Amb n} {a B:ℝ}(ha:0<a)(hB:0≤B)
    (hW:∀ᵐx∂μ,0≤W x)(hG:∀ᵐx∂μ,|g x|≤B)
    (hSupp:∀ᵐx∂μ,W x<a→g x=0∧dg x=0) :
    let M:=1+B+a⁻¹+B^2/a
    0<M ∧ (∀ᵐx∂μ,|g x|≤M ∧ (g x)^2≤M*W x ∧ ((g x=0∧dg x=0)∨1≤M*W x)) := by
  intro M
  have hM:0<M:=by unfold M;positivity
  have h1:B≤M:=by unfold M; linarith only [inv_nonneg.mpr ha.le,div_nonneg (sq_nonneg B) ha.le]
  have h2:B^2/a≤M:=by unfold M; linarith only [hB,inv_nonneg.mpr ha.le]
  have h3:a⁻¹≤M:=by unfold M; linarith only [hB,div_nonneg (sq_nonneg B) ha.le]
  refine ⟨hM,?_⟩
  filter_upwards [hG,hW,hSupp] with x hx hw hSupp
  refine ⟨hx.trans h1,?_⟩
  by_cases h:W x<a
  · obtain ⟨hz,hz'⟩:=hSupp h
    simp [hz,hz',mul_nonneg hM.le hw]
  · have hle:a≤W x:=le_of_not_gt h
    have hsq:(g x)^2≤B^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hB2:B^2≤M*a:=(div_le_iff₀ ha).mp h2
    have hA:1≤M*a:=by
      have hh:=mul_le_mul_of_nonneg_right h3 ha.le
      rwa [inv_mul_cancel₀ ha.ne'] at hh
    exact ⟨hsq.trans (hB2.trans (mul_le_mul_of_nonneg_left hle hM.le)),Or.inr (hA.trans (mul_le_mul_of_nonneg_left hle hM.le))⟩

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

theorem actual_P31_second_input_support (S:ActualPhaseP18Data P δ C hδ)
    (hj:j∈Finset.Icc 2 J)(hK:0<K)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T) :
    let a:=c j*(3/16:ℝ)^4
    let w:=P.phaseWeight i t
    let dw:=S.wJets.d i t
    let W:=(P.Q i).weight
    ∀ᵐx∂round (I k).dim,W x<a→w x=0∧dw x=0 := by
  intro a w dw W
  have hG:VolumeHOne w dw:=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  have hwm:Measurable w:=(activationWeight_smooth K).continuous.measurable.comp (Measurable.of_uncurry_left (P.ctx_measurable i))
  have hzero:=volumeHOne_gradient_zero_on_value_zero (zero_lt_two.trans_le (I k).dim_ge) hG hwm
  have h := recovery_phase_windows_bounds hK
  have hSupp := P.phase_window_support (recoveryWWindow K) h.1 hj
  filter_upwards [hzero] with x hx hW
  have hw: w x=0:=by
    by_contra hnz
    have hp:0<(recoveryWWindow K).value (P.ctx i t x):=by
      rw [recoveryWWindow_eq]
      change ¬activationWeight K (P.ctx i t x)=0 at hnz
      exact lt_of_le_of_ne (activationWeight_le_one K (P.ctx i t x)).1 (Ne.symm hnz)
    exact (not_le_of_gt hW) (hSupp.2 i hi t x hp)
  exact ⟨hw,hx hw⟩

theorem actual_P31_fixed_input_support (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    {ℓ:ℕ}(hℓ:ℓ∈Finset.Icc 2 J)
    (hZero:∀l≥P.O.N ℓ,P.O.up ℓ l=0∧P.O.un ℓ l=0)
    (i:ℕ)(hi:i∈P.indices) :
    let a:=c ℓ*((coefficientOrderParameters L ℓ).θ)^4
    let W:=(P.Q i).weight
    ∀ᵐx∂round (I k).dim,W x<a→
      ((P.O.signedInput ℓ i).g x=0∧(P.O.signedInput ℓ i).dg x=0)∧
      ((P.O.tailInput ℓ i).g x=0∧(P.O.tailInput ℓ i).dg x=0) := by
  intro a W
  have hQ:=P.hQ i hi
  unfold W
  rw [hQ]
  filter_upwards [P.O.signed_order_common_support hℓ c hc (P.hq i hi) hZero,
    P.O.tail_order_common_support hℓ c hc (P.hq i hi) hZero] with x hx hy hw
  exact ⟨hx hw,hy hw⟩

end YauGap.Recovery
