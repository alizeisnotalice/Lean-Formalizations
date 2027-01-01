module

public import Gap.Recovery.WeakShortTimeBracket
public import Gap.Recovery.WeakClippedBracketLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff Topology TensorProduct

local instance weakShortTimeBracketLimitMeasurableSpace {n : ℕ} : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance weakShortTimeBracketLimitBorelSpace {n : ℕ} : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

set_option maxHeartbeats 1200000 in
/-- The actual ordered (M:35) limit once the square budgets and the
clipped disagreement bound have been integrated. The cancellation
budget is the exact (M:36) term on the double heat law. -/
theorem actual_weak_short_time_bracket_limit
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k))
    {g : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ}
    (J : ∀ k,(L k).WeakRecoveryJets (hn k) (g k)) (β : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (hB : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hBoxVolume : ∀ k i t,∀ᵐ x ∂round (n k),0 ≤ β k i t x ∧ β k i t x ≤ 1)
    (hBox : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      ∀ᵐ p ∂(L k).observationLaw h 2, 0 ≤ β k p.1 p.2.1 p.2.2.2 ∧ β k p.1 p.2.1 p.2.2.2 ≤ 1)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (hZ : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      let z := RecoveryGradientList.weakPotentialBivector (J k) (fun t _ => t)
      let ν := (L k).observationLaw h 2
      MemLp z 2 ν ∧ (∫ p,‖z p‖^2 ∂ν) ≤ C*h^(-1/50 : ℝ))
    (hDisagreement : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      ((L k).observationLaw h 1).real {p | RecoveryGradientList.weakInitialLocalField (J k) p ≠
          RecoveryGradientList.weakClippedField (J k) (β k) h p} ≤ C*h^(49/800 : ℝ))
    (hSquare : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      let ν := (L k).observationLaw h 1
      let Y := RecoveryGradientList.weakClippedField (J k) (β k) h
      let D := fun p => ‖Y p-RecoveryGradientList.observeHeat Y p‖^2
      let A := fun p => ‖RecoveryGradientList.weakLocalAnnulusField (J k) p‖^2
      Integrable D ν ∧ Integrable A ν ∧ (∫ p,D p ∂ν) ≤ C*h^(73/200 : ℝ) ∧
        (∫ p,A p ∂ν) ≤ C*h^2)
    (hCancel : Tendsto (fun h => limsup (fun k => RecoveryGradientList.weakClippedCancellation (J k) (β k) h) atTop)
      (𝓝[>] 0) (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun h => limsup (fun k => ((L k).observationLaw h 1).real
      {p | η < ‖RecoveryGradientList.weakShortLocalField (J k) p‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  let m := fun h k => ((L k).observationLaw h 1).real {p | η < ‖RecoveryGradientList.weakShortLocalField (J k) p‖}
  let c := fun h k => RecoveryGradientList.weakClippedCancellation (J k) (β k) h
  let D := fun h : ℝ => C*h^(49/800 : ℝ)+(9/η^2)*(C*h^(73/200 : ℝ)+C*h^2)
  have hFinite (k : ℕ) : (L k).mass ≠ (⊤ : ℝ≥0∞) := ((hMass k).trans_lt ENNReal.ofReal_lt_top).ne
  have hBnd {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (k : ℕ) : m h k ≤ M := by
    have he := (L k).observationLaw_univ (hn k) hh.1 (by norm_num : (0:ℝ) < 1)
    have hm : (L k).observationLaw h 1 {p | η < ‖RecoveryGradientList.weakShortLocalField (J k) p‖} ≤ ENNReal.ofReal M :=
      (measure_mono (subset_univ _)).trans (he.le.trans (hMass k))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hM)
  have hM₀ (h : ℝ) (k : ℕ) : 0 ≤ m h k := ENNReal.toReal_nonneg
  have hCBnd {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) : IsBoundedUnder (· ≤ ·) atTop (c h) := by
    let Z := C*h^(-1/50 : ℝ)
    let K := h^(-1/16 : ℝ)
    have hK : 0 < K := Real.rpow_pos_of_pos hh.1 _
    have hZ₀ : 0 ≤ Z := mul_nonneg hC (Real.rpow_nonneg hh.1.le _)
    refine isBoundedUnder_of_eventually_le (a := 2*K*M+Real.sqrt (M*Z)) (Eventually.of_forall fun k => ?_)
    let ν := (L k).observationLaw h 2
    let Y := RecoveryGradientList.weakClippedField (J k) (β k) h
    let z := RecoveryGradientList.weakPotentialBivector (J k) (fun t _ => t)
    let _ : IsFiniteMeasure ν :=
      ⟨((L k).observationLaw_univ (hn k) hh.1 (by norm_num : (0:ℝ) < 2)).trans_lt (lt_top_iff_ne_top.2 (hFinite k))⟩
    have hZ' := (hZ k h hh).1
    have hY := RecoveryGradientList.weakClippedField_measurable (J k) (hB k) hh.1
    have hY₁ : ∀ᵐ p ∂ν, ‖Y p‖ ≤ 2*K := (hBox k h hh).mono fun p hp => by
      change ‖β k p.1 p.2.1 p.2.2.2 • radialDetector K ((L k).scaledGradient p-z p)‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hp.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (radialDetector_norm_le hK _)
    have hYI : Integrable Y ν := (integrable_const (2*K)).mono' hY.aestronglyMeasurable hY₁
    have hZInt : Integrable (fun p => ‖z p‖) ν := (hZ'.integrable (by norm_num)).norm
    have hMν : ν.real univ ≤ M := by
      change (ν univ).toReal ≤ _
      rw [show ν univ = (L k).mass from (L k).observationLaw_univ (hn k) hh.1 (by norm_num)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass k)).trans_eq (ENNReal.toReal_ofReal hM)
    have hI : (∫ p,‖Y p+z p‖ ∂ν) ≤ 2*K*ν.real univ+∫ p,‖z p‖ ∂ν := by
      have he := integral_mono_ae ((hYI.add (hZ'.integrable (by norm_num))).norm)
        ((integrable_const (2*K)).add hZInt)
        (hY₁.mono fun p hp => (norm_add_le _ _).trans (add_le_add_left hp _))
      change (∫ p,‖Y p+z p‖ ∂ν) ≤ ∫ p, (fun _ => 2*K) p+(fun p => ‖z p‖) p ∂ν at he
      rw [integral_add (integrable_const (2*K)) hZInt,integral_const,smul_eq_mul,mul_comm (ν.real univ) (2*K)] at he
      exact he
    have hJ := integral_abs_mul_le_sqrt_mul_sqrt
      (memLp_const (1:ℝ) (μ := ν) (p := 2)) hZ'.norm
    simp only [abs_one,one_mul,abs_norm,one_pow,integral_const,smul_eq_mul,mul_one] at hJ
    change (∫ p, ‖Y p+z p‖ ∂ν) ≤ _
    refine hI.trans (add_le_add (mul_le_mul_of_nonneg_left hMν (by positivity)) (hJ.trans ?_))
    rw [Real.sqrt_mul hM]
    exact mul_le_mul (Real.sqrt_le_sqrt hMν) (Real.sqrt_le_sqrt (hZ k h hh).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hP {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (k : ℕ) : m h k ≤ D h+(3/η)*c h k := by
    obtain ⟨hD,hA,hDb,hAb⟩ := hSquare k h hh
    let Y := RecoveryGradientList.weakClippedField (J k) (β k) h
    let Z := RecoveryGradientList.weakPotentialBivector (J k) (fun t _ => t)
    let ν := (L k).observationLaw h 2
    let : IsFiniteMeasure ν :=
      ⟨((L k).observationLaw_univ (hn k) hh.1 (by norm_num : (0:ℝ) < 2)).trans_lt (lt_top_iff_ne_top.2 (hFinite k))⟩
    have hK : 0 < h^(-1/16 : ℝ) := Real.rpow_pos_of_pos hh.1 _
    have hZ' := (hZ k h hh).1
    have hY := RecoveryGradientList.weakClippedField_measurable (J k) (hB k) hh.1
    have hYI : Integrable Y ν := Integrable.of_bound hY.aestronglyMeasurable (2*h^(-1/16 : ℝ))
      ((hBox k h hh).mono fun p hp => by
        change ‖β k p.1 p.2.1 p.2.2.2 • radialDetector (h^(-1/16 : ℝ))
          (RecoveryGradientList.weakInitialLocalField (J k) p)‖ ≤ _
        rw [norm_smul,Real.norm_of_nonneg hp.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (radialDetector_norm_le hK _))
    have hZm := RecoveryGradientList.weakPotentialBivector_measurable (J k) (q := fun t _ => t) measurable_fst
    have hSlice (i : ι k) (t r : ℝ) : Integrable (fun x => Y (i,t,r,x)+Z (i,t,r,x)) (round (n k)) :=
      (RecoveryGradientList.weakClippedField_slice_integrable (J k) (hB k) (hBoxVolume k) hh.1 i t r).add
        ((RecoveryGradientList.weakPotentialBivector_slice_memLp (J k) (fun t _ => t) i t r).integrable (by norm_num))
    obtain ⟨he,heb⟩ := (L k).observationLaw_heat_norm_weak (hn k) hh.1 (hY.add hZm) hSlice
      (hYI.add (hZ'.integrable (by norm_num))).norm
    have hp := RecoveryGradientList.weakShortLocalField_probability (J k) (hB k) (hBoxVolume k)
      hh.1 hη (hFinite k) hD hA he
    dsimp only [m,D,c]
    exact hp.trans (by gcongr <;> first
      | exact hDisagreement k h hh
      | exact heb)
  have hPosTime : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hUpperTime : ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1/8 :=
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (gt_mem_nhds (by norm_num))
  have hRight : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 (1/8 : ℝ) := hPosTime.and hUpperTime
  have hDecay : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have hp (a : ℝ) (ha : 0 < a) : Tendsto (fun h : ℝ => C*h^a) (𝓝 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.const_mul C
      rwa [Real.zero_rpow ha.ne',mul_zero] at h
    have h₂ := ((continuous_id.pow 2).continuousAt.tendsto.const_mul C :
      Tendsto (fun h : ℝ => C*h^(2:ℕ)) (𝓝 0) (𝓝 (C*(0:ℝ)^2)))
    have h := (hp (49/800) (by norm_num)).add
      (((hp (73/200) (by norm_num)).add h₂).const_mul (9/η^2))
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  change Tendsto (fun h => limsup (m h) atTop) (𝓝[>] 0) (𝓝 0)
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro a ha
    exact hRight.mono fun h hh => ha.trans_le (le_limsup_of_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (hBnd hh)))
      (fun b hb => by obtain ⟨k,hk⟩ := hb.exists; exact (hM₀ h k).trans hk))
  · intro ε hε
    have hSmall : ∀ᶠ h in 𝓝[>] (0:ℝ), D h < ε/4 := hDecay.eventually (gt_mem_nhds (by positivity))
    have hCan : ∀ᶠ h in 𝓝[>] (0:ℝ), limsup (c h) atTop < η*ε/12 := hCancel.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hSmall,hCan,hRight] with h hSmall hCan hh
    have he := eventually_lt_of_limsup_lt hCan (hCBnd hh)
    have hl : limsup (m h) atTop ≤ ε/2 := by
      apply limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (Frequently.of_forall (hM₀ h)))
      filter_upwards [he] with k hk
      have h₁ := mul_lt_mul_of_pos_left hk (show 0 < 3/η by positivity)
      have h₂ : (3/η)*(η*ε/12) = ε/4 := by field_simp <;> ring
      rw [h₂] at h₁
      linarith only [hP hh k,hSmall,h₁]
    exact hl.trans_lt (by linarith only [hε])

end YauGap.Recovery
