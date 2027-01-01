module

public import Gap.Recovery.ClosedChargeDetector
public import Gap.Recovery.WeakBufferedCutoffJet
public import Gap.Recovery.WeakLocalFieldVolume

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Moving Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

private theorem detector_restricted_norm_bound {H : Type*} [NormedAddCommGroup H]
    {Y : Amb n → H} {X : Set (Amb n)} (hY : MemLp Y 2 (round n)) :
    (∫ x in X,‖Y x‖ ∂round n) ≤ Real.sqrt ((round n).real X)*
      Real.sqrt (∫ x in X,‖Y x‖^2 ∂round n) := by
  let ν := (round n).restrict X
  have h := integral_abs_mul_le_sqrt_mul_sqrt (memLp_const (1:ℝ) (μ := ν) (p := 2))
    ((hY.restrict (s := X)).norm)
  have hX : ν.real univ = (round n).real X := by simp [ν,measureReal_def]
  simpa only [abs_one,one_mul,abs_norm,one_pow,integral_const,smul_eq_mul,mul_one,hX] using h

private theorem weak_detector_tensor_norm_bound {B : Set (Amb n)} (hB : MeasurableSet B)
    {χ : Amb n → ℝ} (hχ : Measurable χ)
    (hχB : ∀ᵐ x ∂round n,0 ≤ χ x ∧ χ x ≤ 1)
    (hχ₀ : ∀ᵐ x ∂round n,x ∉ B → χ x = 0)
    {Z : Amb n → End n} (hZ : MemLp Z 2 (round n)) :
    Integrable (fun x => χ x*‖Z x‖) (round n) ∧
      (∫ x,χ x*‖Z x‖ ∂round n) ≤
        Real.sqrt ((round n).real B)*Real.sqrt (∫ x in B,hsSq (Z x) ∂round n) := by
  let J := tensorCoordinatesCLM n
  have hZi := (hZ.integrable (by norm_num)).norm
  have hI : Integrable (fun x => χ x*‖Z x‖) (round n) := by
    refine hZi.mono' (hχ.aestronglyMeasurable.mul hZi.aestronglyMeasurable) ?_
    filter_upwards [hχB] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1 (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have hM : ∀ᵐ x ∂round n,χ x*‖Z x‖ ≤ B.indicator (fun x => ‖Z x‖) x := by
    filter_upwards [hχB,hχ₀] with x hx hy
    by_cases hz : x ∈ B
    · rw [indicator_of_mem hz]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2
    · rw [indicator_of_notMem hz,hy hz,zero_mul]
  have hU := integral_mono_ae hI (hZi.indicator hB) hM
  rw [integral_indicator hB] at hU
  have hR : (∫ x in B,‖Z x‖^2 ∂round n) ≤ ∫ x in B,hsSq (Z x) ∂round n :=
    integral_mono ((hZ.integrable_norm_pow (p := 2) (by norm_num)).restrict)
      (((J.comp_memLp' hZ).integrable_norm_pow (p := 2) (by norm_num)).restrict)
      (fun x => round_opNorm_sq_le_hsSq (Z x))
  exact ⟨hI,hU.trans ((detector_restricted_norm_bound hZ).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _)))⟩

private theorem detectorCutoffProfile_flat (z : ℝ) (hz : 4*z-2 < 0) :
    deriv (detectorCutoffProfile 2) z = 0 := by
  have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 z] detectorCutoffProfile 2 := by
    have h : Continuous (fun z : ℝ => 4*z-2) := (continuous_const.mul continuous_id).sub continuous_const
    exact ((h.continuousAt (x := z)).eventually (gt_mem_nhds hz)).mono fun y hy =>
      (Real.smoothTransition.zero_of_nonpos hy.le).symm
  exact ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq he.symm).deriv

set_option maxHeartbeats 1500000 in
/-- The genuine weak one-row detector with the actual localized volume
and tensor bounds. No dimension enters the radial trace. -/
theorem weak_detector_row_budget :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, ∀ (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n},
      SmoothPair ρ A → ∀ {f b g ψ β : Amb n → ℝ} {dψ : Amb n → Amb n},
      ∀ hf : ContDiff ℝ ∞ f, ContDiff ℝ ∞ b → Measurable g → Measurable ψ → Measurable β →
      VolumeHOne ψ dψ →
      (∀ x,‖x‖ = Real.sqrt n → 0 ≤ ψ x ∧ ψ x ≤ β x ∧ β x ≤ 1) →
      ∀ {G B : ℝ}, (∀ x,‖x‖ = Real.sqrt n → |g x| ≤ G) →
      (∀ x,‖x‖ = Real.sqrt n → |ρ x*g x| ≤ B) →
      ∀ (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n)) {s t q γ c : ℝ},
      0 < s → 0 < t → t ≤ 1 → ∀ hq : 0 < q, 0 < γ → 0 ≤ c →
      (∀ x,‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS f x) →
      (∀ᵐ x ∂round n,ψ x ≠ 0 → b x = g x) →
      ∀ (μ ε : Measure (Amb n)) [IsFiniteMeasure μ] [IsFiniteMeasure ε],
      (∀ᵐ y ∂μ,‖y‖ = Real.sqrt n) →
      (ENNReal.ofReal c • μ ≤
        (weighted ρ).withDensity (fun y => ENNReal.ofReal (max (g y) 0))+ε) →
      let U := closedRecoveryPrimitive hn hq.le hg₂
      let W := smoothRoundH2 (round n) (round_support n) f hf - s⁻¹ • U
      let Z := correctedTensor ρ A s f b
      let R := fun x => roundH2Hess U x+normalChargeTensor ρ A g x-
        tensorRotationHeat hn q.toNNReal (normalChargeTensor ρ A g) x
      let ν := heatObservationLaw μ q
      let χ := detectorBufferedCutoff 2 ψ
      let X := {x | 0 < β x}
      let P := (s/t)*(round n).real X
      let E := s*(∫ x,‖dψ x‖^2 ∂round n)
      let J := s⁻¹*(∫ x in X,hsSq (Z x) ∂round n)
      let H := s⁻¹*(∫ x,hsSq (R x) ∂round n)
      c*μ.real univ ≤ (2*K*γ)*(Real.sqrt P*Real.sqrt E)+
        Real.sqrt P*Real.sqrt J+Real.sqrt P*Real.sqrt H+c*ν.real {x | χ x ≠ 1}+
        c*ν.real {x | γ < Real.sqrt t*‖roundH2Gradient W x‖}+
        ε.real univ+∫ y,max (-g y) 0 ∂weighted ρ := by
  obtain ⟨K,hK,hDer⟩ := detectorCutoffProfile_derivative_bound
  refine ⟨K,hK,?_⟩
  intro n hn ρ A hPair f b g ψ β dψ hf hb hg hψm hβm hψ hBounds G B hG hB hg₂ s t q γ c
    hs ht ht₁ hq hγ hc hCharge hLocal μ ε hμf hεf hμ hDom U W Z R ν χ X P E J H
  let dχ := fun x => deriv (detectorCutoffProfile 2) (ψ x) • dψ x
  let a := γ/Real.sqrt t
  have ha : 0 < a := div_pos hγ (Real.sqrt_pos.2 ht)
  have hXm : MeasurableSet X := measurableSet_lt measurable_const hβm
  have hχm : Measurable χ := (detectorCutoffProfile_smooth 2).continuous.measurable.comp hψm
  have hBox : ∀ᵐ x ∂round n,ψ x ∈ Icc (0:ℝ) 1 :=
    (round_support n).mono fun x hx => ⟨(hBounds x hx).1,(hBounds x hx).2.1.trans (hBounds x hx).2.2⟩
  have hχ : VolumeHOne χ dχ := detectorBufferedCutoff_weak_jet 2 hψ hBox
  have hχB : ∀ᵐ x ∂round n,0 ≤ χ x ∧ χ x ≤ 1 := ae_of_all _ (detectorBufferedCutoff_bounds 2 ψ)
  have hψZero : ∀ᵐ x ∂round n,x ∉ X → ψ x = 0 := by
    filter_upwards [round_support n] with x hx hX
    exact le_antisymm ((hBounds x hx).2.1.trans (le_of_not_gt hX)) (hBounds x hx).1
  have hχZero : ∀ᵐ x ∂round n,x ∉ X → χ x = 0 :=
    hψZero.mono fun x hx hX => detectorBufferedCutoff_zero (by rw [hx hX]; norm_num)
  have hDZero : ∀ᵐ x ∂round n,x ∉ X → dχ x = 0 := hψZero.mono fun x hx hX => by
    change deriv (detectorCutoffProfile 2) (ψ x) • dψ x = _
    rw [detectorCutoffProfile_flat (ψ x) (by rw [hx hX]; norm_num),zero_smul]
  have hχLocal : ∀ᵐ x ∂round n,χ x ≠ 0 → b x = g x := by
    filter_upwards [hLocal] with x hx hχx
    apply hx
    intro h0
    exact hχx (detectorBufferedCutoff_zero (by rw [h0]; norm_num))
  have hDet := closed_round_charge_detector hn hPair hf hb hg hχm hχ
    (fun x _ => detectorBufferedCutoff_bounds 2 ψ x) hG hB hg₂ hs hq ha hc hCharge hχLocal μ ε hμ hDom
  obtain ⟨_,hR,_⟩ := closedRecoveryTensorGeometry hn hPair hg hB hg₂ hq
  have hZ : MemLp Z 2 (round n) := memLp_roundSupport (round_support n)
    (((contDiff_roundHess hf).continuous.const_smul s).add (continuous_normalChargeTensor hPair hb.continuous))
  obtain ⟨hZi,hZI⟩ := weak_detector_tensor_norm_bound hXm hχm hχB hχZero hZ
  obtain ⟨hRi,hRI⟩ := weak_detector_tensor_norm_bound hXm hχm hχB hχZero hR
  have hRP : Real.sqrt ((round n).real X)*Real.sqrt (∫ x in X,hsSq (R x) ∂round n) ≤
      Real.sqrt P*Real.sqrt H := by
    have hRI' : Integrable (fun x => hsSq (R x)) (round n) :=
      ((tensorCoordinatesCLM n).comp_memLp' hR).integrable_norm_pow (p := 2) (by norm_num)
    have hRle := integral_mono_measure (show (round n).restrict X ≤ round n from Measure.restrict_le_self)
      (ae_of_all _ fun x => sq_nonneg ‖Geometry.tensorCoordinates (R x)‖) hRI' 
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRle) (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (show 0 ≤ (round n).real X from ENNReal.toReal_nonneg),← Real.sqrt_mul (show 0 ≤ P by
      exact mul_nonneg (div_nonneg hs.le ht.le) ENNReal.toReal_nonneg)]
    apply Real.sqrt_le_sqrt
    change _ ≤ (s/t)*(round n).real X*(s⁻¹*(∫ x,hsSq (R x) ∂round n))
    rw [show (s/t)*(round n).real X*(s⁻¹*(∫ x,hsSq (R x) ∂round n)) =
      t⁻¹*((round n).real X*(∫ x,hsSq (R x) ∂round n)) by field_simp <;> ring]
    have hR₀ : 0 ≤ ∫ x,hsSq (R x) ∂round n :=
      integral_nonneg (fun x => (sq_nonneg _).trans (round_opNorm_sq_le_hsSq (R x)))
    exact le_mul_of_one_le_left (mul_nonneg ENNReal.toReal_nonneg hR₀) ((one_le_inv₀ ht).2 ht₁)
  have hZP : Real.sqrt ((round n).real X)*Real.sqrt (∫ x in X,hsSq (Z x) ∂round n) ≤
      Real.sqrt P*Real.sqrt J := by
    rw [← Real.sqrt_mul (show 0 ≤ (round n).real X from ENNReal.toReal_nonneg),← Real.sqrt_mul (show 0 ≤ P by
      exact mul_nonneg (div_nonneg hs.le ht.le) ENNReal.toReal_nonneg)]
    apply Real.sqrt_le_sqrt
    change _ ≤ (s/t)*(round n).real X*(s⁻¹*(∫ x in X,hsSq (Z x) ∂round n))
    rw [show (s/t)*(round n).real X*(s⁻¹*(∫ x in X,hsSq (Z x) ∂round n)) =
      t⁻¹*((round n).real X*(∫ x in X,hsSq (Z x) ∂round n)) by field_simp <;> ring]
    have hR₀ : 0 ≤ ∫ x in X,hsSq (Z x) ∂round n :=
      integral_nonneg (fun x => (sq_nonneg _).trans (round_opNorm_sq_le_hsSq (Z x)))
    exact le_mul_of_one_le_left (mul_nonneg ENNReal.toReal_nonneg hR₀) ((one_le_inv₀ ht).2 ht₁)
  have hTensor : (∫ x,χ x*(‖Z x‖+‖R x‖) ∂round n) ≤ Real.sqrt P*Real.sqrt J+Real.sqrt P*Real.sqrt H := by
    simp_rw [mul_add]
    rw [integral_add hZi hRi]
    exact add_le_add (hZI.trans hZP) (hRI.trans hRP)
  have hD : (∫ x,‖dχ x‖ ∂round n) ≤ K*(Real.sqrt ((round n).real X)*Real.sqrt (∫ x,‖dψ x‖^2 ∂round n)) := by
    have hUi := hχ.2.1.norm.integrable (by norm_num)
    have hVi := (hψ.2.1.norm.integrable (by norm_num)).const_mul K
    have hV := integral_mono_ae hUi (hVi.indicator hXm) (by
      filter_upwards [hDZero] with x hx
      by_cases hx' : x ∈ X
      · rw [indicator_of_mem hx']
        change ‖deriv (detectorCutoffProfile 2) (ψ x) • dψ x‖ ≤ _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hDer 2 (ψ x)) (norm_nonneg _)
      · rw [hx hx',norm_zero,indicator_of_notMem hx'])
    rw [integral_indicator hXm,integral_const_mul] at hV
    have hCs := detector_restricted_norm_bound (X := X) hψ.2.1
    have hF := integral_mono_measure (show (round n).restrict X ≤ round n from Measure.restrict_le_self)
      (ae_of_all _ fun _ => sq_nonneg _) (hψ.2.1.integrable_norm_pow (p := 2) (by norm_num))
    exact hV.trans (mul_le_mul_of_nonneg_left
      (hCs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _))) hK)
  have hP : Real.sqrt P*Real.sqrt E =
      s/Real.sqrt t*(Real.sqrt ((round n).real X)*Real.sqrt (∫ x,‖dψ x‖^2 ∂round n)) := by
    unfold P E
    rw [Real.sqrt_mul (div_nonneg hs.le ht.le),Real.sqrt_mul hs.le,Real.sqrt_div hs.le]
    have hs₂ : Real.sqrt s*Real.sqrt s = s := by rw [← pow_two,Real.sq_sqrt hs.le]
    calc
      _ = (Real.sqrt s*Real.sqrt s)/Real.sqrt t*
          (Real.sqrt ((round n).real X)*Real.sqrt (∫ x,‖dψ x‖^2 ∂round n)) := by ring
      _ = _ := by rw [hs₂]
  have hGrad := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*s*a by positivity)
  rw [hP]
  have hSc : (2*s*a)*(K*(Real.sqrt ((round n).real X)*Real.sqrt (∫ x,‖dψ x‖^2 ∂round n))) =
      2*K*γ*(s/Real.sqrt t*(Real.sqrt ((round n).real X)*Real.sqrt (∫ x,‖dψ x‖^2 ∂round n))) := by
    unfold a
    ring
  rw [hSc] at hGrad
  have hSet : {x : Amb n | a < ‖roundH2Gradient W x‖} =
      {x | γ < Real.sqrt t*‖roundH2Gradient W x‖} := by
    ext x
    change γ/Real.sqrt t < ‖roundH2Gradient W x‖ ↔ γ < Real.sqrt t*‖roundH2Gradient W x‖
    rw [div_lt_iff₀ (Real.sqrt_pos.2 ht),mul_comm (Real.sqrt t)]
  dsimp only at hDet
  change c*μ.real univ ≤ 2*s*a*(∫ x,‖dχ x‖ ∂round n)+
    (∫ x,χ x*(‖Z x‖+‖R x‖) ∂round n)+
    c*ν.real ({x | χ x ≠ 1}∪{x | a < ‖roundH2Gradient W x‖})+ε.real univ+
      ∫ y,max (-g y) 0 ∂weighted ρ at hDet
  rw [hSet] at hDet
  have hUnion := mul_le_mul_of_nonneg_left
    (measureReal_union_le (μ := ν) {x | χ x ≠ 1} {x | γ < Real.sqrt t*‖roundH2Gradient W x‖}) hc
  rw [mul_add] at hUnion
  linarith only [hDet,hGrad,hTensor,hUnion]

end YauGap.Recovery
