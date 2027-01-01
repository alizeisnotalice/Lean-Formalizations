module

public import Gap.Endpoint.RetainedBands
public import Gap.Endpoint.ActualSignedObstacle
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter
open scoped ENNReal

/-- Distinct dyadic amplitude windows in (P:10) are disjoint, including at
shared endpoints. -/
theorem dyadic_amplitude_band_disjoint {i j : ℕ} (h : i ≠ j) {b : ℝ}
    (hi : b ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i))
    (hj : b ∈ Ico (amplitudeLevel j) (2*amplitudeLevel j)) : False := by
  rcases lt_or_gt_of_ne h with hij | hji
  · have hp := amplitudeLevel_strictMono.monotone (Nat.succ_le_of_lt hij)
    rw [amplitudeLevel_succ] at hp
    exact (not_lt_of_ge (hp.trans hj.1)) hi.2
  · have hp := amplitudeLevel_strictMono.monotone (Nat.succ_le_of_lt hji)
    rw [amplitudeLevel_succ] at hp
    exact (not_lt_of_ge (hp.trans hi.1)) hj.2

/-- Actual retained cutoff sets from the normalized dyadic windows. The
squared error includes both obstacle losses and the mask-response error.
The large majorant loss is measured just once against the common law. -/
theorem retained_marker_mass_lower {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) [IsProbabilityMeasure τ] (I : Finset ℕ) (a M : Ω → ℝ)
    (q u F ep em : ℕ → Ω → ℝ) (ha : Measurable a) (hM : Measurable M)
    (hq : ∀ i ∈ I, Measurable (q i)) (hu : ∀ i ∈ I, Measurable (u i))
    (hF : ∀ i ∈ I, Measurable (F i)) (hep : ∀ i ∈ I, Measurable (ep i)) (hem : ∀ i ∈ I, Measurable (em i))
    {K : ℝ} (hK : 0 < K)
    (hPoint : ∀ i ∈ I, ∀ᵐ x ∂τ, 0 ≤ ep i x ∧ 0 ≤ em i x ∧
      u i x = q i x-ep i x ∧ q i x-(2*(ep i x+em i x)+1/16) ≤ F i x) :
    let B i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}
    let Y i := {x | x ∈ B i ∧ 1/2 ≤ F i x ∧ 1/2 ≤ u i x ∧ M x ≤ K*amplitudeLevel i}
    let E i x := |q i x-a x/amplitudeLevel i|+ep i x+em i x
    let w i := ENNReal.ofReal (amplitudeLevel i)^2
    (∀ i ∈ I, MeasurableSet (Y i)) ∧ (∑ i ∈ I, w i*τ (B i)) ≤ (∑ i ∈ I, w i*τ (Y i)) +
      64*(∑ i ∈ I, w i*∫⁻ x in B i, ENNReal.ofReal ((E i x)^2) ∂τ) +
        ENNReal.ofReal (K⁻¹)^2*(∫⁻ x, ENNReal.ofReal ((M x)^2) ∂τ) := by
  let B i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}
  let Y i := {x | x ∈ B i ∧ 1/2 ≤ F i x ∧ 1/2 ≤ u i x ∧ M x ≤ K*amplitudeLevel i}
  let E i x := |q i x-a x/amplitudeLevel i|+ep i x+em i x
  let w i := ENNReal.ofReal (amplitudeLevel i)^2
  let R i := B i ∩ {x | 1/8 < E i x}
  let G i := B i ∩ {x | K*amplitudeLevel i < M x}
  have hB (i : ℕ) : MeasurableSet (B i) := measurableSet_Ico.preimage ha
  have hE (i : ℕ) (hi : i ∈ I) : Measurable (E i) :=
    ((continuous_abs.measurable.comp ((hq i hi).sub (ha.div_const (amplitudeLevel i)))).add (hep i hi)).add (hem i hi)
  have hR (i : ℕ) (hi : i ∈ I) : MeasurableSet (R i) := (hB i).inter (measurableSet_lt measurable_const (hE i hi))
  have hG (i : ℕ) : MeasurableSet (G i) := (hB i).inter (measurableSet_lt measurable_const hM)
  have hSplit (i : ℕ) (hi : i ∈ I) : τ (B i) ≤ τ (Y i)+τ (R i)+τ (G i) := by
    have hAE : ∀ᵐ x ∂τ, x ∈ B i → x ∈ (Y i ∪ R i) ∪ G i := by
      filter_upwards [hPoint i hi] with x hx hxb
      by_cases hbadE : 1/8 < E i x
      · exact Or.inl (Or.inr ⟨hxb,hbadE⟩)
      by_cases hbadM : K*amplitudeLevel i < M x
      · exact Or.inr ⟨hxb,hbadM⟩
      have hLo : 1 ≤ a x/amplitudeLevel i := (one_le_div (amplitudeLevel_pos i)).mpr hxb.1
      have hQ := neg_abs_le (q i x-a x/amplitudeLevel i)
      have hErr := le_of_not_gt hbadE
      obtain ⟨hp,hm,hU,hFx⟩ := hx
      change |q i x-a x/amplitudeLevel i|+ep i x+em i x ≤ 1/8 at hErr
      have hAbs := abs_nonneg (q i x-a x/amplitudeLevel i)
      exact Or.inl (Or.inl ⟨hxb,by linarith only [hErr,hLo,hQ,hFx,hAbs],
        by linarith only [hErr,hLo,hQ,hU,hm],le_of_not_gt hbadM⟩)
    exact (measure_mono_ae hAE).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have hErr (i : ℕ) (hi : i ∈ I) : τ (R i) ≤ 64*∫⁻ x in B i, ENNReal.ofReal ((E i x)^2) ∂τ := by
    have hh : τ (R i) = ∫⁻ x in B i, {x | 1/8 < E i x}.indicator (fun _ => (1:ℝ≥0∞)) x ∂τ := by
      rw [lintegral_indicator_const (measurableSet_lt measurable_const (hE i hi)), one_mul,
        Measure.restrict_apply (measurableSet_lt measurable_const (hE i hi)),inter_comm]
    rw [hh,← lintegral_const_mul' _ _ (by simp : (64 : ℝ≥0∞) ≠ ∞)]
    apply lintegral_mono
    intro x
    by_cases hbad : 1/8 < E i x
    · rw [indicator_of_mem hbad]
      have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) hbad.le 2
      change 1 ≤ (64 : ℝ≥0∞)*ENNReal.ofReal ((E i x)^2)
      rw [← (show ENNReal.ofReal (64:ℝ) = (64:ℝ≥0∞) by norm_num),← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hSq]
    · rw [indicator_of_notMem hbad]
      exact zero_le
  have hMaj : (∑ i ∈ I, w i*τ (G i)) ≤ ENNReal.ofReal (K⁻¹)^2*∫⁻ x, ENNReal.ofReal ((M x)^2) ∂τ := by
    let P := fun x => ENNReal.ofReal (K⁻¹)^2*ENNReal.ofReal ((M x)^2)
    have hRep (i : ℕ) : w i*τ (G i) = ∫⁻ x, (G i).indicator (fun _ => w i) x ∂τ :=
      (lintegral_indicator_const (μ := τ) (hG i) (w i)).symm
    have hPi (i : ℕ) (x : Ω) (hx : x ∈ G i) : w i ≤ P x := by
      have hPos := mul_pos hK (amplitudeLevel_pos i)
      have hMi := pow_le_pow_left₀ (amplitudeLevel_pos i).le (show amplitudeLevel i ≤ K⁻¹*M x by
        have hh : K*amplitudeLevel i < M x := hx.2
        have hb : amplitudeLevel i*K ≤ M x := by simpa only [mul_comm K] using hh.le
        rw [mul_comm K⁻¹,← div_eq_mul_inv,le_div_iff₀ hK]
        exact hb) 2
      have h0 := hPos.trans hx.2
      change ENNReal.ofReal (amplitudeLevel i)^2 ≤ ENNReal.ofReal (K⁻¹)^2*ENNReal.ofReal ((M x)^2)
      rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le, ← ENNReal.ofReal_pow (inv_nonneg.mpr hK.le),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hMi.trans_eq (by ring))
    simp_rw [hRep]
    rw [← lintegral_finsetSum I (fun i _ => measurable_const.indicator (hG i)), ← lintegral_const_mul' _ _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro x
    change (∑ i ∈ I, (G i).indicator (fun _ => w i) x) ≤ P x
    classical
    by_cases hh : ∃ i ∈ I, x ∈ G i
    · obtain ⟨i,hi,hx⟩ := hh
      rw [Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx]
      · exact hPi i x hx
      · intro j hj hji
        apply indicator_of_notMem
        intro hjx
        exact dyadic_amplitude_band_disjoint hji hjx.1 hx.1
    · have hZero (i : ℕ) (hi : i ∈ I) : (G i).indicator (fun _ => w i) x = 0 :=
        indicator_of_notMem (fun hx => hh ⟨i,hi,hx⟩) _
      simp only [Finset.sum_congr rfl hZero,Finset.sum_const_zero,zero_le]
  refine ⟨?_,?_⟩
  · intro i hi
    exact (hB i).inter ((measurableSet_le measurable_const (hF i hi)).inter
      ((measurableSet_le measurable_const (hu i hi)).inter (measurableSet_le hM measurable_const)))
  change (∑ i ∈ I, w i*τ (B i)) ≤ _
  calc
    _ ≤ ∑ i ∈ I, w i*(τ (Y i)+τ (R i)+τ (G i)) := Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl (hSplit i hi)
    _ = (∑ i ∈ I, w i*τ (Y i))+(∑ i ∈ I, w i*τ (R i))+(∑ i ∈ I, w i*τ (G i)) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ _ := by
      refine add_le_add (add_le_add le_rfl ?_) hMaj
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => ((mul_le_mul' le_rfl (hErr i hi))).trans_eq (by
        change w i*(64*∫⁻ x in B i, ENNReal.ofReal ((E i x)^2) ∂τ) =
          64*(w i*(∫⁻ x in B i, ENNReal.ofReal ((E i x)^2) ∂τ))
        rw [← mul_assoc,mul_comm (w i) 64,mul_assoc])

end YauGap.Endpoint
