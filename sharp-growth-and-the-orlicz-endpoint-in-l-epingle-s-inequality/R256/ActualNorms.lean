module

public import Mathlib
public import R256.Allocation
public import R256.Orlicz
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! ## R256.ActualVariation -/

@[expose] public section

/-! Actual discrete variation and weighted spaces on a filtered probability space.
No variation estimate is assumed as a field of a structure. -/

namespace R256.Actual
open Set MeasureTheory Filter Finset
open scoped ENNReal BigOperators ProbabilityTheory

variable {H : Type*} [NormedAddCommGroup H]

def increment (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) (i : Fin n) : ℝ :=
  ‖m (π i.succ) - m (π i.castSucc)‖

noncomputable def rPartition (r : ℝ) (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ i, increment m π i ^ r) ^ (1/r))

noncomputable def variationR (r : ℝ) (m : ℕ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℕ, if StrictMono π then rPartition r m π else 0

noncomputable def variationRUpTo (r : ℝ) (m : ℕ → H) (T : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℕ,
    if StrictMono π ∧ ∀ i, π i ≤ T then rPartition r m π else 0

theorem rPartition_le_variationR (r : ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) (hπ : StrictMono π) :
    rPartition r m π ≤ variationR r m := by
  unfold variationR
  apply le_iSup_of_le n
  apply le_iSup_of_le π
  simp [hπ]

theorem variationRUpTo_mono (r : ℝ) (m : ℕ → H) :
    Monotone (variationRUpTo r m) := by
  intro T U hTU
  unfold variationRUpTo
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π ∧ ∀ i, π i ≤ T
  · have hπU : StrictMono π ∧ ∀ i, π i ≤ U := ⟨hπ.1, fun i => (hπ.2 i).trans hTU⟩
    simp only [hπ, if_true]
    apply le_iSup_of_le n
    apply le_iSup_of_le π
    simp [hπU]
  · simp [hπ]

theorem variationR_eq_iSup_trunc (r : ℝ) (m : ℕ → H) :
    variationR r m = ⨆ T, variationRUpTo r m T := by
  apply le_antisymm
  · unfold variationR
    refine iSup_le fun n => iSup_le fun π => ?_
    by_cases hπ : StrictMono π
    · let T := π (Fin.last n)
      have hbound (i : Fin (n+1)) : π i ≤ T := hπ.monotone (Fin.le_last i)
      have h : StrictMono π ∧ ∀ i, π i ≤ T := ⟨hπ, hbound⟩
      rw [if_pos hπ]
      have hle : rPartition r m π ≤ variationRUpTo r m T := by
        unfold variationRUpTo
        apply le_iSup_of_le n
        apply le_iSup_of_le π
        simp [h]
      exact hle.trans (le_iSup _ T)
    · simp [hπ]
  · refine iSup_le fun T => ?_
    unfold variationRUpTo
    refine iSup_le fun n => iSup_le fun π => ?_
    by_cases hπ : StrictMono π ∧ ∀ i, π i ≤ T
    · simpa [hπ] using rPartition_le_variationR r m π hπ.1
    · simp [hπ]

section MeasurableVariation
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

theorem measurable_rPartition (r : ℝ) (m : ℕ → Ω → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => rPartition r (fun k => m k x) π) := by
  unfold rPartition increment
  fun_prop

theorem measurable_variationR (r : ℝ) (m : ℕ → Ω → H) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => variationR r (fun k => m k x)) := by
  unfold variationR
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π
  · simpa [hπ] using measurable_rPartition r m π hm
  · simp [hπ]

theorem measurable_variationRUpTo (r : ℝ) (m : ℕ → Ω → H) (hm : ∀ k, Measurable (m k)) (T : ℕ) :
    Measurable (fun x => variationRUpTo r (fun k => m k x) T) := by
  unfold variationRUpTo
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π ∧ ∀ i, π i ≤ T
  · simpa [hπ] using measurable_rPartition r m π hm
  · simp [hπ]

theorem ae_variation_congr {μ : Measure Ω} (r : ℝ) (m m' : ℕ → Ω → H)
    (h : ∀ k, m k =ᵐ[μ] m' k) :
    (fun x => variationR r (fun k => m k x)) =ᵐ[μ]
      (fun x => variationR r (fun k => m' k x)) := by
  have hh : ∀ᵐ x ∂μ, ∀ k, m k x = m' k x := ae_all_iff.mpr h
  filter_upwards [hh] with x hx
  rw [show (fun k => m k x) = fun k => m' k x from funext hx]

end MeasurableVariation

end R256.Actual

end

/-! ## R256.ActualLuxemburg -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

theorem intervalIntegrable_PsiAlpha {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    IntervalIntegrable (fun t => 2 * t / (orliczL t)^α) volume 0 u := by
  apply IntervalIntegrable.mono_fun' ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
  · rw [uIoc_of_le hu]
    have hc : ContinuousOn (fun t : ℝ => 2 * t / (orliczL t)^α) (Ioc 0 u) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hL : ContinuousAt orliczL t := by
        unfold orliczL
        have h1 : ContinuousAt (fun s : ℝ => Real.exp (Real.exp 1) + 1/s) t :=
          continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt ht0))
        have h2 := h1.log (ne_of_gt (show 0 < Real.exp (Real.exp 1) + 1/t by positivity))
        exact h2.log (ne_of_gt (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg ht0)))
      have hpow : ContinuousAt (fun t => (orliczL t)^α) t :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (orliczL_pos ht0)))).comp hL
      exact (ContinuousAt.div (continuous_const.mul continuous_id).continuousAt hpow
        (ne_of_gt (Real.rpow_pos_of_pos (orliczL_pos ht0) _))).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hu]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hL := one_le_orliczL ht0
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))]
    exact div_le_self (by positivity) (Real.one_le_rpow hL hα)

theorem monotoneOn_PsiAlpha {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (orliczPsiAlpha α) (Ici 0) := by
  intro u hu v hv huv
  unfold orliczPsiAlpha
  apply intervalIntegral.integral_mono_interval le_rfl hu huv
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (by linarith [ht.1]) (Real.rpow_nonneg (le_of_lt (orliczL_pos ht.1)) _)
  · exact intervalIntegrable_PsiAlpha hα hv

theorem measurable_PsiAlpha_nonneg {α : ℝ} (hα : 0 ≤ α) :
    Measurable (fun u : ℝ => orliczPsiAlpha α (max 0 u)) := by
  apply Monotone.measurable
  intro u v huv
  apply monotoneOn_PsiAlpha hα
  · change 0 ≤ max 0 u
    exact le_max_left 0 u
  · change 0 ≤ max 0 v
    exact le_max_left 0 v
  · exact max_le_max le_rfl huv

noncomputable def modular (Φ : ℝ → ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) (b : ℝ) : ℝ :=
  ∑ i, Φ (increment m π i / b)

noncomputable def luxPartition (Φ : ℝ → ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  sInf {v | ∃ b : ℝ, 0 < b ∧ modular Φ m π b ≤ 1 ∧ v = ENNReal.ofReal b}

noncomputable def variationLux (Φ : ℝ → ℝ) (m : ℕ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℕ, if StrictMono π then luxPartition Φ m π else 0

noncomputable def luxRat (Φ : ℝ → ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ modular Φ m π (q : ℝ) ≤ 1 then ENNReal.ofReal (q : ℝ) else ⊤

theorem modular_antitone_pos (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    modular Φ m π c ≤ modular Φ m π b := by
  have hc := hb.trans_le hbc
  unfold modular
  apply Finset.sum_le_sum
  intro i hi
  have hpos : 0 ≤ increment m π i := norm_nonneg _
  exact hΦ (div_nonneg hpos hc.le) (div_nonneg hpos hb.le)
    (div_le_div_of_nonneg_left hpos hb hbc)

theorem luxPartition_eq_rat (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) :
    luxPartition Φ m π = luxRat Φ m π := by
  apply le_antisymm
  · unfold luxRat
    apply le_iInf
    intro q
    by_cases hq : 0 < q ∧ modular Φ m π (q : ℝ) ≤ 1
    · rw [if_pos hq]
      apply sInf_le
      exact ⟨(q : ℝ), by exact_mod_cast hq.1, hq.2, rfl⟩
    · simp [hq]
  · by_contra! hh
    have ⟨v, hv, hlt⟩ := sInf_lt_iff.mp (show sInf _ < luxRat Φ m π from hh)
    obtain ⟨b, hb, hmod, rfl⟩ := hv
    obtain ⟨q, hq, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    change ENNReal.ofReal b < ENNReal.ofReal (q : ℝ) at hq1
    change ENNReal.ofReal (q : ℝ) < luxRat Φ m π at hq2
    have hqreal : 0 < (q : ℝ) := by
      rw [← ENNReal.ofReal_pos]
      exact lt_of_le_of_lt bot_le hq1
    have hqb : b < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hqreal).mp hq1
    have hqpos : 0 < q := by exact_mod_cast hb.trans hqb
    have hmodq := (modular_antitone_pos Φ hΦ m π hb hqb.le).trans hmod
    have hle := iInf_le
      (fun q : ℚ => if 0 < q ∧ modular Φ m π (q : ℝ) ≤ 1 then ENNReal.ofReal (q : ℝ) else ⊤) q
    rw [if_pos ⟨hqpos,hmodq⟩] at hle
    exact (not_lt_of_ge hle) hq2

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

theorem measurable_modular_PsiAlpha {α : ℝ} (hα : 0 ≤ α) (m : ℕ → Ω → H)
    {n : ℕ} (π : Fin (n+1) → ℕ) (b : ℝ) (hb : 0 < b) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => modular (orliczPsiAlpha α) (fun k=>m k x) π b) := by
  unfold modular
  apply Finset.measurable_sum
  intro i hi
  have h : Measurable (fun x => increment (fun k=>m k x) π i / b) := by
    unfold increment
    fun_prop
  have hcomp := (measurable_PsiAlpha_nonneg hα).comp h
  convert hcomp using 1
  funext x
  simp only [Function.comp_apply]
  rw [max_eq_right (div_nonneg (show 0 ≤ increment (fun k=>m k x) π i from norm_nonneg _) hb.le)]

theorem measurable_luxPartition_PsiAlpha {α : ℝ} (hα : 0 ≤ α) (m : ℕ → Ω → H)
    {n : ℕ} (π : Fin (n+1) → ℕ) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => luxPartition (orliczPsiAlpha α) (fun k=>m k x) π) := by
  simp only [luxPartition_eq_rat _ (monotoneOn_PsiAlpha hα), luxRat]
  apply Measurable.iInf
  intro q
  by_cases hq : 0 < q
  · simp only [hq, true_and]
    exact Measurable.ite (measurableSet_le
      (measurable_modular_PsiAlpha hα m π _ (by exact_mod_cast hq) hm) measurable_const)
      measurable_const measurable_const
  · simp [hq]

theorem measurable_variationLux_PsiAlpha {α : ℝ} (hα : 0 ≤ α) (m : ℕ → Ω → H)
    (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => variationLux (orliczPsiAlpha α) (fun k=>m k x)) := by
  unfold variationLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π
  · simpa [hπ] using measurable_luxPartition_PsiAlpha hα m π hm
  · simp [hπ]

end Measurable

end R256.Actual

end

/-! ## R256.ActualAllocation -/

@[expose] public section

/-! The true length allocation (U1) for arbitrary paths on the actual interval [0,1].
Using open windows changes no integral bound, and gives lower semicontinuous powered
oscillation even without continuity of the path in its time variable. -/
namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def windowTerm (r : ℝ) (m : ℝ → H) (k : ℕ)
    (s t : Icc (0 : ℝ) 1) (x : ℝ) : ℝ≥0∞ :=
  if |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) then
    ENNReal.ofReal ((2 : ℝ)^k * ‖m t - m s‖ ^ r)
  else 0

noncomputable def allocationPower (r : ℝ) (m : ℝ → H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ s : Icc (0 : ℝ) 1, ⨆ t : Icc (0 : ℝ) 1, windowTerm r m k s t x

theorem lsc_windowTerm (r : ℝ) (m : ℝ → H) (k : ℕ) (s t : Icc (0 : ℝ) 1) :
    LowerSemicontinuous (windowTerm r m k s t) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  let c := ENNReal.ofReal ((2 : ℝ)^k * ‖m t - m s‖ ^ r)
  by_cases hc : a < c
  · have heq : (windowTerm r m k s t) ⁻¹' Ioi a =
        {x : ℝ | |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))} := by
      ext x
      by_cases hx : |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))
      · change a < windowTerm r m k s t x ↔ _
        rw [windowTerm, if_pos hx]
        exact iff_of_true hc hx
      · change a < windowTerm r m k s t x ↔ _
        rw [windowTerm, if_neg hx]
        exact iff_of_false (not_lt_of_ge bot_le) hx
    rw [heq]
    exact (isOpen_lt (show Continuous (fun x : ℝ => |(s:ℝ)-x|) by fun_prop)
      (continuous_const (y := (2:ℝ)^(-(k:ℤ))))).inter
      (isOpen_lt (show Continuous (fun x : ℝ => |(t:ℝ)-x|) by fun_prop) continuous_const)
  · have heq : (windowTerm r m k s t) ⁻¹' Ioi a = ∅ := by
      ext x
      by_cases hx : |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))
      · change a < windowTerm r m k s t x ↔ False
        rw [windowTerm, if_pos hx]
        exact iff_false_intro hc
      · change a < windowTerm r m k s t x ↔ False
        rw [windowTerm, if_neg hx]
        exact iff_false_intro (not_lt_of_ge bot_le)
    rw [heq]
    exact isOpen_empty

theorem measurable_allocationPower (r : ℝ) (m : ℝ → H) :
    Measurable (allocationPower r m) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun k => lowerSemicontinuous_iSup fun s =>
    lowerSemicontinuous_iSup fun t => lsc_windowTerm r m k s t

theorem length_pointwise (r : ℝ) (m : ℝ → H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) {x : ℝ} (hx : x ∈ Ioo s t) :
    ENNReal.ofReal (‖m t - m s‖ ^ r) ≤
      ENNReal.ofReal (2 * (t-s)) * allocationPower r m x := by
  have hh : 0 < t-s := sub_pos.mpr hst
  have hh1 : t-s ≤ 1 := by linarith
  obtain ⟨k,hlo,hhi⟩ := R256.exists_dyadic_scale hh hh1
  let a : Icc (0:ℝ) 1 := ⟨s,hs, hst.le.trans ht⟩
  let b : Icc (0:ℝ) 1 := ⟨t,hs.trans hst.le,ht⟩
  have hwindow : |(a : ℝ)-x| < (2 : ℝ)^(-(k:ℤ)) ∧
                  |(b : ℝ)-x| < (2 : ℝ)^(-(k:ℤ)) := by
    change |s-x| < _ ∧ |t-x| < _
    rw [abs_of_neg (by linarith [hx.1]), abs_of_pos (by linarith [hx.2])]
    exact ⟨lt_of_lt_of_le (by linarith [hx.2]) hhi,
      lt_of_lt_of_le (by linarith [hx.1]) hhi⟩
  have henv : ENNReal.ofReal ((2 : ℝ)^k * ‖m t - m s‖ ^ r) ≤ allocationPower r m x := by
    unfold allocationPower
    apply le_iSup_of_le k
    apply le_iSup_of_le a
    apply le_iSup_of_le b
    rw [windowTerm, if_pos hwindow]
  have hnum : 1 ≤ 2 * (t-s) * (2 : ℝ)^k := by
    rw [zpow_neg, show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by push_cast; rfl, zpow_natCast] at hlo
    have hh' := (inv_lt_iff_one_lt_mul₀ (show 0 < (2:ℝ)^(k+1) by positivity)).mp hlo
    rw [pow_succ] at hh'
    nlinarith
  calc ENNReal.ofReal (‖m t - m s‖ ^ r)
      ≤ ENNReal.ofReal ((2 * (t-s) * (2:ℝ)^k) * ‖m t - m s‖ ^ r) := by
        apply ENNReal.ofReal_le_ofReal
        have hn := Real.rpow_nonneg (norm_nonneg (m t - m s)) r
        nlinarith
    _ = ENNReal.ofReal (2 * (t-s)) * ENNReal.ofReal ((2:ℝ)^k * ‖m t - m s‖ ^ r) := by
        rw [mul_assoc]
        exact ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul_right henv _

theorem length_interval (r : ℝ) (m : ℝ → H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    ENNReal.ofReal (‖m t - m s‖ ^ r) ≤
      2 * ∫⁻ x in Ioo s t, allocationPower r m x := by
  have hh : 0 < t-s := sub_pos.mpr hst
  have h := lintegral_mono_ae (μ := volume.restrict (Ioo s t))
    (f := fun _ => ENNReal.ofReal (‖m t - m s‖ ^ r))
    (g := fun x => ENNReal.ofReal (2 * (t-s)) * allocationPower r m x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact length_pointwise r m hs ht hst hx)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    lintegral_const_mul _ (measurable_allocationPower r m),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat] at h
  have hnonzero : ENNReal.ofReal (t-s) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hh)
  have hfinite := ENNReal.ofReal_ne_top (r := t-s)
  have hh' : ENNReal.ofReal (t-s) * ENNReal.ofReal (‖m t - m s‖ ^ r) ≤
      ENNReal.ofReal (t-s) * (2 * ∫⁻ x in Ioo s t, allocationPower r m x) := by
    convert h using 1 <;> simp only [mul_comm, mul_left_comm, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right hnonzero hfinite).mp hh' 

theorem length_partition (r : ℝ) (m : ℝ → H) {n : ℕ}
    (π : Fin (n+1) → ℝ) (hπ : StrictMono π) (hmem : ∀ i, π i ∈ Icc 0 1) :
    (∑ i : Fin n, ENNReal.ofReal (‖m (π i.succ) - m (π i.castSucc)‖ ^ r)) ≤
      2 * ∫⁻ x in Icc 0 1, allocationPower r m x := by
  calc (∑ i : Fin n, ENNReal.ofReal (‖m (π i.succ) - m (π i.castSucc)‖ ^ r))
      ≤ ∑ i : Fin n, 2 * ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPower r m x := by
        apply Finset.sum_le_sum
        intro i hi
        exact length_interval r m (hmem i.castSucc).1 (hmem i.succ).2 (hπ (Fin.castSucc_lt_succ (i:=i)))
    _ = 2 * ∑ i : Fin n, ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPower r m x := by
        rw [Finset.mul_sum]
    _ = 2 * ∫⁻ x in ⋃ i : Fin n, Ioo (π i.castSucc) (π i.succ), allocationPower r m x := by
        congr 1
        rw [lintegral_iUnion (fun i => measurableSet_Ioo)]
        · rw [tsum_fintype]
        · intro i j hij
          rcases lt_or_gt_of_ne hij with h | h
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : i.succ ≤ j.castSucc := by
              change i.val + 1 ≤ j.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hx.2.trans' hy.1)
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : j.succ ≤ i.castSucc := by
              change j.val + 1 ≤ i.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hy.2.trans' hx.1)
    _ ≤ _ := by
        apply mul_le_mul_right
        apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact ⟨(hmem i.castSucc).1.trans hi.1.le,hi.2.le.trans (hmem i.succ).2⟩

noncomputable def continuousVariationPower (r : ℝ) (m : ℝ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℝ,
    if StrictMono π ∧ ∀ i, π i ∈ Icc 0 1 then
      ∑ i : Fin n, ENNReal.ofReal (‖m (π i.succ) - m (π i.castSucc)‖ ^ r) else 0

theorem length_all_partitions (r : ℝ) (m : ℝ → H) :
    continuousVariationPower r m ≤ 2 * ∫⁻ x in Icc 0 1, allocationPower r m x := by
  unfold continuousVariationPower
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases h : StrictMono π ∧ ∀ i, π i ∈ Icc 0 1
  · simpa [h] using length_partition r m π h.1 h.2
  · rw [if_neg h]
    exact bot_le

end R256.Actual

end

/-! ## R256.ActualModularAllocation -/

@[expose] public section

/-! The corresponding modular length allocation for arbitrary nonnegative gauges on actual [0,1].
Using open windows changes no integral bound, and gives lower semicontinuous powered
oscillation even without continuity of the path in its time variable. -/
namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def windowTermPhi (Φ : ℝ→ℝ) (m : ℝ → H) (k : ℕ)
    (s t : Icc (0 : ℝ) 1) (x : ℝ) : ℝ≥0∞ :=
  if |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) then
    ENNReal.ofReal ((2 : ℝ)^k * Φ ‖m t - m s‖)
  else 0

noncomputable def allocationPhi (Φ : ℝ→ℝ) (m : ℝ → H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ s : Icc (0 : ℝ) 1, ⨆ t : Icc (0 : ℝ) 1, windowTermPhi Φ m k s t x

theorem lsc_windowTermPhi (Φ : ℝ→ℝ) (m : ℝ → H) (k : ℕ) (s t : Icc (0 : ℝ) 1) :
    LowerSemicontinuous (windowTermPhi Φ m k s t) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  let c := ENNReal.ofReal ((2 : ℝ)^k * Φ ‖m t - m s‖)
  by_cases hc : a < c
  · have heq : (windowTermPhi Φ m k s t) ⁻¹' Ioi a =
        {x : ℝ | |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))} := by
      ext x
      by_cases hx : |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))
      · change a < windowTermPhi Φ m k s t x ↔ _
        rw [windowTermPhi, if_pos hx]
        exact iff_of_true hc hx
      · change a < windowTermPhi Φ m k s t x ↔ _
        rw [windowTermPhi, if_neg hx]
        exact iff_of_false (not_lt_of_ge bot_le) hx
    rw [heq]
    exact (isOpen_lt (show Continuous (fun x : ℝ => |(s:ℝ)-x|) by fun_prop)
      (continuous_const (y := (2:ℝ)^(-(k:ℤ))))).inter
      (isOpen_lt (show Continuous (fun x : ℝ => |(t:ℝ)-x|) by fun_prop) continuous_const)
  · have heq : (windowTermPhi Φ m k s t) ⁻¹' Ioi a = ∅ := by
      ext x
      by_cases hx : |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))
      · change a < windowTermPhi Φ m k s t x ↔ False
        rw [windowTermPhi, if_pos hx]
        exact iff_false_intro hc
      · change a < windowTermPhi Φ m k s t x ↔ False
        rw [windowTermPhi, if_neg hx]
        exact iff_false_intro (not_lt_of_ge bot_le)
    rw [heq]
    exact isOpen_empty

theorem measurable_allocationPhi (Φ : ℝ→ℝ) (m : ℝ → H) :
    Measurable (allocationPhi Φ m) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun k => lowerSemicontinuous_iSup fun s =>
    lowerSemicontinuous_iSup fun t => lsc_windowTermPhi Φ m k s t

theorem lengthPhi_pointwise (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) {x : ℝ} (hx : x ∈ Ioo s t) :
    ENNReal.ofReal (Φ ‖m t - m s‖) ≤
      ENNReal.ofReal (2 * (t-s)) * allocationPhi Φ m x := by
  have hh : 0 < t-s := sub_pos.mpr hst
  have hh1 : t-s ≤ 1 := by linarith
  obtain ⟨k,hlo,hhi⟩ := R256.exists_dyadic_scale hh hh1
  let a : Icc (0:ℝ) 1 := ⟨s,hs, hst.le.trans ht⟩
  let b : Icc (0:ℝ) 1 := ⟨t,hs.trans hst.le,ht⟩
  have hwindow : |(a : ℝ)-x| < (2 : ℝ)^(-(k:ℤ)) ∧
                  |(b : ℝ)-x| < (2 : ℝ)^(-(k:ℤ)) := by
    change |s-x| < _ ∧ |t-x| < _
    rw [abs_of_neg (by linarith [hx.1]), abs_of_pos (by linarith [hx.2])]
    exact ⟨lt_of_lt_of_le (by linarith [hx.2]) hhi,
      lt_of_lt_of_le (by linarith [hx.1]) hhi⟩
  have henv : ENNReal.ofReal ((2 : ℝ)^k * Φ ‖m t - m s‖) ≤ allocationPhi Φ m x := by
    unfold allocationPhi
    apply le_iSup_of_le k
    apply le_iSup_of_le a
    apply le_iSup_of_le b
    rw [windowTermPhi, if_pos hwindow]
  have hnum : 1 ≤ 2 * (t-s) * (2 : ℝ)^k := by
    rw [zpow_neg, show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by push_cast; rfl, zpow_natCast] at hlo
    have hh' := (inv_lt_iff_one_lt_mul₀ (show 0 < (2:ℝ)^(k+1) by positivity)).mp hlo
    rw [pow_succ] at hh'
    nlinarith
  calc ENNReal.ofReal (Φ ‖m t - m s‖)
      ≤ ENNReal.ofReal ((2 * (t-s) * (2:ℝ)^k) * Φ ‖m t - m s‖) := by
        apply ENNReal.ofReal_le_ofReal
        have hn := hΦ _ (norm_nonneg (m t - m s))
        nlinarith
    _ = ENNReal.ofReal (2 * (t-s)) * ENNReal.ofReal ((2:ℝ)^k * Φ ‖m t - m s‖) := by
        rw [mul_assoc]
        exact ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul_right henv _

theorem lengthPhi_interval (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    ENNReal.ofReal (Φ ‖m t - m s‖) ≤
      2 * ∫⁻ x in Ioo s t, allocationPhi Φ m x := by
  have hh : 0 < t-s := sub_pos.mpr hst
  have h := lintegral_mono_ae (μ := volume.restrict (Ioo s t))
    (f := fun _ => ENNReal.ofReal (Φ ‖m t - m s‖))
    (g := fun x => ENNReal.ofReal (2 * (t-s)) * allocationPhi Φ m x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact lengthPhi_pointwise Φ hΦ m hs ht hst hx)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    lintegral_const_mul _ (measurable_allocationPhi Φ m),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat] at h
  have hnonzero : ENNReal.ofReal (t-s) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hh)
  have hfinite := ENNReal.ofReal_ne_top (r := t-s)
  have hh' : ENNReal.ofReal (t-s) * ENNReal.ofReal (Φ ‖m t - m s‖) ≤
      ENNReal.ofReal (t-s) * (2 * ∫⁻ x in Ioo s t, allocationPhi Φ m x) := by
    convert h using 1 <;> simp only [mul_comm, mul_left_comm, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right hnonzero hfinite).mp hh' 

theorem lengthPhi_partition (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {n : ℕ}
    (π : Fin (n+1) → ℝ) (hπ : StrictMono π) (hmem : ∀ i, π i ∈ Icc 0 1) :
    (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖)) ≤
      2 * ∫⁻ x in Icc 0 1, allocationPhi Φ m x := by
  calc (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖))
      ≤ ∑ i : Fin n, 2 * ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        apply Finset.sum_le_sum
        intro i hi
        exact lengthPhi_interval Φ hΦ m (hmem i.castSucc).1 (hmem i.succ).2 (hπ (Fin.castSucc_lt_succ (i:=i)))
    _ = 2 * ∑ i : Fin n, ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        rw [Finset.mul_sum]
    _ = 2 * ∫⁻ x in ⋃ i : Fin n, Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        congr 1
        rw [lintegral_iUnion (fun i => measurableSet_Ioo)]
        · rw [tsum_fintype]
        · intro i j hij
          rcases lt_or_gt_of_ne hij with h | h
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : i.succ ≤ j.castSucc := by
              change i.val + 1 ≤ j.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hx.2.trans' hy.1)
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : j.succ ≤ i.castSucc := by
              change j.val + 1 ≤ i.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hy.2.trans' hx.1)
    _ ≤ _ := by
        apply mul_le_mul_right
        apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact ⟨(hmem i.castSucc).1.trans hi.1.le,hi.2.le.trans (hmem i.succ).2⟩

noncomputable def continuousModular (Φ : ℝ→ℝ) (m : ℝ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℝ,
    if StrictMono π ∧ ∀ i, π i ∈ Icc 0 1 then
      ∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖) else 0

theorem lengthPhi_all_partitions (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) :
    continuousModular Φ m ≤ 2 * ∫⁻ x in Icc 0 1, allocationPhi Φ m x := by
  unfold continuousModular
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases h : StrictMono π ∧ ∀ i, π i ∈ Icc 0 1
  · simpa [h] using lengthPhi_partition Φ hΦ m π h.1 h.2
  · rw [if_neg h]
    exact bot_le

end R256.Actual

end

/-! ## R256.ActualGaussian -/

@[expose] public section

/-! A genuine finite Gaussian mesh, with independent coordinates, its actual
coordinate filtration, and its conditional expectations and interval laws. -/
namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators ProbabilityTheory

abbrev GSpace (N : ℕ) := Fin N → ℝ

noncomputable def gMeasure (N : ℕ) (v : ℝ≥0) : Measure (GSpace N) :=
  Measure.pi (fun _ : Fin N => gaussianReal 0 v)

instance (N : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (gMeasure N v) := by
  unfold gMeasure
  infer_instance

theorem g_coordinate_law (N : ℕ) (v : ℝ≥0) (i : Fin N) :
    (gMeasure N v).map (fun x => x i) = gaussianReal 0 v := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have heq : (fun x : GSpace N => x i) ⁻¹' s =
      Set.pi Set.univ (fun j => if j=i then s else Set.univ) := by
    ext x
    constructor
    · intro hx j hj
      by_cases hji : j=i
      · subst j
        simpa using hx
      · simp [hji]
    · intro hx
      simpa using hx i (Set.mem_univ i)
  rw [heq,gMeasure,Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem g_coordinates_independent (N : ℕ) (v : ℝ≥0) :
    iIndepFun (fun (i : Fin N) (x : GSpace N) => x i) (gMeasure N v) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  rw [show (fun (x : GSpace N) i => x i) = id from rfl, Measure.map_id]
  simp only [g_coordinate_law]
  rfl

theorem g_coordinate_integrable (N : ℕ) (v : ℝ≥0) (i : Fin N) :
    Integrable (fun x : GSpace N => x i) (gMeasure N v) := by
  have h := (integrable_map_measure (μ := gMeasure N v) (f := fun x : GSpace N => x i) (g := id)
    (stronglyMeasurable_id.aestronglyMeasurable) (measurable_pi_apply i).aemeasurable).mp
  simp only [g_coordinate_law] at h
  exact h (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by norm_num)))

theorem g_coordinate_mean (N : ℕ) (v : ℝ≥0) (i : Fin N) :
    ∫ x : GSpace N, x i ∂gMeasure N v = 0 := by
  have h := integral_map (μ := gMeasure N v) (φ := fun x : GSpace N => x i)
    (measurable_pi_apply i).aemeasurable (f := id) stronglyMeasurable_id.aestronglyMeasurable
  rw [g_coordinate_law] at h
  change ∫ y, y ∂gaussianReal 0 v = _ at h
  rw [integral_id_gaussianReal] at h
  exact h.symm

noncomputable def gFiltration (N : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (GSpace N)) where
  seq t := ⨆ i : Fin N, ⨆ (_ : i.val < t), MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance
  mono' _ _ hst := iSup_mono fun i => iSup_mono' fun hi => ⟨hi.trans_le hst, le_rfl⟩
  le' t := iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le

noncomputable def gPartial (N : ℕ) (t : ℕ) (x : GSpace N) : ℝ :=
  ∑ i : Fin N, if i.val < t then x i else 0

theorem g_partial_condExp (N : ℕ) (v : ℝ≥0) (t : ℕ) :
    (gMeasure N v)[gPartial N N | gFiltration N t] =ᵐ[gMeasure N v] gPartial N t := by
  let μ := gMeasure N v
  let F := gFiltration N
  have hterm : gPartial N N = ∑ i : Fin N, (fun x : GSpace N => x i) := by
    funext x
    simp [gPartial, Finset.sum_apply, Fin.is_lt]
  rw [hterm]
  have hsum := condExp_finsetSum (μ := μ) (s := Finset.univ)
    (f := fun i (x : GSpace N) => x i) (fun i _ => g_coordinate_integrable N v i) (F t)
  refine hsum.trans ?_
  have hcoord (i : Fin N) :
      μ[(fun x : GSpace N => x i) | F t] =ᵐ[μ] fun x => if i.val < t then x i else 0 := by
    by_cases hi : i.val < t
    · have hle : MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance ≤ F t := by
        change _ ≤ ⨆ j : Fin N, ⨆ (_ : j.val < t), MeasurableSpace.comap (fun x : GSpace N => x j) inferInstance
        exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
      have hsm := ((comap_measurable (fun x : GSpace N => x i)).stronglyMeasurable).mono hle
      rw [condExp_of_stronglyMeasurable (F.le t) hsm (g_coordinate_integrable N v i)]
      simp [hi]
    · let S : Set (Fin N) := {i}
      let T : Set (Fin N) := {j | j.val < t}
      have hdisj : Disjoint S T := by
        simp [S,T,hi]
      have hind := indep_iSup_of_disjoint
        (μ := μ) (m := fun i : Fin N => MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance)
        (fun i => (measurable_pi_apply i).comap_le) (g_coordinates_independent N v).iIndep hdisj
      have hsingle : (⨆ j ∈ S, MeasurableSpace.comap (fun x : GSpace N => x j) inferInstance) =
            MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance := by
        simp [S]
      rw [hsingle] at hind
      have hcond := condExp_indep_eq (μ := μ) (m₂ := F t)
        (measurable_pi_apply i).comap_le (F.le t)
        (comap_measurable (fun x : GSpace N => x i)).stronglyMeasurable hind
      exact hcond.trans (Filter.EventuallyEq.of_eq (by simp [μ,g_coordinate_mean,hi]))
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin N,
    μ[(fun x : GSpace N => x i) | F t] x = if i.val < t then x i else 0 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  simp only [Finset.sum_apply, gPartial]
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem g_sum_law (N : ℕ) (v : ℝ≥0) (S : Finset (Fin N)) :
    (gMeasure N v).map (fun x : GSpace N => ∑ i ∈ S, x i) =
      gaussianReal 0 ((S.card:ℝ≥0)*v) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    rw [Measure.map_const]
    simp
  | @insert i S hi ih =>
    let μ := gMeasure N v
    let X : GSpace N → ℝ := fun x => ∑ j ∈ S, x j
    let Y : GSpace N → ℝ := fun x => x i
    have hX : Measurable X := by unfold X; fun_prop
    have hY : Measurable Y := measurable_pi_apply i
    have hind : IndepFun X Y μ := by
      have hh := (g_coordinates_independent N v).indepFun_finsetSum_of_notMem
        (fun j => measurable_pi_apply j) hi
      have heq : (∑ j ∈ S, (fun x : GSpace N => x j)) = X := by
        funext x
        simp [Finset.sum_apply, X]
      rw [heq] at hh
      exact hh
    have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
    have hsum : (gMeasure N v).map (fun x : GSpace N => ∑ j ∈ insert i S, x j) =
          (μ.map X).conv (μ.map Y) := by
      unfold Measure.conv
      rw [← hp, Measure.map_map (by fun_prop) (hX.prodMk hY)]
      congr 1
      funext x
      simp [Finset.sum_insert hi, X,Y, add_comm]
    rw [hsum, show μ.map X = gaussianReal 0 ((S.card:ℝ≥0)*v) from ih,
      show μ.map Y = gaussianReal 0 v from g_coordinate_law N v i, gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · rw [Finset.card_insert_of_notMem hi]
      push_cast
      ring

end R256.Actual

end

/-! ## R256.ActualGaussianBlocks -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators ProbabilityTheory

noncomputable def gSigma (N : ℕ) (S : Set (Fin N)) : MeasurableSpace (GSpace N) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance

theorem gSigma_le (N : ℕ) (S : Set (Fin N)) :
    gSigma N S ≤ (inferInstance : MeasurableSpace (GSpace N)) := by
  unfold gSigma
  exact iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le

theorem gSigma_mono (N : ℕ) {S T : Set (Fin N)} (hst : S ⊆ T) :
    gSigma N S ≤ gSigma N T := by
  unfold gSigma
  exact iSup_mono fun i => iSup_mono' fun hi => ⟨hst hi,le_rfl⟩

theorem gSigma_indep (N : ℕ) (v : ℝ≥0) {S T : Set (Fin N)} (h : Disjoint S T) :
    Indep (gSigma N S) (gSigma N T) (gMeasure N v) :=
  indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
      (g_coordinates_independent N v).iIndep h

theorem gBlockSum_measurable (N : ℕ) (S : Finset (Fin N)) :
    Measurable[gSigma N (↑S : Set (Fin N))] (fun x : GSpace N => ∑ i ∈ S, x i) := by
  apply Finset.measurable_sum
  intro i hi
  apply Measurable.mono (comap_measurable _)
  · unfold gSigma
    exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  · exact le_rfl

theorem g_blocks_event_product {ι : Type*} (N : ℕ) (v : ℝ≥0)
    (B : ι → Set (Fin N)) (E : ι → Set (GSpace N)) (S : Finset ι)
    (hB : (↑S : Set ι).PairwiseDisjoint B)
    (hE : ∀ i ∈ S, MeasurableSet[gSigma N (B i)] (E i)) :
    gMeasure N v (⋂ i ∈ S, E i) = ∏ i ∈ S, gMeasure N v (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let U : Set (Fin N) := ⋃ j ∈ S, B j
    have hdisj : Disjoint (B i) U := by
      refine Set.disjoint_iUnion₂_right.mpr fun j hj => ?_
      exact hB (Finset.mem_insert_self i S) (Finset.mem_insert_of_mem hj) (fun heq => hi (heq ▸ hj))
    have hEi := hE i (Finset.mem_insert_self i S)
    have hrest : MeasurableSet[gSigma N U] (⋂ j ∈ S, E j) :=
      S.measurableSet_biInter (fun j hj =>
        ((gSigma_mono N (Set.subset_iUnion₂ j hj))) _ (hE j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    rw [((Indep_iff _ _ _).mp (gSigma_indep N v hdisj)) _ _ hEi hrest]
    have hbsmall : (↑S : Set ι).PairwiseDisjoint B := fun j hj k hk hjk =>
      hB (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    rw [ih hbsmall (fun j hj => hE j (Finset.mem_insert_of_mem hj))]

theorem g_block_normalized_law (N : ℕ) (v : ℝ≥0) (S : Finset (Fin N))
    (hpos : 0 < (S.card : ℝ) * (v : ℝ)) :
    (gMeasure N v).map
        (fun x : GSpace N => (∑ i ∈ S, x i) / Real.sqrt ((S.card:ℝ)*(v:ℝ))) =
      gaussianReal 0 1 := by
  have hs := Real.sqrt_pos.mpr hpos
  rw [show (fun x : GSpace N => (∑ i ∈ S, x i) / Real.sqrt ((S.card:ℝ)*(v:ℝ))) =
      (fun x => x * (Real.sqrt ((S.card:ℝ)*(v:ℝ)))⁻¹) ∘
      (fun x : GSpace N => ∑ i ∈ S, x i) by funext x; simp [div_eq_mul_inv]]
  rw [← Measure.map_map (by fun_prop) (by fun_prop),g_sum_law,gaussianReal_map_mul_const]
  congr 1
  · simp
  · apply NNReal.eq
    push_cast
    rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

end R256.Actual

end

/-! ## R256.ActualDyadicMesh -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

def meshSpan (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < b)

@[simp] theorem mem_meshSpan {N a b : ℕ} {i : Fin N} :
    i ∈ meshSpan N a b ↔ a ≤ i.val ∧ i.val < b := by simp [meshSpan]

theorem meshSpan_card {N a b : ℕ} (hb : b ≤ N) : (meshSpan N a b).card = b-a := by
  have h : (meshSpan N a b).map Fin.valEmbedding = Finset.Ico a b := by
    ext j
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact mem_meshSpan.mp hi
    · intro hj
      exact ⟨⟨j,hj.2.trans_le hb⟩,mem_meshSpan.mpr hj,rfl⟩
  rw [← Nat.card_Ico, ← h, Finset.card_map]

def dyadStart (i k : ℕ) : ℕ := i / 2^k * 2^k
def dyadEnd (i k : ℕ) : ℕ := dyadStart i k + 2^k
def dyadBlock (J : ℕ) (i : Fin (2^J)) (k : ℕ) : Finset (Fin (2^J)) :=
  meshSpan (2^J) (dyadStart i.val k) (dyadEnd i.val k)

theorem dyad_start_le (i k : ℕ) : dyadStart i k ≤ i :=
  Nat.div_mul_le_self _ _

theorem lt_dyad_end (i k : ℕ) : i < dyadEnd i k := by
  unfold dyadEnd dyadStart
  have h := Nat.div_add_mod i (2^k)
  have h2 := Nat.mod_lt i (show 0 < (2:ℕ)^k by positivity)
  rw [mul_comm] at h
  omega

theorem dyad_end_le {J k i : ℕ} (hk : k ≤ J) (hi : i < 2^J) : dyadEnd i k ≤ 2^J := by
  unfold dyadEnd dyadStart
  have hpow : 2^J = 2^(J-k) * 2^k := (Nat.pow_sub_mul_pow 2 hk).symm
  have hq := (Nat.div_lt_iff_lt_mul (show 0 < (2:ℕ)^k by positivity)).mpr
    (show i < 2^(J-k)*2^k by rwa [← hpow])
  rw [← Nat.succ_mul, hpow]
  exact Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt hq)

theorem dyad_card (J : ℕ) (i : Fin (2^J)) {k : ℕ} (hk : k ≤ J) :
    (dyadBlock J i k).card = 2^k := by
  rw [dyadBlock, meshSpan_card (dyad_end_le hk i.isLt),dyadEnd,Nat.add_sub_cancel_left]

theorem dyad_contains (J : ℕ) (i : Fin (2^J)) (k : ℕ) :
    i ∈ dyadBlock J i k := mem_meshSpan.mpr ⟨dyad_start_le ..,lt_dyad_end ..⟩

theorem dyad_mem_iff_div (J : ℕ) (i j : Fin (2^J)) (k : ℕ) :
    j ∈ dyadBlock J i k ↔ j.val / 2^k = i.val / 2^k := by
  rw [dyadBlock,mem_meshSpan]
  change (i.val / 2^k * 2^k ≤ j.val ∧ j.val < i.val / 2^k * 2^k + 2^k) ↔ _
  rw [← Nat.succ_mul, Nat.succ_eq_add_one]
  constructor
  · exact fun h => Nat.div_eq_of_lt_le h.1 h.2
  · intro h
    rw [← h]
    exact ⟨Nat.div_mul_le_self ..,
      (Nat.div_lt_iff_lt_mul (show 0 < (2:ℕ)^k by positivity)).mp (Nat.lt_succ_self _)⟩

theorem dyad_mem_transfer (J : ℕ) (i j : Fin (2^J)) {k l : ℕ} (hkl : k ≤ l)
    (hj : j ∈ dyadBlock J i k) : j ∈ dyadBlock J i l := by
  rw [dyad_mem_iff_div] at hj ⊢
  have hpow : (2:ℕ)^l = 2^k * 2^(l-k) := by rw [mul_comm, Nat.pow_sub_mul_pow 2 hkl]
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj]

theorem dyad_mono (J : ℕ) (i : Fin (2^J)) : Monotone (dyadBlock J i) :=
  fun _ _ hkl j hj => dyad_mem_transfer J i j hkl hj

theorem dyad_same_of_mem (J : ℕ) (i j : Fin (2^J)) (k : ℕ)
    (hj : j ∈ dyadBlock J i k) : dyadBlock J j k = dyadBlock J i k := by
  ext z
  rw [dyad_mem_iff_div,dyad_mem_iff_div, (dyad_mem_iff_div J i j k).mp hj]

theorem dyad_laminar (J : ℕ) (i j : Fin (2^J)) {k l : ℕ} (hkl : k ≤ l) :
    Disjoint (dyadBlock J i k) (dyadBlock J j l) ∨ dyadBlock J i k ⊆ dyadBlock J j l := by
  by_cases h : Disjoint (dyadBlock J i k) (dyadBlock J j l)
  · exact Or.inl h
  · rw [Finset.disjoint_left] at h
    push_neg at h
    obtain ⟨z,hzi,hzj⟩ := h
    have hzi' := dyad_mem_transfer J i z hkl hzi
    apply Or.inr
    rw [← dyad_same_of_mem J j z l hzj, dyad_same_of_mem J i z l hzi']
    exact dyad_mono J i hkl

def siblingBlock (J : ℕ) (i : Fin (2^J)) (k : ℕ) : Finset (Fin (2^J)) :=
  dyadBlock J i (k+1) \ dyadBlock J i k

theorem sibling_card (J : ℕ) (i : Fin (2^J)) {k : ℕ} (hk : k + 1 ≤ J) :
    (siblingBlock J i k).card = 2^k := by
  rw [siblingBlock, Finset.card_sdiff_of_subset (dyad_mono J i (Nat.le_succ k)),
      dyad_card J i hk,dyad_card J i (Nat.le_of_succ_le hk),pow_succ]
  omega

theorem siblings_disjoint (J : ℕ) (i : Fin (2^J)) :
    Pairwise fun k l => Disjoint (siblingBlock J i k) (siblingBlock J i l) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz').2
      (dyad_mono J i (Nat.succ_le_of_lt h) (Finset.mem_sdiff.mp hz).1)
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz).2
      (dyad_mono J i (Nat.succ_le_of_lt h) (Finset.mem_sdiff.mp hz').1)

theorem meshSpan_increment (N a b : ℕ) (x : GSpace N) (hab : a ≤ b) :
    gPartial N b x - gPartial N a x = ∑ i ∈ meshSpan N a b, x i := by
  unfold gPartial meshSpan
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hia : i.val < a
  · have hib : i.val < b := hia.trans_le hab
    simp [hia,hib,not_le_of_gt hia]
  · by_cases hib : i.val < b
    · simp [hia,hib,not_lt.mp hia]
    · simp [hia,hib]

end R256.Actual

end

/-! ## R256.ActualPacking -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

/-- Disjoint mesh intervals can all be included, without splitting any of them,
in one actual increasing finite partition. -/
theorem interval_packing_sum (F : ℝ → ℝ) (hF : ∀ x≥0, 0≤F x) (m : ℕ → H)
    (I : Finset (ℕ × ℕ)) (hI : ∀ a ∈ I, a.1 < a.2)
    (hd : (↑I : Set (ℕ × ℕ)).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)) :
    ∃ n : ℕ, ∃ π : Fin (n+1) → ℕ, StrictMono π ∧
      (∑ a ∈ I, F ‖m a.2 - m a.1‖) ≤ ∑ j : Fin n, F (increment m π j) := by
  classical
  by_cases hn : I.Nonempty
  swap
  · refine ⟨0,fun _ => 0,?_,?_⟩
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val<j.val at hij
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
  let S := I.image Prod.fst ∪ I.image Prod.snd
  have hstart (a : ℕ×ℕ) (ha : a ∈ I) : a.1 ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hend (a : ℕ×ℕ) (ha : a ∈ I) : a.2 ∈ S := by
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have hcard : 2 ≤ S.card := by
    obtain ⟨a,ha⟩ := hn
    have hsub : ({a.1,a.2} : Finset ℕ) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hstart a ha
      · exact (Finset.mem_singleton.mp hz) ▸ hend a ha
    have hh := Finset.card_le_card hsub
    simpa [Finset.card_pair (ne_of_lt (hI a ha))] using hh
  let n := S.card - 1
  have hncard : S.card = n+1 := by omega
  let e := S.orderIsoOfFin hncard
  let π : Fin (n+1) → ℕ := fun i => (e i).val
  have hπ : StrictMono π := fun i j hij => e.strictMono hij
  have hval (j : Fin (n+1)) : π j ∈ S := (e j).property
  have no_between (a : ℕ×ℕ) (ha : a ∈ I) :
      ∀ z ∈ S, ¬(a.1 < z ∧ z < a.2) := by
    intro z hz hlt
    obtain hz' | hz' := Finset.mem_union.mp hz
    · obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz'
      have hab : a ≠ b := by intro hab; subst b; omega
      rcases hd ha hb hab with hh | hh
      · omega
      · have hb' := hI b hb
        omega
    · obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz'
      have hab : a ≠ b := by intro hab; subst b; omega
      rcases hd ha hb hab with hh | hh
      · have hb' := hI b hb
        omega
      · omega
  have interval_index (a : ℕ×ℕ) (ha : a ∈ I) :
      ∃ j : Fin n, π j.castSucc = a.1 ∧ π j.succ = a.2 := by
    let j := e.symm ⟨a.1,hstart a ha⟩
    let k := e.symm ⟨a.2,hend a ha⟩
    have hj : π j = a.1 := by simp [π,j]
    have hk : π k = a.2 := by simp [π,k]
    have hjk : j < k := hπ.lt_iff_lt.mp (by rw [hj,hk]; exact hI a ha)
    have hsucc : k.val = j.val+1 := by
      have hjk' : j.val < k.val := hjk
      have hklt := k.isLt
      by_cases h : k.val = j.val+1
      · exact h
      · have hval_lt : j.val+1 < k.val := by omega
        let l : Fin (n+1) := ⟨j.val+1,by omega⟩
        have hjl : j < l := by change j.val < j.val+1; omega
        have hlk : l < k := hval_lt
        exact (no_between a ha (π l) (hval l) ⟨by simpa [hj] using hπ hjl,by simpa [hk] using hπ hlk⟩).elim
    let l : Fin n := ⟨j.val, by have := k.isLt; omega⟩
    refine ⟨l, ?_, ?_⟩
    · rw [show l.castSucc = j from Fin.ext rfl,hj]
    · rw [show l.succ = k from Fin.ext hsucc.symm,hk]
  let q : {a // a ∈ I} → Fin n := fun a => Classical.choose (interval_index a.1 a.2)
  have hq (a : {a // a ∈ I}) : π (q a).castSucc = a.1.1 ∧ π (q a).succ = a.1.2 :=
    Classical.choose_spec (interval_index a.1 a.2)
  have hqin : Function.Injective q := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext ((hq a).1.symm.trans (by rw [hab]; exact (hq b).1))
      ((hq a).2.symm.trans (by rw [hab]; exact (hq b).2))
  let w : Fin n → ℝ := fun j => F ‖m (π j.succ) - m (π j.castSucc)‖
  have hsum : ∑ a ∈ I, F ‖m a.2 - m a.1‖ ≤ ∑ j, w j := by
    rw [← Finset.sum_attach]
    calc ∑ a ∈ I.attach, F ‖m a.1.2 - m a.1.1‖
        = ∑ a ∈ I.attach, w (q a) := Finset.sum_congr rfl (fun a _ => by simp [w,(hq a).1,(hq a).2])
      _ = ∑ j ∈ I.attach.image q, w j := by rw [Finset.sum_image (fun a _ b _ h => hqin h)]
      _ ≤ ∑ j, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          hF _ (norm_nonneg _)
  exact ⟨n,π,hπ,hsum⟩

theorem interval_packing_variation (r : ℝ) (hr : 0 < r) (m : ℕ → H)
    (I : Finset (ℕ × ℕ)) (hI : ∀ a ∈ I, a.1 < a.2)
    (hd : (↑I : Set (ℕ × ℕ)).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)) :
    ENNReal.ofReal ((∑ a ∈ I, ‖m a.2 - m a.1‖ ^ r) ^ (1/r)) ≤ variationR r m := by
  obtain ⟨n,π,hπ,hsum⟩ := interval_packing_sum (fun z=>z^r)
    (fun z hz => Real.rpow_nonneg hz _) m I hI hd
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (norm_nonneg _) _)) hsum (one_div_pos.mpr hr).le)) ?_
  exact rPartition_le_variationR r m π hπ

end R256.Actual

end

/-! ## R256.ActualGaussianTree -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

noncomputable def blockZ (J : ℕ) (i : Fin (2^J)) (k : ℕ) (x : GSpace (2^J)) : ℝ :=
    (∑ j ∈ dyadBlock J i k, x j) / Real.sqrt ((2:ℝ)^k)
noncomputable def siblingZ (J : ℕ) (i : Fin (2^J)) (k : ℕ) (x : GSpace (2^J)) : ℝ :=
    (∑ j ∈ siblingBlock J i k, x j) / Real.sqrt ((2:ℝ)^k)

theorem tree_gaussian_identity (J : ℕ) (i : Fin (2^J)) (k : ℕ) (x : GSpace (2^J)) :
    siblingZ J i k x = Real.sqrt 2 * blockZ J i (k+1) x - blockZ J i k x := by
  have hsplit := Finset.sum_sdiff (f := x) (dyad_mono J i (Nat.le_succ k))
  change (∑ j ∈ siblingBlock J i k, x j) + (∑ j ∈ dyadBlock J i k, x j) =
    ∑ j ∈ dyadBlock J i (k+1), x j at hsplit
  unfold blockZ siblingZ
  have hpow : Real.sqrt ((2:ℝ)^(k+1)) = Real.sqrt ((2:ℝ)^k) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  rw [hpow]
  rw [← hsplit]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < (2:ℝ)^k by positivity))] <;> ring

theorem siblingZ_law (J : ℕ) (i : Fin (2^J)) {k : ℕ} (hk : k+1 ≤ J) :
    (gMeasure (2^J) 1).map (siblingZ J i k) = gaussianReal 0 1 := by
  have h := g_block_normalized_law (2^J) 1 (siblingBlock J i k) (by
    rw [sibling_card J i hk]
    simp)
  rw [sibling_card J i hk] at h
  change (gMeasure (2^J) 1).map (fun x : GSpace (2^J) => (∑ j ∈ siblingBlock J i k, x j) / Real.sqrt ((2:ℝ)^k)) = gaussianReal 0 1
  simpa only [NNReal.coe_one,mul_one,Nat.cast_pow,Nat.cast_ofNat] using h

theorem gauss_tree_bad (J : ℕ) (i : Fin (2^J)) (u : ℝ) (hu : 0 ≤ u) :
    gMeasure (2^J) 1 {x | ∀ k ≤ J, |blockZ J i k x| ≤ u} ≤
      (gaussianReal 0 1 (Icc (-((1+Real.sqrt 2)*u)) ((1+Real.sqrt 2)*u))) ^ J := by
  let a : ℝ := (1+Real.sqrt 2)*u
  let E : ℕ → Set (GSpace (2^J)) := fun k => {x | |siblingZ J i k x| ≤ a}
  let S := Finset.range J
  let B : ℕ → Set (Fin (2^J)) := fun k => siblingBlock J i k
  have hsubset : {x | ∀ k ≤ J, |blockZ J i k x| ≤ u} ⊆ ⋂ k ∈ S, E k := by
    intro x hx
    apply mem_iInter₂.mpr
    intro k hk
    have hkn : k< J := Finset.mem_range.mp hk
    change |siblingZ J i k x| ≤ a
    rw [tree_gaussian_identity]
    calc |Real.sqrt 2 * blockZ J i (k+1) x - blockZ J i k x|
        ≤ |Real.sqrt 2 * blockZ J i (k+1) x| + |blockZ J i k x| := abs_sub _ _
      _ ≤ a := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := hx (k+1) (Nat.succ_le_of_lt hkn)
        have h2 := hx k hkn.le
        unfold a
        nlinarith [Real.sqrt_nonneg (2:ℝ)]
  refine (measure_mono hsubset).trans ?_
  have hB : (↑S : Set ℕ).PairwiseDisjoint B := by
    intro k hk l hl hkl
    exact Finset.disjoint_coe.mpr (siblings_disjoint J i hkl)
  have hE (k : ℕ) (hk : k ∈ S) : MeasurableSet[gSigma (2^J) (B k)] (E k) := by
    have hm : Measurable[gSigma (2^J) (B k)] (siblingZ J i k) :=
      (gBlockSum_measurable (2^J) (siblingBlock J i k)).div_const _
    letI : MeasurableSpace (GSpace (2^J)) := gSigma (2^J) (B k)
    exact measurableSet_le hm.abs measurable_const
  rw [g_blocks_event_product _ _ B E S hB hE]
  have hval (k : ℕ) (hk : k ∈ S) :
      gMeasure (2^J) 1 (E k) = gaussianReal 0 1 (Icc (-a) a) := by
    have heq : E k = siblingZ J i k ⁻¹' Icc (-a) a := by
      ext x
      change |siblingZ J i k x| ≤ a ↔ -a ≤ siblingZ J i k x ∧ siblingZ J i k x ≤ a
      exact abs_le
    rw [heq, ← Measure.map_apply (show Measurable (siblingZ J i k) from
      ((gBlockSum_measurable (2^J) (siblingBlock J i k)).div_const _).mono (gSigma_le (2^J) (↑(siblingBlock J i k))) le_rfl)
      measurableSet_Icc, siblingZ_law J i (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
  rw [Finset.prod_congr rfl hval,Finset.prod_const,Finset.card_range]

end R256.Actual

end

/-! ## R256.ActualGoodMesh -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

def intervalContains (a b : ℕ×ℕ) : Prop := b.1 ≤ a.1 ∧ a.2 ≤ b.2
instance (a b : ℕ×ℕ) : Decidable (intervalContains a b) := by
  unfold intervalContains; infer_instance

theorem meshSpan_disjoint_order {N : ℕ} {a b : ℕ×ℕ}
    (ha : a.1<a.2) (hb : b.1<b.2) (haN : a.2≤N) (hbN : b.2≤N)
    (hd : Disjoint (meshSpan N a.1 a.2) (meshSpan N b.1 b.2)) :
    a.2 ≤ b.1 ∨ b.2 ≤ a.1 := by
  by_contra! h
  let z := max a.1 b.1
  have hzA : z < a.2 := max_lt ha h.1
  have hzB : z < b.2 := max_lt h.2 hb
  let i : Fin N := ⟨z,hzA.trans_le haN⟩
  exact Finset.disjoint_left.mp hd (show i ∈ meshSpan N a.1 a.2 from mem_meshSpan.mpr ⟨le_max_left ..,hzA⟩)
    (show i ∈ meshSpan N b.1 b.2 from mem_meshSpan.mpr ⟨le_max_right ..,hzB⟩)

theorem meshSpan_subset_contained {N : ℕ} {a b : ℕ×ℕ}
    (ha : a.1<a.2) (haN : a.2≤N)
    (hsub : meshSpan N a.1 a.2 ⊆ meshSpan N b.1 b.2) :
    intervalContains a b := by
  let i : Fin N := ⟨a.1,ha.trans_le haN⟩
  let j : Fin N := ⟨a.2-1,by omega⟩
  have hi := mem_meshSpan.mp (hsub (show i ∈ meshSpan N a.1 a.2 from mem_meshSpan.mpr ⟨le_rfl,ha⟩))
  have hj := mem_meshSpan.mp (hsub (show j ∈ meshSpan N a.1 a.2 from mem_meshSpan.mpr ⟨by change a.1 ≤ a.2-1; omega,by change a.2-1<a.2; omega⟩))
  change b.1≤a.1 ∧ a.2≤b.2
  have hj' := hj.2
  change a.2-1<b.2 at hj'
  exact ⟨hi.1,by omega⟩

noncomputable def goodPairs (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin (2^J) × Fin (J+1))).filter
    (fun z => u < |blockZ J z.1 z.2.val x|)).image
    (fun z => (dyadStart z.1.val z.2.val,dyadEnd z.1.val z.2.val))

theorem goodPair_data {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) :
    ∃ i : Fin (2^J), ∃ k : ℕ, k≤J ∧ a=(dyadStart i.val k,dyadEnd i.val k) ∧
      u < |blockZ J i k x| := by
  obtain ⟨⟨i,k⟩,h,hEq⟩ := Finset.mem_image.mp ha
  exact ⟨i,k.val,by omega,hEq.symm,(Finset.mem_filter.mp h).2⟩

theorem goodPair_bounds {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) : a.1<a.2 ∧ a.2≤2^J := by
  obtain ⟨i,k,hk,rfl,_⟩ := goodPair_data ha
  exact ⟨by change dyadStart i.val k < dyadStart i.val k + 2^k; exact Nat.lt_add_of_pos_right (by positivity),dyad_end_le hk i.isLt⟩

theorem goodPair_laminar {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a b : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) (hb : b ∈ goodPairs J u x) :
    (a.2 ≤ b.1 ∨ b.2 ≤ a.1) ∨ intervalContains a b ∨ intervalContains b a := by
  have hba := goodPair_bounds ha
  have hbb := goodPair_bounds hb
  obtain ⟨i,k,hk,rfl,_⟩ := goodPair_data ha
  obtain ⟨j,l,hl,rfl,_⟩ := goodPair_data hb
  rcases le_total k l with h | h
  · rcases dyad_laminar J i j h with hd | hsub
    · exact Or.inl (meshSpan_disjoint_order hba.1 hbb.1 hba.2 hbb.2 hd)
    · exact Or.inr (Or.inl (meshSpan_subset_contained hba.1 hba.2 hsub))
  · rcases dyad_laminar J j i h with hd | hsub
    · exact Or.inl (meshSpan_disjoint_order hba.1 hbb.1 hba.2 hbb.2 hd.symm)
    · exact Or.inr (Or.inr (meshSpan_subset_contained hbb.1 hbb.2 hsub))

noncomputable def maximalGood (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : Finset (ℕ×ℕ) :=
  (goodPairs J u x).filter (fun a => ∀ b ∈ goodPairs J u x, intervalContains a b → a=b)

theorem maximal_good_contains {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) :
    ∃ b ∈ maximalGood J u x, intervalContains a b := by
  let C := (goodPairs J u x).filter (fun b => intervalContains a b)
  have hC : C.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl,le_rfl⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image C (fun z => z.2-z.1) hC
  have hbg := (Finset.mem_filter.mp hb).1
  have hcontain := (Finset.mem_filter.mp hb).2
  refine ⟨b,Finset.mem_filter.mpr ⟨hbg,?_⟩,hcontain⟩
  intro c hc hbc
  have hac : intervalContains a c := ⟨hbc.1.trans hcontain.1,hcontain.2.trans hbc.2⟩
  have hlen := hmax c (Finset.mem_filter.mpr ⟨hc,hac⟩)
  have hbounds := goodPair_bounds hbg
  apply Prod.ext <;> unfold intervalContains at * <;> omega

theorem maximal_good_disjoint (J : ℕ) (u : ℝ) (x : GSpace (2^J)) :
    (↑(maximalGood J u x) : Set (ℕ×ℕ)).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1) := by
  intro a ha b hb hab
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  rcases goodPair_laminar ha'.1 hb'.1 with h | h | h
  · exact h
  · exact (hab (ha'.2 b hb'.1 h)).elim
  · exact (hab (hb'.2 a ha'.1 h).symm).elim

noncomputable def goodLeaves (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : Finset (Fin (2^J)) :=
  Finset.univ.filter (fun i => ∃ k : Fin (J+1), u < |blockZ J i k.val x|)

theorem goodLeaves_card_le (J : ℕ) (u : ℝ) (x : GSpace (2^J)) :
    (goodLeaves J u x).card ≤ ∑ a ∈ maximalGood J u x, (a.2-a.1) := by
  let T := (maximalGood J u x).biUnion (fun a => meshSpan (2^J) a.1 a.2)
  have hsub : goodLeaves J u x ⊆ T := by
    intro i hi
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hi).2
    let a := (dyadStart i.val k.val,dyadEnd i.val k.val)
    have ha : a ∈ goodPairs J u x := Finset.mem_image.mpr
      ⟨(i,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩
    obtain ⟨b,hb,hcont⟩ := maximal_good_contains ha
    refine Finset.mem_biUnion.mpr ⟨b,hb,mem_meshSpan.mpr ?_⟩
    exact ⟨hcont.1.trans (dyad_start_le ..), (lt_dyad_end ..).trans_le hcont.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  have h := Finset.card_biUnion_le (s := maximalGood J u x)
    (t := fun a => meshSpan (2^J) a.1 a.2)
  calc T.card ≤ ∑ a ∈ maximalGood J u x, (meshSpan (2^J) a.1 a.2).card := h
    _ = ∑ a ∈ maximalGood J u x, (a.2-a.1) := Finset.sum_congr rfl (fun a ha =>
      meshSpan_card (goodPair_bounds (Finset.mem_filter.mp ha).1).2)

end R256.Actual

end

/-! ## R256.ActualLowerMesh -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

theorem good_pair_increment_power {J : ℕ} {u r : ℝ} {x : GSpace (2^J)}
    (hu : 0 ≤ u) (hr : 2 ≤ r) {a : ℕ×ℕ} (ha : a ∈ goodPairs J u x) :
    u ^ r * ((a.2-a.1 : ℕ) : ℝ) ≤ ‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖ ^ r := by
  obtain ⟨i,k,hk,rfl,hgood⟩ := goodPair_data ha
  have hsq : 0 < Real.sqrt ((2:ℝ)^k) := Real.sqrt_pos.mpr (by positivity)
  have hstep : u * Real.sqrt ((2:ℝ)^k) ≤
      |∑ j ∈ dyadBlock J i k, x j| := by
    unfold blockZ at hgood
    rw [abs_div, abs_of_pos hsq] at hgood
    exact (lt_div_iff₀ hsq).mp hgood |>.le
  have hs1 : 1 ≤ Real.sqrt ((2:ℝ)^k) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  have hpow : (2:ℝ)^k ≤ (Real.sqrt ((2:ℝ)^k))^r := by
    calc (2:ℝ)^k = (Real.sqrt ((2:ℝ)^k))^((2:ℕ):ℝ) := by
          rw [Real.rpow_natCast,Real.sq_sqrt (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs1 (by exact_mod_cast hr)
  rw [show (dyadEnd i.val k-dyadStart i.val k) = 2^k by simp [dyadEnd],
    Nat.cast_pow, Nat.cast_ofNat, meshSpan_increment (2^J) _ _ x (by simp [dyadEnd]),
    show ‖(∑ j ∈ meshSpan (2^J) (dyadStart i.val k) (dyadEnd i.val k),x j)‖ =
      |∑ j ∈ dyadBlock J i k,x j| by rfl]
  calc u^r * (2:ℝ)^k ≤ u^r * (Real.sqrt ((2:ℝ)^k))^r :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hu _)
    _ = (u * Real.sqrt ((2:ℝ)^k))^r := (Real.mul_rpow hu hsq.le).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hu hsq.le) hstep (by linarith)

theorem lower_variation_from_goodCount (J : ℕ) (u r : ℝ) (x : GSpace (2^J))
    (hu : 0 ≤ u) (hr : 2 ≤ r) :
    ENNReal.ofReal (u * ((goodLeaves J u x).card : ℝ)^(1/r)) ≤
      variationR r (fun t => gPartial (2^J) t x) := by
  have hsum : u^r * ((goodLeaves J u x).card : ℝ) ≤
      ∑ a ∈ maximalGood J u x, ‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖ ^ r := by
    calc u^r * ((goodLeaves J u x).card : ℝ) ≤
        u^r * ((∑ a ∈ maximalGood J u x, (a.2-a.1)) : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast goodLeaves_card_le J u x) (Real.rpow_nonneg hu _)
      _ = ∑ a ∈ maximalGood J u x, u^r * ((a.2-a.1 : ℕ) : ℝ) := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun a ha =>
        good_pair_increment_power hu hr (Finset.mem_filter.mp ha).1)
  have hr0 : 0 < r := by linarith
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hu _) (by positivity)) hsum (one_div_pos.mpr hr0).le
  rw [Real.mul_rpow (Real.rpow_nonneg hu _) (by positivity), ← Real.rpow_mul hu,
    show r*(1/r)=1 by field_simp [ne_of_gt hr0], Real.rpow_one] at hpow
  refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
  exact interval_packing_variation r hr0 (fun t => gPartial (2^J) t x) _
    (fun a ha => (goodPair_bounds (Finset.mem_filter.mp ha).1).1)
    (maximal_good_disjoint J u x)

def badLeaf (J : ℕ) (i : Fin (2^J)) (u : ℝ) : Set (GSpace (2^J)) :=
  {x | ∀ k ≤ J, |blockZ J i k x| ≤ u}

theorem measurable_badLeaf (J : ℕ) (i : Fin (2^J)) (u : ℝ) :
    MeasurableSet (badLeaf J i u) := by
  have heq : badLeaf J i u = ⋂ k : Fin (J+1), {x | |blockZ J i k.val x| ≤ u} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun k => hx k.val (by omega)
    · intro hx k hk
      exact mem_iInter.mp hx ⟨k,by omega⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  have h : Measurable (blockZ J i k.val) := by unfold blockZ; fun_prop
  exact measurableSet_le h.abs measurable_const

noncomputable def badCount (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : ℝ≥0∞ :=
  ∑ i : Fin (2^J), (badLeaf J i u).indicator (fun _ => 1) x

theorem measurable_badCount (J : ℕ) (u : ℝ) : Measurable (badCount J u) := by
  unfold badCount
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (measurable_badLeaf J i u))

theorem badCount_add_good (J : ℕ) (u : ℝ) (x : GSpace (2^J)) :
    badCount J u x + ((goodLeaves J u x).card : ℝ≥0∞) = ((2^J : ℕ) : ℝ≥0∞) := by
  classical
  have hg : ((goodLeaves J u x).card : ℝ≥0∞) =
      ∑ i : Fin (2^J), if x ∈ badLeaf J i u then 0 else 1 := by
    unfold goodLeaves
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x ∈ badLeaf J i u
    · rw [if_pos h,if_neg]
      intro h'
      obtain ⟨k,hk⟩ := h'
      exact not_lt_of_ge (h k.val (by omega)) hk
    · rw [if_neg h,if_pos]
      unfold badLeaf at h
      simp only [mem_setOf_eq, not_forall] at h
      obtain ⟨k,hk⟩ := h
      push_neg at hk
      exact ⟨⟨k,Nat.lt_succ_of_le hk.1⟩,hk.2⟩
  rw [hg,badCount,← Finset.sum_add_distrib]
  simp only [Set.indicator_apply]
  have hsum : ∑ i : Fin (2^J), ((if x ∈ badLeaf J i u then 1 else 0)+ (if x ∈ badLeaf J i u then 0 else 1) : ℝ≥0∞) =
      ∑ i : Fin (2^J), 1 := by
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [hsum]
  simp

theorem badCount_integral_bound (J : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∫⁻ x, badCount J u x ∂gMeasure (2^J) 1 ≤
      ((2^J : ℕ) : ℝ≥0∞) *
        (gaussianReal 0 1 (Icc (-((1+Real.sqrt 2)*u)) ((1+Real.sqrt 2)*u))) ^ J := by
  unfold badCount
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (measurable_badLeaf J i u))]
  calc (∑ i : Fin (2^J), ∫⁻ a, (badLeaf J i u).indicator (fun _ => 1) a ∂gMeasure (2^J) 1)
      = ∑ i : Fin (2^J), gMeasure (2^J) 1 (badLeaf J i u) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [lintegral_indicator (measurable_badLeaf J i u),lintegral_const,Measure.restrict_apply_univ,one_mul]
    _ ≤ ∑ _i : Fin (2^J), (gaussianReal 0 1 (Icc (-((1+Real.sqrt 2)*u)) ((1+Real.sqrt 2)*u))) ^ J :=
        Finset.sum_le_sum (fun i _ => gauss_tree_bad J i u hu)
    _ = _ := by simp [nsmul_eq_mul]

end R256.Actual

end

/-! ## R256.ActualGaussianTail -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

theorem gaussian_tail_unit_interval {a : ℝ} (ha : 0 ≤ a) :
    (1/3 : ℝ)*Real.exp (-(a+1)^2/2) ≤
      (gaussianReal 0 1 (Ioc a (a+1))).toReal := by
  let C := (1/3:ℝ)*Real.exp (-(a+1)^2/2)
  have hC : 0 ≤ C := by positivity
  have hpoint (x : ℝ) (hx : x ∈ Ioc a (a+1)) : C ≤ gaussianPDFReal 0 1 x := by
    have hx0 : 0 ≤ x := ha.trans hx.1.le
    have hsq : x^2 ≤ (a+1)^2 := by nlinarith [hx.2]
    have h_exp := Real.exp_le_exp.mpr (show -(a+1)^2/2 ≤ -x^2/2 by linarith)
    have hc : (1/3:ℝ) ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      have hs : Real.sqrt (2*Real.pi) ≤ 3 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
      linarith
    unfold C
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    exact mul_le_mul hc h_exp (Real.exp_pos _).le (by positivity)
  have hconst : IntegrableOn (fun _ : ℝ => C) (Ioc a (a+1)) := by
    apply integrableOn_const
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    · exact eNorm_ne_top
  have hI := setIntegral_mono_on hconst (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hpoint
  rw [setIntegral_const, smul_eq_mul,Measure.real_def,Real.volume_Ioc,
    show a+1-a=1 by ring,ENNReal.ofReal_one,ENNReal.toReal_one,one_mul] at hI
  rw [gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0)≠0),ENNReal.toReal_ofReal (hC.trans hI)]
  exact hI

noncomputable def meshThreshold (J : ℕ) : ℝ :=
  (1/4:ℝ)*Real.sqrt (Real.log ((J:ℝ)+1))

theorem gaussian_mesh_allbad_small (J : ℕ) (hJ : 200 ≤ J)
    (hlog : 16 ≤ Real.log ((J:ℝ)+1)) :
    (gaussianReal 0 1
        (Icc (-((1+Real.sqrt 2)*meshThreshold J)) ((1+Real.sqrt 2)*meshThreshold J))) ^ J ≤
       (1/4 : ℝ≥0∞) := by
  let L := Real.log ((J:ℝ)+1)
  let a := (1+Real.sqrt 2)*meshThreshold J
  let q := gaussianReal 0 1 (Icc (-a) a)
  have ha : 0 ≤ a := by unfold a meshThreshold; positivity
  have hL0 : 0 ≤ L := by linarith
  have hsL : 4 ≤ Real.sqrt L := by
    have hs := Real.sqrt_le_sqrt (show (4:ℝ)^2 ≤ L by norm_num; exact hlog)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ)≤4)] at hs
  have hsa : a+1 ≤ Real.sqrt L := by
    have hs2 : Real.sqrt (2:ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hsa' : a ≤ (3/4:ℝ)*Real.sqrt L := by
      unfold a meshThreshold L
      nlinarith [Real.sqrt_nonneg (Real.log ((J:ℝ)+1))]
    linarith
  have htail := gaussian_tail_unit_interval ha
  have he : Real.exp (-L/2) = (Real.sqrt ((J:ℝ)+1))⁻¹ := by
    rw [show -L/2 = L*(-(1/2)) by ring,Real.exp_mul,show Real.exp L=(J:ℝ)+1 from Real.exp_log (by positivity),
      Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]
  have htlower : (1/3:ℝ)*(Real.sqrt ((J:ℝ)+1))⁻¹ ≤ (gaussianReal 0 1 (Ioc a (a+1))).toReal := by
    rw [← he]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans htail
    have hsq := Real.sq_sqrt hL0
    nlinarith
  have hcomp : Ioc a (a+1) ⊆ (Icc (-a) a)ᶜ := by
    intro x hx hc
    exact not_lt_of_ge hc.2 hx.1
  have hq1 : q ≤ 1 := by
    unfold q
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hqfinite : q ≠ ⊤ := ne_of_lt (hq1.trans_lt ENNReal.one_lt_top)
  have htail' := ENNReal.toReal_mono
    (ne_of_lt (measure_lt_top (gaussianReal 0 1) _)) (measure_mono (μ:=gaussianReal 0 1) hcomp)
  rw [measure_compl measurableSet_Icc (by finiteness),measure_univ,
    ENNReal.toReal_sub_of_le hq1 ENNReal.one_ne_top,ENNReal.toReal_one] at htail'
  let eps := (1/3:ℝ)*(Real.sqrt ((J:ℝ)+1))⁻¹
  have hq : q.toReal ≤ 1-eps := by unfold eps; linarith
  have hqexp : q.toReal ≤ Real.exp (-eps) :=
    hq.trans (by linarith [Real.add_one_le_exp (-eps)])
  have hjreal : (200:ℝ) ≤ J := by exact_mod_cast hJ
  have hsJ : 0 < Real.sqrt ((J:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hbig : 4 ≤ (J:ℝ)*eps := by
    have hs : 12 * Real.sqrt ((J:ℝ)+1) ≤ (J:ℝ) := by
      have hh : (J:ℝ)^2 ≥ 144 * ((J:ℝ)+1) := by nlinarith
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ (J:ℝ)+1 by positivity)
      nlinarith
    unfold eps
    rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hsJ]
    linarith
  have hpow : q.toReal ^ J ≤ (1/4:ℝ) := calc
    q.toReal ^ J ≤ (Real.exp (-eps))^J := pow_le_pow_left₀ ENNReal.toReal_nonneg hqexp _
    _ = Real.exp (-(J:ℝ)*eps) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1/4:ℝ) := by
      rw [Real.exp_neg]
      rw [inv_eq_one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp 4]
  change q^J ≤ (1/4:ℝ≥0∞)
  have hfinite : q^J ≠ ⊤ := ENNReal.pow_ne_top hqfinite
  apply (ENNReal.toReal_le_toReal hfinite (by norm_num)).mp
  rw [ENNReal.toReal_pow]
  simpa using hpow

end R256.Actual

end

/-! ## R256.ActualGaussianLower -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

theorem gaussian_mesh_half_coverage (J : ℕ) (hJ : 200 ≤ J)
    (hlog : 16 ≤ Real.log ((J:ℝ)+1)) :
    (1/2 : ℝ≥0∞) ≤ gMeasure (2^J) 1
      {x | ((2^J : ℕ) : ℝ≥0∞)/2 ≤ ((goodLeaves J (meshThreshold J) x).card : ℝ≥0∞)} := by
  classical
  let μ := gMeasure (2^J) 1
  let N : ℝ≥0∞ := (2^J : ℕ)
  let u := meshThreshold J
  let B := {x | N/2 ≤ badCount J u x}
  have hu : 0 ≤ u := by unfold u meshThreshold; positivity
  have hBound := (badCount_integral_bound J u hu).trans
    (mul_le_mul_right (gaussian_mesh_allbad_small J hJ hlog) N)
  have hm := mul_meas_ge_le_lintegral (μ := μ) (measurable_badCount J u) (N/2)
  have hmul : N/2 * μ B ≤ N*(1/4:ℝ≥0∞) := hm.trans hBound
  have hNpos : N ≠ 0 := by unfold N; positivity
  have hNfinite : N ≠ ⊤ := by unfold N; simp
  have hm' : N * ((2:ℝ≥0∞)⁻¹ * μ B) ≤ N*((2:ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹) := by
    have h4 : (4:ℝ≥0∞)⁻¹=(2:ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (by left; norm_num) (by right; norm_num)]
      norm_num
    simpa only [div_eq_mul_inv,mul_assoc,one_mul,h4] using hmul
  have hsmall := (ENNReal.mul_le_mul_iff_right hNpos hNfinite).mp hm'
  have hB : μ B ≤ (1/2:ℝ≥0∞) := by
    apply (ENNReal.mul_le_mul_iff_right (show (2:ℝ≥0∞)⁻¹ ≠ 0 by norm_num)
      (show (2:ℝ≥0∞)⁻¹ ≠ ⊤ by norm_num)).mp
    simpa [one_div] using hsmall
  have hBmeas : MeasurableSet B := measurableSet_le measurable_const (measurable_badCount J u)
  have hBcomp : (1/2:ℝ≥0∞) ≤ μ Bᶜ := by
    rw [measure_compl hBmeas (ne_of_lt (measure_lt_top μ _)),measure_univ]
    exact (by simpa using tsub_le_tsub_left hB (1:ℝ≥0∞))
  refine hBcomp.trans (measure_mono ?_)
  intro x hx
  have hx' : badCount J u x < N/2 := lt_of_not_ge hx
  have heq := badCount_add_good J u x
  change N/2 ≤ ((goodLeaves J u x).card : ℝ≥0∞)
  by_contra! hh
  have h := ENNReal.add_lt_add hx' hh
  rw [heq] at h
  have halg : N/2+N/2=N := by
    have he : (2:ℝ≥0∞)⁻¹+(2:ℝ≥0∞)⁻¹=1 := by
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [div_eq_mul_inv, ← mul_add,he,mul_one]
  change N < N/2 + N/2 at h
  rw [halg] at h
  exact (lt_irrefl N) h

theorem mesh_power_factor (J : ℕ) (r : ℝ) (hr : 2 ≤ r) (hJ : 1 ≤ J)
    (hbudget : (J:ℝ)*(r-2) ≤ 1) :
    Real.sqrt ((2:ℝ)^J)/2 ≤ (((2:ℝ)^J)/2)^(1/r) := by
  have hJreal : (1:ℝ)≤J := by exact_mod_cast hJ
  have hr0 : 0 < r := by linarith
  have hpow : (2:ℝ)^J = (2:ℝ)^((J:ℝ)) := (Real.rpow_natCast ..).symm
  rw [hpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  have hsub (a : ℝ) : (2:ℝ)^a/2 = (2:ℝ)^(a-1) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [hsub,hsub, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh : (J:ℝ)/2-1 ≤ ((J:ℝ)-1)/r := (le_div_iff₀ hr0).mpr (by nlinarith)
  convert hh using 1 <;> ring

theorem gaussian_mesh_growth_prob (J : ℕ) (r : ℝ) (hr : 2 ≤ r)
    (hJ : 200 ≤ J) (hlog : 16 ≤ Real.log ((J:ℝ)+1))
    (hbudget : (J:ℝ)*(r-2) ≤ 1) :
    (1/2:ℝ≥0∞) ≤ gMeasure (2^J) 1
      {x | ENNReal.ofReal (meshThreshold J*Real.sqrt ((2:ℝ)^J)/2) ≤
       variationR r (fun t => gPartial (2^J) t x)} := by
  refine (gaussian_mesh_half_coverage J hJ hlog).trans (measure_mono ?_)
  intro x hx
  have hN : (((2:ℕ)^J : ℝ≥0∞)/2) ≠ ⊤ := by simp <;> finiteness
  have hcard := ENNReal.toReal_mono (show ((goodLeaves J (meshThreshold J) x).card : ℝ≥0∞) ≠ ⊤ by simp) hx
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat] at hcard
  have hu : 0 ≤ meshThreshold J := by unfold meshThreshold; positivity
  have hpow := Real.rpow_le_rpow (show (0:ℝ) ≤ (2:ℝ)^J/2 by positivity) hcard (by positivity : 0 ≤ 1/r)
  have hfactor := mesh_power_factor J r hr (by omega) hbudget
  have hlo := lower_variation_from_goodCount J (meshThreshold J) r x hu hr
  apply le_trans _ hlo
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hfactor.trans hpow) hu

end R256.Actual

end

/-! ## R256.ActualLowerMain -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators ProbabilityTheory

theorem g_terminal_law (N : ℕ) (v : ℝ≥0) :
    (gMeasure N v).map (gPartial N N) = gaussianReal 0 ((N:ℝ≥0)*v) := by
  have h := g_sum_law N v Finset.univ
  have heq : gPartial N N = fun x : GSpace N => ∑ i : Fin N, x i := by
    funext x
    simp [gPartial,Fin.is_lt]
  rw [heq]
  simpa using h

theorem gaussian_terminal_eLpNorm (N : ℕ) (p : ℝ≥0∞) :
    eLpNorm (gPartial N N) p (gMeasure N 1) =
      ENNReal.ofReal (Real.sqrt (N:ℝ)) * eLpNorm id p (gaussianReal 0 1) := by
  have hm : Measurable (gPartial N N) := by
    unfold gPartial
    apply Finset.measurable_sum
    intro i hi
    simpa [Fin.is_lt] using measurable_pi_apply (X:=fun _ : Fin N => ℝ) i
  have h := eLpNorm_map_measure (g:=id) (p:=p) (μ:=gMeasure N 1)
    stronglyMeasurable_id.aestronglyMeasurable hm.aemeasurable
  rw [g_terminal_law,mul_one] at h
  have hx : (gaussianReal 0 1).map (fun x => Real.sqrt (N:ℝ) * x) = gaussianReal 0 (N:ℝ≥0) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      push_cast
      rw [Real.sq_sqrt (by positivity),mul_one]
  have ht := eLpNorm_map_measure (g:=id) (p:=p) (μ:=gaussianReal 0 1)
    stronglyMeasurable_id.aestronglyMeasurable
    (show Measurable (fun x : ℝ => Real.sqrt (N:ℝ)*x) by fun_prop).aemeasurable
  rw [hx] at ht
  have hf : id ∘ (fun x : ℝ => Real.sqrt (N:ℝ)*x) = Real.sqrt (N:ℝ) • id := rfl
  rw [hf,eLpNorm_const_smul] at ht
  rw [show id ∘ gPartial N N = gPartial N N from rfl] at h
  rw [← h,ht]
  simp [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem actual_gaussian_lower_growth (r : ℝ) (hr : 2 < r)
    (hnear : Real.exp 16+201 ≤ 1/(r-2)) :
    let J := Nat.floor (1/(r-2))
    let N := 2^J
    (1/2:ℝ≥0∞) ≤ gMeasure N 1 {x |
      ENNReal.ofReal (Real.sqrt (N:ℝ) * growthA r /16) ≤ variationR r
        (fun t => ((gMeasure N 1)[gPartial N N | gFiltration N t]) x)} := by
  dsimp only
  let J := Nat.floor (1/(r-2))
  let N : ℕ := 2^J
  let μ := gMeasure N 1
  have heps : 0 < r-2 := by linarith
  have h200 : (200:ℝ)≤1/(r-2) := by linarith [Real.exp_pos 16]
  have hJ : 200 ≤ J := Nat.le_floor (by exact_mod_cast h200)
  have hJle : (J:ℝ) ≤ 1/(r-2) := Nat.floor_le (by positivity)
  have hJhigh : 1/(r-2) < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hlog : 16 ≤ Real.log ((J:ℝ)+1) := by
    rw [← Real.log_exp (16:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hbudget : (J:ℝ)*(r-2) ≤ 1 := (le_div_iff₀ heps).mp hJle
  have hprob := gaussian_mesh_growth_prob J r hr.le hJ hlog hbudget
  have hA : growthA r ≤ 2 * Real.sqrt (Real.log ((J:ℝ)+1)) := by
    have hJr : (200:ℝ) ≤ J := by exact_mod_cast hJ
    have harg : 2+1/(r-2) ≤ ((J:ℝ)+1)^2 := by nlinarith
    have hlog' := Real.log_le_log (show (0:ℝ)<2+1/(r-2) by positivity) harg
    rw [Real.log_pow] at hlog'
    unfold growthA
    have hs := Real.sq_sqrt (show 0 ≤ Real.log ((J:ℝ)+1) by linarith)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith
  have hthresh : ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤
       ENNReal.ofReal (meshThreshold J * Real.sqrt ((2:ℝ)^J)/2) := by
    apply ENNReal.ofReal_le_ofReal
    unfold meshThreshold N
    push_cast
    nlinarith [Real.sqrt_nonneg ((2:ℝ)^J)]
  have hh : (1/2:ℝ≥0∞) ≤ μ {x | ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤
         variationR r (fun t=>gPartial N t x)} :=
    hprob.trans (measure_mono (fun x hx => hthresh.trans hx))
  have hae := ae_variation_congr (μ := μ) r
    (fun t => μ[gPartial N N|gFiltration N t]) (gPartial N) (g_partial_condExp N 1)
  have heq : {x | ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤
      variationR r (fun t=> μ[gPartial N N|gFiltration N t] x)} =ᵐ[μ]
      {x | ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤ variationR r (fun t=>gPartial N t x)} := by
    filter_upwards [hae] with x hx
    change (ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/16) ≤ variationR r (fun t=> μ[gPartial N N|gFiltration N t] x)) ↔ _
    rw [hx]
  rw [← measure_congr heq] at hh
  exact hh

end R256.Actual

end

/-! ## R256.ActualOrliczLower -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

theorem PsiAlpha_nonneg {α z : ℝ} (hα : 0 ≤ α) (hz : 0 ≤ z) :
    0 ≤ orliczPsiAlpha α z := by
  have h := monotoneOn_PsiAlpha hα (show (0:ℝ) ∈ Ici 0 by simp) (show z∈Ici 0 from hz) hz
  simpa [orliczPsiAlpha] using h

theorem PsiAlpha_lower_half {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    z^2/(2*(orliczL (z/2))^α) ≤ orliczPsiAlpha α z := by
  let C := z/(orliczL (z/2))^α
  have hmid : 0 < z/2 := by positivity
  have hn (t : ℝ) (ht : t∈Icc (z/2) z) : C ≤ 2*t/(orliczL t)^α := by
    have hL := orliczL_antitone hmid ht.1
    have ht0 : 0 < t := hmid.trans_le ht.1
    have hpow := Real.rpow_le_rpow (le_of_lt (orliczL_pos ht0)) hL hα
    unfold C
    exact (div_le_div_of_nonneg_left hz.le (Real.rpow_pos_of_pos (orliczL_pos ht0) _) hpow).trans
      (div_le_div_of_nonneg_right (by linarith [ht.1]) (Real.rpow_nonneg (le_of_lt (orliczL_pos ht0)) _))
  have hfin := intervalIntegrable_PsiAlpha hα hz.le
  have hmidfin : IntervalIntegrable (fun t => 2*t/(orliczL t)^α) volume (z/2) z :=
    hfin.mono_set (by
      rw [uIcc_of_le (by linarith : z/2≤z),uIcc_of_le hz.le]
      intro t ht
      exact ⟨by linarith [ht.1],ht.2⟩)
  have hm := intervalIntegral.integral_mono_on (show z/2≤z by linarith)
      (intervalIntegrable_const (c:=C)) hmidfin hn
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have hmon := intervalIntegral.integral_mono_interval (f:=fun t=>2*t/(orliczL t)^α)
    hmid.le (show z/2≤z by linarith) le_rfl (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (by linarith [ht.1]) (Real.rpow_nonneg (le_of_lt (orliczL_pos ht.1)) _)) hfin
  unfold orliczPsiAlpha
  calc z^2/(2*(orliczL (z/2))^α) = (z-z/2)*C := by unfold C; ring
    _ ≤ _ := hm.trans hmon

theorem luxPartition_ge_of_modular_gt {H : Type*} [NormedAddCommGroup H]
    (Φ : ℝ→ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℕ → H) {n : ℕ} (π : Fin (n+1)→ℕ) {b : ℝ} (hb : 0<b)
    (hmod : 1 < modular Φ m π b) :
    ENNReal.ofReal b ≤ luxPartition Φ m π := by
  apply le_sInf
  rintro _ ⟨c,hc,hcmod,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  exact (not_lt_of_ge (hcmod.trans' (modular_antitone_pos Φ hΦ m π hc h.le))) hmod

theorem good_pair_modular_lower {J : ℕ} {u α B : ℝ} (x : GSpace (2^J))
    (hu : 0 < u) (hα : 0 ≤ α) (hB : 0 < B) {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) :
    u^2 * ((a.2-a.1 : ℕ):ℝ)/(2*B^2*(orliczL (u/(2*B)))^α) ≤
      orliczPsiAlpha α (‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖ / B) := by
  obtain ⟨i,k,hk,rfl,hgood⟩ := goodPair_data ha
  let z := ‖gPartial (2^J) (dyadEnd i.val k) x - gPartial (2^J) (dyadStart i.val k) x‖ / B
  have hsq := Real.sqrt_pos.mpr (show 0 < (2:ℝ)^k by positivity)
  have hinc : u * Real.sqrt ((2:ℝ)^k) ≤
      ‖gPartial (2^J) (dyadEnd i.val k) x - gPartial (2^J) (dyadStart i.val k) x‖ := by
    unfold blockZ at hgood
    rw [abs_div, abs_of_pos hsq] at hgood
    rw [meshSpan_increment (2^J) _ _ x (by simp [dyadEnd])]
    exact (lt_div_iff₀ hsq).mp hgood |>.le
  have hs1 : 1 ≤ Real.sqrt ((2:ℝ)^k) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  have hstep : 0 < u/B := by positivity
  have hz : u*Real.sqrt ((2:ℝ)^k)/B ≤ z := div_le_div_of_nonneg_right hinc hB.le
  have hz' : u/B ≤ z := le_trans (div_le_div_of_nonneg_right (by nlinarith) hB.le) hz
  have hz0 : 0 < z := hstep.trans_le hz'
  have hL := orliczL_antitone (show 0 < u/(2*B) by positivity)
     (show u/(2*B) ≤ z/2 by rw [mul_comm 2 B,← div_div]; linarith)
  have hpow := Real.rpow_le_rpow (le_of_lt (orliczL_pos (show 0 < z/2 by positivity))) hL hα
  have hnum : u^2*(2:ℝ)^k/B^2 ≤ z^2 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ (2:ℝ)^k by positivity)
    have hh : (u*Real.sqrt ((2:ℝ)^k)/B)^2 ≤ z^2 :=
      pow_le_pow_left₀ (by positivity) hz 2
    rw [div_pow,mul_pow,hs] at hh
    exact hh
  have hden : 0 < 2*(orliczL (z/2))^α := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (orliczL_pos (by positivity)) _)
  have hden2 : 2*(orliczL (z/2))^α ≤ 2*(orliczL (u/(2*B)))^α := by linarith
  rw [show (dyadEnd i.val k-dyadStart i.val k)=2^k by simp [dyadEnd],Nat.cast_pow,Nat.cast_ofNat]
  change _ ≤ orliczPsiAlpha α z
  calc u^2*(2:ℝ)^k/(2*B^2*(orliczL (u/(2*B)))^α) =
      (u^2*(2:ℝ)^k/B^2)/(2*(orliczL (u/(2*B)))^α) := by ring
    _ ≤ z^2/(2*(orliczL (z/2))^α) :=
      (div_le_div_of_nonneg_left (by positivity) hden hden2).trans
        (div_le_div_of_nonneg_right hnum hden.le)
    _ ≤ _ := PsiAlpha_lower_half hα hz0

theorem orlicz_mesh_lower_from_count (J : ℕ) (u α B : ℝ) (x : GSpace (2^J))
    (hu : 0<u) (hα : 0≤α) (hB : 0<B)
    (hbig : 1 < u^2 * ((goodLeaves J u x).card : ℝ)/(2*B^2*(orliczL (u/(2*B)))^α)) :
    ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial (2^J) t x) := by
  let C := u^2/(2*B^2*(orliczL (u/(2*B)))^α)
  have hC : 0 ≤ C := by
    unfold C
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt (orliczL_pos (by positivity))) _))
  have hsum : C*((goodLeaves J u x).card : ℝ) ≤
      ∑ a ∈ maximalGood J u x, orliczPsiAlpha α (‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖/B) := by
    calc C*((goodLeaves J u x).card : ℝ) ≤ C*((∑ a ∈ maximalGood J u x,(a.2-a.1)) : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast goodLeaves_card_le J u x) hC
      _ = ∑ a ∈ maximalGood J u x, C*((a.2-a.1:ℕ):ℝ) := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have hl := good_pair_modular_lower x hu hα hB (Finset.mem_filter.mp ha).1
        unfold C
        convert hl using 1 <;> ring
  have hbig' : 1 < C*((goodLeaves J u x).card : ℝ) := by
    unfold C
    convert hbig using 1 <;> ring
  obtain ⟨n,π,hπ,hpack⟩ := interval_packing_sum
    (fun z => orliczPsiAlpha α (z/B))
    (fun z hz => PsiAlpha_nonneg hα (div_nonneg hz hB.le))
    (fun t=>gPartial (2^J) t x) (maximalGood J u x)
    (fun a ha => (goodPair_bounds (Finset.mem_filter.mp ha).1).1)
    (maximal_good_disjoint J u x)
  have hmod : 1 < modular (orliczPsiAlpha α) (fun t=>gPartial (2^J) t x) π B :=
    (hbig'.trans_le hsum).trans_le hpack
  unfold variationLux
  apply le_iSup_of_le n
  apply le_iSup_of_le π
  rw [if_pos hπ]
  exact luxPartition_ge_of_modular_gt _ (monotoneOn_PsiAlpha hα) _ _ hB hmod

end R256.Actual

end

/-! ## R256.ActualOrliczMain -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

theorem orlicz_mesh_log_upper (J : ℕ) (b : ℝ) (hb : 0<b)
    (hlog : 16 ≤ Real.log ((J:ℝ)+1))
    (hlarge : Real.log (Real.log (Real.exp (Real.exp 1)+2*b)+1) ≤ Real.log ((J:ℝ)+1)) :
    orliczL (meshThreshold J/(2*(b * Real.sqrt ((2:ℝ)^J)))) ≤
      2*Real.log ((J:ℝ)+1) := by
  let C := Real.exp (Real.exp 1)+2*b
  let N := (2:ℝ)^J
  let u := meshThreshold J
  have hC : 1<C := by unfold C; linarith [Real.add_one_le_exp (Real.exp 1),Real.exp_pos 1]
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hu : 1 ≤ u := by
    unfold u meshThreshold
    have hs := Real.sqrt_le_sqrt hlog
    rw [show Real.sqrt (16:ℝ)=4 by norm_num] at hs
    linarith
  have hsN : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hpos : 0 < u/(2*(b * Real.sqrt N)) := by positivity
  have harg : Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N))) ≤ C*N := by
    have hinv : 1/(u/(2*(b*Real.sqrt N))) ≤ 2*b*N := by
      rw [one_div_div]
      apply (div_le_iff₀ (by linarith : 0<u)).mpr
      calc 2*(b*Real.sqrt N) ≤ 2*b*N := by nlinarith
        _ ≤ 2*b*N*u := le_mul_of_one_le_right (by positivity) hu
    unfold C
    nlinarith [Real.exp_pos (Real.exp 1)]
  have hLogarg := Real.log_le_log (show 0 < Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N))) by positivity) harg
  rw [Real.log_mul (ne_of_gt (by linarith : 0<C)) (ne_of_gt (by linarith : 0<N))] at hLogarg
  have hln2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤Real.exp 1 by linarith [Real.add_one_le_exp 1])
    rwa [Real.log_exp] at this
  have hLogN : Real.log N ≤ (J:ℝ) := by
    unfold N
    rw [Real.log_pow]
    nlinarith
  have hLogC := Real.log_nonneg hC.le
  have hbound : Real.log (Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N)))) ≤
      (Real.log C+1)*((J:ℝ)+1) := by nlinarith
  have hlogpos : 0 < Real.log (Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N)))) :=
    lt_trans (Real.exp_pos _) (exp_one_lt_log_arg hpos)
  have hh := Real.log_le_log hlogpos hbound
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  unfold orliczL
  change Real.log (Real.log (Real.exp (Real.exp 1)+1/(u/(2*(b*Real.sqrt N))))) ≤ _
  exact hh.trans (by change Real.log (Real.log C+1)+Real.log ((J:ℝ)+1) ≤ _; linarith)

theorem exists_nat_large_log (A : ℝ) :
    ∃ J : ℕ, 200 ≤ J ∧ A ≤ Real.log ((J:ℝ)+1) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.exp A)
  let J := max j 200
  refine ⟨J,le_max_right ..,?_⟩
  rw [← Real.log_exp A]
  apply Real.log_le_log (Real.exp_pos _)
  have hjJ : (j:ℝ)≤J := by exact_mod_cast le_max_left j 200
  linarith

theorem gaussian_orlicz_modular_large (α b : ℝ) (hα : 0≤α) (hα1 : α<1) (hb : 0<b) :
    ∃ J : ℕ, 200≤J ∧ 16≤Real.log ((J:ℝ)+1) ∧
      1 < (meshThreshold J)^2 * ((2:ℝ)^J/2) /
        (2*(b*Real.sqrt ((2:ℝ)^J))^2 *
          (orliczL (meshThreshold J/(2*(b*Real.sqrt ((2:ℝ)^J)))))^α) := by
  let C := Real.exp (Real.exp 1)+2*b
  let K := (128*b^2+1)^(1/(1-α))
  obtain ⟨J,hJ,hJlog⟩ := exists_nat_large_log (max 16 (max (Real.log (Real.log C+1)) K))
  have hlog : 16 ≤ Real.log ((J:ℝ)+1) := (le_max_left ..).trans hJlog
  have hC : Real.log (Real.log C+1) ≤ Real.log ((J:ℝ)+1) :=
    (le_max_left ..).trans ((le_max_right ..).trans hJlog)
  have hK : K ≤ Real.log ((J:ℝ)+1) := (le_max_right ..).trans ((le_max_right ..).trans hJlog)
  let L := Real.log ((J:ℝ)+1)
  let N := (2:ℝ)^J
  let u := meshThreshold J
  let B := b*Real.sqrt N
  let P := orliczL (u/(2*B))
  have hL : 0 < L := by linarith
  have hN : 0 < N := by positivity
  have hu : 0 < u := by unfold u meshThreshold; positivity
  have hB : 0 < B := by unfold B; positivity
  have hP0 : 0 < P := orliczL_pos (by positivity)
  have hP : P ≤ 2*L := orlicz_mesh_log_upper J b hb hlog hC
  have hpow : P^α ≤ 2*L^α := by
    refine (Real.rpow_le_rpow hP0.le hP hα).trans ?_
    rw [Real.mul_rpow (by norm_num) hL.le]
    exact mul_le_mul_of_nonneg_right (by
      calc (2:ℝ)^α ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
        _=2 := Real.rpow_one _) (Real.rpow_nonneg hL.le _)
  have hKpow : 128*b^2+1 ≤ L^(1-α) := by
    have h := Real.rpow_le_rpow (show 0≤K by unfold K; positivity) hK (by linarith : 0≤1-α)
    unfold K at h
    rw [← Real.rpow_mul (by positivity : 0≤128*b^2+1),
      show (1/(1-α))*(1-α)=1 by field_simp [ne_of_gt (show 0<1-α by linarith)],Real.rpow_one] at h
    exact h
  have hLpow : 128*b^2 * L^α < L := by
    have hh : L^(1-α)*L^α=L := by rw [← Real.rpow_add hL,sub_add_cancel,Real.rpow_one]
    have h := mul_lt_mul_of_pos_right (show 128*b^2 < L^(1-α) by linarith) (Real.rpow_pos_of_pos hL α)
    rwa [hh] at h
  have hu2 : u^2 = L/16 := by unfold u meshThreshold L; rw [mul_pow,Real.sq_sqrt (by linarith)]; ring
  have hB2 : B^2 = b^2*N := by unfold B; rw [mul_pow,Real.sq_sqrt hN.le]
  refine ⟨J,hJ,hlog,?_⟩
  change 1 < u^2*(N/2)/(2*B^2*P^α)
  rw [lt_div_iff₀ (mul_pos (by positivity) (Real.rpow_pos_of_pos hP0 _)),one_mul,hu2,hB2]
  have hmul : 2*b^2*N*P^α ≤ 2*b^2*N*(2*L^α) := mul_le_mul_of_nonneg_left hpow (by positivity)
  calc 2*(b^2*N)*P^α = 2*b^2*N*P^α := by ring
    _ ≤ _ := hmul
    _ < _ := by nlinarith [mul_lt_mul_of_pos_right hLpow hN]

theorem ae_variationLux_congr {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {μ : Measure Ω} (Φ : ℝ→ℝ) (m m' : ℕ→Ω→H)
    (h : ∀ k, m k =ᵐ[μ] m' k) :
    (fun x=>variationLux Φ (fun t=>m t x)) =ᵐ[μ] (fun x=>variationLux Φ (fun t=>m' t x)) := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [show (fun t=>m t x) = (fun t=>m' t x) from funext hx]

theorem actual_gaussian_orlicz_failure (α b : ℝ) (hα : 0≤α) (hα1 : α<1) (hb : 0<b) :
    ∃ N : ℕ, 0<N ∧
      (1/2:ℝ≥0∞) ≤ gMeasure N 1 {x | ENNReal.ofReal (b*Real.sqrt (N:ℝ)) ≤
        variationLux (orliczPsiAlpha α)
        (fun t => ((gMeasure N 1)[gPartial N N | gFiltration N t]) x)} := by
  obtain ⟨J,hJ,hlog,hbig⟩ := gaussian_orlicz_modular_large α b hα hα1 hb
  let N : ℕ := 2^J
  let B := b*Real.sqrt (N:ℝ)
  let u := meshThreshold J
  let μ := gMeasure N 1
  have hN : 0<N := by positivity
  have hB : 0<B := by unfold B; positivity
  have hu : 0<u := by unfold u meshThreshold; positivity
  have hcov := gaussian_mesh_half_coverage J hJ hlog
  have hprob : (1/2:ℝ≥0∞) ≤ μ {x | ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial N t x)} :=
    hcov.trans (measure_mono (by
      intro x hx
      have hcard := ENNReal.toReal_mono (show ((goodLeaves J u x).card : ℝ≥0∞) ≠ ⊤ by simp) hx
      rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat] at hcard
      have hden : 0 < 2*B^2*(orliczL (u/(2*B)))^α :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos (orliczL_pos (by positivity)) _)
      have hbig' : 1 < u^2 * ((goodLeaves J u x).card:ℝ)/(2*B^2*(orliczL (u/(2*B)))^α) := by
        have heq : (N:ℝ)=(2:ℝ)^J := by unfold N; push_cast; rfl
        unfold B u at *
        rw [heq] at *
        exact hbig.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)) (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt (orliczL_pos (by unfold meshThreshold; positivity))) _)))
      exact orlicz_mesh_lower_from_count J u α B x hu hα hB hbig'))
  have hae := ae_variationLux_congr (orliczPsiAlpha α)
    (fun t=>μ[gPartial N N|gFiltration N t]) (gPartial N) (g_partial_condExp N 1)
  have heq : {x | ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>μ[gPartial N N|gFiltration N t] x)} =ᵐ[μ]
        {x | ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial N t x)} := by
    filter_upwards [hae] with x hx
    change (ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>μ[gPartial N N|gFiltration N t] x)) ↔
        (ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial N t x))
    rw [hx]
  rw [← measure_congr heq] at hprob
  exact ⟨N,hN,hprob⟩

end R256.Actual

end

/-! ## R256.ActualNorms -/

@[expose] public section

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def positiveStrongNorm (p : ℝ) (μ : Measure Ω) (g : Ω→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, g x ^ p ∂μ) ^ (1/p)
noncomputable def positiveWeakOne (μ : Measure Ω) (g : Ω→ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ, if 0<t then ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} else 0

theorem strong_norm_half_event {μ : Measure Ω} {g : Ω → ℝ≥0∞}
    (hg : Measurable g) (p : ℝ) (hp : 1≤p) {A : ℝ≥0∞}
    (h : (1/2:ℝ≥0∞) ≤ μ {x | A≤g x}) :
    (1/2:ℝ≥0∞)*A ≤ positiveStrongNorm p μ g := by
  have hp' : 0 < p := by linarith
  have heq : {x | A≤g x} ⊆ {x | A^p≤(g x)^p} :=
    fun x hx => ENNReal.rpow_le_rpow hx (by linarith)
  have hh := mul_meas_ge_le_lintegral (μ:=μ)
    (hg.pow_const (p:ℝ)) (A^p)
  have hlin : A^p*(1/2:ℝ≥0∞) ≤ ∫⁻ x, g x ^ p ∂μ :=
    (mul_le_mul_right (h.trans (measure_mono heq)) _).trans hh
  have hpow := ENNReal.rpow_le_rpow hlin (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity), ← ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [ne_of_gt hp'], ENNReal.rpow_one] at hpow
  have hhalf : (1/2:ℝ≥0∞) ≤ (1/2:ℝ≥0∞)^(1/p) := by
    have hh := ENNReal.rpow_le_rpow_of_exponent_ge (x := (1/2:ℝ≥0∞)) (y := 1) (z := 1/p)
      (by norm_num) ((div_le_one₀ hp').mpr hp)
    simpa only [ENNReal.rpow_one] using hh
  unfold positiveStrongNorm
  rw [mul_comm]
  exact (mul_le_mul_right hhalf A).trans hpow

theorem weak_norm_half_event {μ : Measure Ω} {g : Ω→ℝ≥0∞} {a : ℝ} (ha : 0<a)
    (h : (1/2:ℝ≥0∞) ≤ μ {x | ENNReal.ofReal a≤g x}) :
    ENNReal.ofReal (a/4) ≤ positiveWeakOne μ g := by
  have hsub : {x | ENNReal.ofReal a≤g x} ⊆ {x | ENNReal.ofReal (a/2)<g x} := by
    intro x hx
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)) hx
  unfold positiveWeakOne
  apply le_iSup_of_le (a/2)
  rw [if_pos (by positivity)]
  have heq : ENNReal.ofReal (a/4) = ENNReal.ofReal (a/2)*(1/2:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_one,← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul_right (h.trans (measure_mono hsub)) _

section ActualFiltration
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

noncomputable def actualConditionalPath (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (f : Ω→H) (x : Ω) (t : ℕ) : H := μ[f | F t] x

theorem measurable_actualVariationR (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (r : ℝ) (f : Ω→H) :
    Measurable (fun x => variationR r (actualConditionalPath μ F f x)) := by
  apply measurable_variationR
  intro t
  exact (stronglyMeasurable_condExp.mono (F.le t)).measurable

theorem measurable_actualVariationLux (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {α : ℝ} (hα : 0≤α) (f : Ω→H) :
    Measurable (fun x => variationLux (orliczPsiAlpha α) (actualConditionalPath μ F f x)) := by
  apply measurable_variationLux_PsiAlpha hα
  intro t
  exact (stronglyMeasurable_condExp.mono (F.le t)).measurable

end ActualFiltration

theorem actual_gaussian_orlicz_norm_failure (α : ℝ) (hα : 0≤α) (hα1 : α<1)
    (p : ℝ) (hp : 1≤p) (K : ℝ≥0∞) (hK : K≠⊤) :
    ∃ N : ℕ, 0<N ∧
      K * eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1) <
        positiveStrongNorm p (gMeasure N 1)
          (fun x=>variationLux (orliczPsiAlpha α) (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) ∧
      K * eLpNorm (gPartial N N) 1 (gMeasure N 1) <
        positiveWeakOne (gMeasure N 1)
          (fun x=>variationLux (orliczPsiAlpha α) (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) := by
  let P := eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)
  let L := eLpNorm id 1 (gaussianReal 0 1)
  have hPfin : P≠⊤ := (memLp_id_gaussianReal' (μ:=0) (v:=1) _ ENNReal.ofReal_ne_top).eLpNorm_ne_top
  have hLfin : L≠⊤ := (memLp_id_gaussianReal' (μ:=0) (v:=1) _ ENNReal.one_ne_top).eLpNorm_ne_top
  let b := 4*((K*P+K*L).toReal+1)
  have hb : 0<b := by unfold b; positivity
  have hfin : K*P+K*L≠⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hK hPfin,ENNReal.mul_ne_top hK hLfin⟩
  have hsmall : K*P+K*L < ENNReal.ofReal (b/4) := by
    rw [show b/4 = (K*P+K*L).toReal+1 by unfold b; ring]
    apply (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    linarith
  obtain ⟨N,hN,hprob⟩ := actual_gaussian_orlicz_failure α b hα hα1 hb
  let μ := gMeasure N 1
  let A := Real.sqrt (N:ℝ)
  let g := fun x => variationLux (orliczPsiAlpha α) (actualConditionalPath μ (gFiltration N) (gPartial N N) x)
  have hA : 0<A := by unfold A; positivity
  have hS := strong_norm_half_event (measurable_actualVariationLux μ (gFiltration N) hα (gPartial N N)) p hp hprob
  have hW := weak_norm_half_event (show 0<b*A by positivity) hprob
  have haux : ENNReal.ofReal A * (K*P+K*L) < ENNReal.ofReal A * ENNReal.ofReal (b/4) :=
    (ENNReal.mul_lt_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hA)) ENNReal.ofReal_ne_top).mpr hsmall
  have haux' : ENNReal.ofReal A * ENNReal.ofReal (b/4) = ENNReal.ofReal (b*A/4) := by
    rw [← ENNReal.ofReal_mul hA.le]
    congr 1
    ring
  rw [haux'] at haux
  refine ⟨N,hN,?_,?_⟩
  · rw [gaussian_terminal_eLpNorm]
    calc K * (ENNReal.ofReal A*P) ≤ ENNReal.ofReal A*(K*P+K*L) := by rw [← mul_assoc, mul_comm K _,mul_assoc]; gcongr; exact le_self_add
      _ < ENNReal.ofReal (b*A/4) := haux
      _ ≤ (1/2:ℝ≥0∞)*ENNReal.ofReal (b*A) := by
        rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_one,← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_pos hb hA]
      _ ≤ _ := hS
  · rw [gaussian_terminal_eLpNorm]
    calc K * (ENNReal.ofReal A*L) ≤ ENNReal.ofReal A*(K*P+K*L) := by rw [← mul_assoc, mul_comm K _,mul_assoc]; gcongr; exact le_add_self
      _ < ENNReal.ofReal (b*A/4) := haux
      _ ≤ _ := hW

end R256.Actual

end
