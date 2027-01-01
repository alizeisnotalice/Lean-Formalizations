module

public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Endpoint.CommonSpatialJets
public import Gap.Recovery.ActualRecoveryForwardHeat
public import Gap.Recovery.RecoveryBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Moving Endpoint Geometry Selection
open scoped ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- A fixed dyadic amplitude window [1/4,6] intersects at most five
dyadic levels, independently of the list and amplitude. This covers
the full recovery window [c/2,2C] for c=1/2 and C=3. -/
theorem recovery_amplitude_count (I : Finset ℕ) (a : ℝ) :
    (I.filter (fun i => a/amplitudeLevel i ∈ Icc (1/4:ℝ) 6)).card ≤ 5 := by
  classical
  let S := I.filter (fun i => a/amplitudeLevel i ∈ Icc (1/4:ℝ) 6)
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj : j ∈ S := S.min'_mem hS
    have hJ := (Finset.mem_filter.mp hj).2
    have hJa : a ≤ 6 * amplitudeLevel j := (div_le_iff₀ (amplitudeLevel_pos j)).mp hJ.2
    have hsub : S ⊆ Finset.Icc j (j+4) := by
      intro i hi
      have hI := (Finset.mem_filter.mp hi).2
      have hij : j ≤ i := S.min'_le _ hi
      have hIA : (1/4:ℝ)*amplitudeLevel i ≤ a := (le_div_iff₀ (amplitudeLevel_pos i)).mp hI.1
      have hi' : i ≤ j+4 := by
        by_contra! h
        have hPower : amplitudeLevel (j+5) = 32*amplitudeLevel j := by
          unfold amplitudeLevel
          rw [pow_add]
          ring
        have hLev := amplitudeLevel_strictMono.monotone (show j+5 ≤ i by omega)
        rw [hPower] at hLev
        linarith only [hLev,hIA,hJa,amplitudeLevel_pos j]
      exact Finset.mem_Icc.mpr ⟨hij,hi'⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · change S.card ≤ 5
    rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty]
    decide

set_option maxHeartbeats 1500000 in
/-- Actual central-band log occupancy for the same common positive source.
The constant depends only on the ratio of the band endpoints. -/
theorem recovery_common_band_occupation (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hTU : 2*T ≤ Q.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    logTime T {t | x ∈ centralBand c C s Q.scale t} ≤
      ENNReal.ofReal (8*Real.log (C/c)+Real.log ((2^52:ℝ)*C/c)/48) := by
  let B := {t : ℝ | x ∈ centralBand c C s Q.scale t}
  have hm : Measurable (fun t : ℝ => Q.scale t x) :=
    Measurable.of_uncurry_right (f := Q.scale) (y := x) (Q.scale_joint_measurable hs.le)
  have hB : MeasurableSet B := by
    change MeasurableSet {t : ℝ | c*s ≤ Q.scale t x ∧ Q.scale t x ≤ C*s}
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  rw [logTime_eq_log_coordinate B hB]
  have hSet : {l : ℝ | Real.exp l ∈ B ∧ Real.exp l ≤ T} =
      {l : ℝ | Real.exp l ≤ T ∧ c*s ≤ Q.scale (Real.exp l) x ∧ Q.scale (Real.exp l) x ≤ C*s} := by
    ext l
    simp only [B,centralBand,mem_setOf_eq]
    tauto
  rw [hSet]
  exact Q.log_band_length hs hx hc hcc hTU

/-- Every actual log dyadic band has the same finite occupancy, independent
of its position in the logarithmic partition. -/
theorem recovery_common_dyadic_occupation (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T : ℝ} (hTU : 2*T ≤ Q.U) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (j : ℤ) :
    logTime T {t | x ∈ logarithmicDyadicBands (fun y => Real.log (Q.scale t y/s)) j} ≤
      ENNReal.ofReal (8*Real.log 2+Real.log ((2^52:ℝ)*2)/48) := by
  let B := {t : ℝ | x ∈ logarithmicDyadicBands (fun y => Real.log (Q.scale t y/s)) j}
  let a := (2:ℝ)^j
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hTime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hSub : ∀ᵐ t ∂logTime T, t ∈ B → x ∈ centralBand a (2*a) s Q.scale t := by
    filter_upwards [hTime] with t ht hB
    have hTU' : 2*t ≤ Q.U := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hPos := (Q.temporal hs hx ht.1 hTU').1
    have hj := (logBand_eq_dyadicBand hs hPos j).mp hB
    unfold dyadicBand at hj
    have hj' := hj.2.le
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hj'
    exact ⟨(le_div_iff₀ hs).mp hj.1,((div_le_iff₀ hs).mp hj').trans_eq (by unfold a; ring)⟩
  have hhSub : B ≤ᵐ[logTime T] {t | x ∈ centralBand a (2*a) s Q.scale t} := hSub
  apply (measure_mono_ae hhSub).trans
  have h₀ : a ≤ 2*a := by linarith only [ha]
  have h := recovery_common_band_occupation Q hs ha h₀ hTU hx
  rw [show 2*a/a=2 by field_simp [ha.ne'],
    show (2^52:ℝ)*(2*a)/a=(2^52:ℝ)*2 by field_simp [ha.ne']] at h
  exact h

/-- An integrated nonnegative cost may be paid by the same fixed physical
energy density when its row supports have bounded time occupancy and
bounded amplitude multiplicity. All list weights remain in the actual
bracket. -/
theorem recovery_weighted_occupation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (I : Finset ℕ) (m : ℕ → ℝ≥0∞) (T : ℝ)
    (a : X → ℝ) (F : ℕ → ℝ → X → ℝ≥0∞) (E : X → ℝ≥0∞) (B : ℕ → Set (ℝ × X))
    (hF : ∀ i∈I, Measurable (Function.uncurry (F i))) (hE : Measurable E)
    (hB : ∀ i∈I, MeasurableSet (B i)) {H : ℝ≥0∞}
    (hOcc : ∀ᵐ x ∂μ, ∀ i∈I, logTime T {t | (t,x) ∈ B i} ≤ H)
    (hDom : ∀ i∈I, ∀ᵐ x ∂μ, ∀ t, m i*F i t x ≤
      ((B i).indicator (fun _ => if a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 then E x else 0)) (t,x)) :
    recoveryBracket I m T (fun i t => ∫⁻ x,F i t x ∂μ) ≤
      (5:ℝ≥0∞)*H*∫⁻ x,E x ∂μ := by
  classical
  let _ : SigmaFinite (logTime T) := by unfold logTime; infer_instance
  have hSw (i : ℕ) (hi : i∈I) : m i*(∫⁻ t,∫⁻ x,F i t x ∂μ ∂logTime T) =
      ∫⁻ x, ∫⁻ t,m i*F i t x ∂logTime T ∂μ := by
    rw [lintegral_lintegral_swap (hF i hi).aemeasurable]
    have hM : Measurable (fun x => ∫⁻ t,F i t x ∂logTime T) := (hF i hi).lintegral_prod_left'
    rw [← lintegral_const_mul _ hM]
    apply lintegral_congr
    intro x
    rw [lintegral_const_mul _ (Measurable.of_uncurry_right (f := F i) (y := x) (hF i hi))]
  have hMeas (i : ℕ) (hi : i∈I) : Measurable (fun x => ∫⁻ t,m i*F i t x ∂logTime T) :=
    ((measurable_const.mul (hF i hi)) : Measurable (fun z : ℝ × X => m i*F i z.1 z.2)).lintegral_prod_left'
  unfold recoveryBracket
  rw [Finset.sum_congr rfl hSw,← lintegral_finsetSum I hMeas]
  rw [← lintegral_const_mul _ hE]
  apply lintegral_mono_ae
  filter_upwards [hOcc,I.eventually_all.mpr hDom] with x hx hD
  let S := I.filter (fun i => a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6)
  have hOne (i : ℕ) (hi : i∈I) : (∫⁻ t,m i*F i t x ∂logTime T) ≤
      if i∈S then H*E x else 0 := by
    by_cases h : a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6
    · have hS : i∈S := Finset.mem_filter.mpr ⟨hi,h⟩
      rw [if_pos hS]
      have hSlice : MeasurableSet {t | (t,x)∈B i} := (hB i hi).preimage (measurable_id.prodMk measurable_const)
      have hLe (t : ℝ) : m i*F i t x ≤ {t | (t,x)∈B i}.indicator (fun _ => E x) t := by
        have q := hD i hi t
        rw [if_pos h] at q
        by_cases ht : (t,x)∈B i
        · rw [indicator_of_mem (show t ∈ {t | (t,x)∈B i} from ht)]
          rwa [indicator_of_mem ht] at q
        · rw [indicator_of_notMem (show t ∉ {t | (t,x)∈B i} from ht)]
          rwa [indicator_of_notMem ht] at q
      refine (lintegral_mono hLe).trans ?_
      rw [lintegral_indicator_const hSlice]
      exact (mul_le_mul_of_nonneg_left (hx i hi) bot_le).trans_eq (mul_comm _ _)
    · have hS : i∉S := fun h' => h (Finset.mem_filter.mp h').2
      rw [if_neg hS]
      have hLe (t : ℝ) : m i*F i t x ≤ 0 := by
        have q := hD i hi t
        rw [if_neg h] at q
        by_cases ht : (t,x)∈B i
        · rwa [indicator_of_mem ht] at q
        · rwa [indicator_of_notMem ht] at q
      exact (lintegral_mono (g := fun _ => 0) hLe).trans_eq lintegral_zero
  refine (Finset.sum_le_sum hOne).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hSI : I.filter (fun i => i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hi=>⟨Finset.filter_subset _ _ hi,hi⟩⟩
  rw [hSI]
  have hCard : (S.card:ℝ≥0∞) ≤ 5 := by exact_mod_cast recovery_amplitude_count I (a x)
  exact (mul_le_mul' hCard (le_rfl : H*E x ≤ H*E x)).trans_eq (by ac_rfl)

end YauGap.Recovery
