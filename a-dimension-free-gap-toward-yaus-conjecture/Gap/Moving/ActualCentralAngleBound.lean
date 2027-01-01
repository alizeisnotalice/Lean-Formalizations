module
public import Gap.Moving.ActualW3GradientBudget
public import Gap.Moving.ActualAngleComparison

@[expose] public noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving
open YauGap.Comparison YauGap.Transfer

/-- Restrict the true receiving charge to the central band. Each
nonnegative original angle is bounded by its cutoff-profile version. -/
theorem actual_central_angle_bound {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair₀ : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair₀ s ε b M (c/768) (768*C) T)
    (hW : Charge W) {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    (hF : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∈ centralBand c C s B.scale t → F t x = 1) :
    let G t := (centralBand c C s B.scale t).indicator W
    let I (H : Amb n → ℝ) l := RoundNormal.angularI n hn ρ A l (H ∘ radial n) (W ∘ radial n)
    let J (H : Amb n → ℝ) l := RoundNormal.angularIHat n hn ρ A l (H ∘ radial n) (W ∘ radial n)
    Comparison.average T (fun p => ENNReal.ofReal (I (G (Real.exp p.1)) (p.2*Real.exp p.1))) ≤
      Comparison.average T (fun p => ENNReal.ofReal (I (W*F (Real.exp p.1)) (p.2*Real.exp p.1))) ∧
    Comparison.average T (fun p => ENNReal.ofReal (J (G (Real.exp p.1)) (p.2*Real.exp p.1))) ≤
      Comparison.average T (fun p => ENNReal.ofReal (J (W*F (Real.exp p.1)) (p.2*Real.exp p.1))) := by
  intro G I J
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hMark (t : ℝ) (ht₀ : t ∈ Ioc 0 T) : MeasurableSet (centralBand c C s B.scale t) := by
    obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    have hv : Measurable (B.scale t) :=
      (actual_spatial_moving_scale hn B.p pair₀ B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu ht₀.1
        (by linarith only [(B.small ht₀).1,ht₀.1]) (mem_sphere_zero_iff_norm.mp hx₀)).2.2.1.continuous.measurable
    exact (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  have hG (t : ℝ) (ht₀ : t ∈ Ioc 0 T) : Charge (G t) := by
    obtain ⟨D,hD⟩ := hW.bdd
    refine ⟨hW.meas.indicator (hMark t ht₀),⟨max 0 D,?_⟩,?_⟩
    · intro x hx
      by_cases hh : x ∈ centralBand c C s B.scale t
      · unfold G; rw [indicator_of_mem hh]; exact (hD _ hx).trans (le_max_right _ _)
      · unfold G; rw [indicator_of_notMem hh,abs_zero]; exact le_max_left _ _
    · intro x hx
      by_cases hh : x ∈ centralBand c C s B.scale t
      · unfold G; rw [indicator_of_mem hh]; exact hW.pos _ hx
      · unfold G; rw [indicator_of_notMem hh]
  have hMono (t l : ℝ) (ht₀ : t ∈ Ioc 0 T) (L : Test n) :
      Comparison.pair hn l (ρ*(G t)) (ρ*W) L ≤ Comparison.pair hn l (ρ*(W*F t)) (ρ*W) L := by
    unfold Comparison.pair
    apply lintegral_mono_ae
    filter_upwards [round_support n] with x hx
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (pair₀.2.2.2 _ hx).1.le
    change G t x ≤ W x*F t x
    by_cases hh : x ∈ centralBand c C s B.scale t
    · unfold G
      rw [indicator_of_mem hh,hF _ ht₀ x hx hh,mul_one]
    · unfold G
      rw [indicator_of_notMem hh]
      exact mul_nonneg (hW.pos _ hx) ((m.bd _ ht₀).pos _ hx)
  constructor
  · unfold Comparison.average
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    unfold movingPareto
    apply lintegral_mono
    intro z
    apply mul_le_mul_right
    change ENNReal.ofReal (I (G (Real.exp w)) (z*Real.exp w)) ≤
      ENNReal.ofReal (I (W*F (Real.exp w)) (z*Real.exp w))
    unfold I
    rw [← (actual_pair hn B.p pair₀ _ (hG _ (ht w hw)) hW).1,
      ← (actual_pair hn B.p pair₀ _ (hW.mul (m.bd _ (ht w hw)).charge) hW).1]
    exact hMono _ _ (ht w hw) _
  · unfold Comparison.average
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    unfold movingPareto
    apply lintegral_mono
    intro z
    apply mul_le_mul_right
    change ENNReal.ofReal (J (G (Real.exp w)) (z*Real.exp w)) ≤
      ENNReal.ofReal (J (W*F (Real.exp w)) (z*Real.exp w))
    unfold J
    rw [← (actual_pair hn B.p pair₀ _ (hG _ (ht w hw)) hW).2,
      ← (actual_pair hn B.p pair₀ _ (hW.mul (m.bd _ (ht w hw)).charge) hW).2]
    exact hMono _ _ (ht w hw) _

end YauGap.Moving
