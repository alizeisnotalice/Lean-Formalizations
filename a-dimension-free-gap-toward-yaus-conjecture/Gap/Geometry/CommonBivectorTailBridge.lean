module

public import Gap.Geometry.CommonAngleTail
public import Gap.Moving.ActualBivectorTailBridge

@[expose] public noncomputable section

open MeasureTheory Set Filter Function YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ENNReal

namespace YauGap.Geometry

set_option maxHeartbeats 2500000 in
/-- The whole bivector angle is the kept angle plus the upper heat tail.
Both quantities are compared on the exact original positive law. -/
theorem common_bivector_tail_bridge {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s c C T : ℝ} {ι : Type*} {p : RoundDensityBounds ρ}
    (X : CommonPhysicalSources hn p pair s ι) (B : Transport.Range X c C T) (hT₁ : T ≤ 1)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law)
    {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T 1 F)
    {P : ℝ} (hP : 0 ≤ P) (hMass : ((raw (ρ*W)) univ).toReal ≤ P) :
    let I t l := RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)
    let g w := ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)),movingHeatTimeDensity (Real.exp w) l*
      I (Real.exp w) l
    let V := Comparison.average T (fun p => ENNReal.ofReal (I (Real.exp p.1) (p.2*Real.exp p.1)))
    let U := ENNReal.ofReal (∫ w in Iic (Real.log T),g w)
    let K := 2*(24*C*Real.exp 1935000)*s*P*(T^7/7)
    IntegrableOn g (Iic (Real.log T)) → U ≤ V ∧ V ≤ U+ENNReal.ofReal K := by
  intro I g V U K hg
  obtain ⟨_,J,_,hJ,hJE⟩ := common_angle_pair_borel X hW m
  let μ := volume.restrict (Iic (Real.log T))
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hKept (w : ℝ) (hw : w ≤ Real.log T) :
      ENNReal.ofReal (g w) =
        ∫⁻ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)),
          ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l)*J (Real.exp w,l) := by
    let t := Real.exp w
    let L := cutoffTime t
    let Q := 24*C*Real.exp 1935000*(s/t)*P
    have hQ : 0 ≤ Q := by have := B.hc.trans_le B.hcc; have := B.hs; have := (ht w hw).1; positivity
    have hQ' (l : ℝ) (hl : l ∈ Ioc t L) : I t l ∈ Icc (0:ℝ) Q := by
      have hB := (common_long_angular_tail X B (ht w hw) hl.1.le hW hW hLaw (m.mask _ (ht w hw))).2
      have h₁ := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 1*(24*C*Real.exp 1935000*(s/t)) by
        have := B.hc.trans_le B.hcc; have := B.hs; have := (ht w hw).1; positivity)
      exact ⟨hB.1,hB.2.trans (by simpa only [one_mul,Q] using h₁)⟩
    have hM : Measurable (fun l => (J (t,l)).toReal) :=
      (hJ.comp (measurable_const.prodMk measurable_id)).ennreal_toReal
    have he (l : ℝ) (hl : l ∈ Ioc t L) : (J (t,l)).toReal = I t l := by
      rw [(hJE _ (ht w hw) l).2,ENNReal.toReal_ofReal (hQ' l hl).1]
    have hD : ∀ l ∈ Ioc t L, movingHeatTimeDensity t l ∈ Icc (0:ℝ) (96/t) := by
      intro l hl
      have ht₀ := (ht w hw).1
      have hl₀ := ht₀.trans hl.1
      unfold movingHeatTimeDensity
      refine ⟨by positivity,?_⟩
      rw [div_le_div_iff₀ (pow_pos hl₀ _) ht₀,mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le hl.1.le _) (by norm_num)
    have hP₀ : Measurable (movingHeatTimeDensity t) := by unfold movingHeatTimeDensity; fun_prop
    let f l := movingHeatTimeDensity t l*I t l
    have hi : IntegrableOn f (Ioc t L) := by
      let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc t L)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound ?_ (96/t*Q) ?_
      · exact ((hP₀.mul hM).aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_Ioc).mono fun l hl =>
            congrArg (movingHeatTimeDensity t l * ·) (he l hl)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
        change ‖movingHeatTimeDensity t l*I t l‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (hD l hl).1 (hQ' l hl).1)]
        exact mul_le_mul (hD l hl).2 (hQ' l hl).2 (hQ' l hl).1 (by have := (ht w hw).1; positivity)
    change ENNReal.ofReal (∫ l in Ioc t L,f l) = _
    rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioc).mono fun l hl =>
      mul_nonneg (hD l hl).1 (hQ' l hl).1)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    change ENNReal.ofReal (movingHeatTimeDensity t l*I t l) = ENNReal.ofReal (movingHeatTimeDensity t l)*J (t,l)
    rw [(hJE _ (ht w hw) l).2,ENNReal.ofReal_mul (hD l hl).1]
  let R (w : ℝ) := ∫⁻ l in Ioi (cutoffTime (Real.exp w)),
    ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l)*J (Real.exp w,l)
  have hR : Measurable R := by
    let A₁ := {z : ℝ × ℝ | cutoffTime (Real.exp z.1) < z.2}
    have hA₁ : MeasurableSet A₁ := measurableSet_lt
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 11/12)).measurable.comp
        (Real.measurable_exp.comp measurable_fst)) measurable_snd
    have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (movingHeatTimeDensity (Real.exp z.1) z.2)) := by
      unfold movingHeatTimeDensity
      fun_prop
    have hk := hm.mul (hJ.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd))
    have h := (hk.indicator hA₁).lintegral_prod_right' (ν := volume)
    convert h using 1
    funext w
    unfold R
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro l
    by_cases hl : cutoffTime (Real.exp w) < l
    · rw [indicator_of_mem (show l ∈ Ioi (cutoffTime (Real.exp w)) from hl),
        indicator_of_mem (show (w,l) ∈ A₁ from hl)]
      rfl
    · rw [indicator_of_notMem (show l ∉ Ioi (cutoffTime (Real.exp w)) from hl),
        indicator_of_notMem (show (w,l) ∉ A₁ from hl)]
  have he (w : ℝ) (hw : w ≤ Real.log T) :
      movingPareto (fun z => ENNReal.ofReal (I (Real.exp w) (z*Real.exp w))) =
        ENNReal.ofReal (g w)+R w := by
    let t := Real.exp w
    let L := cutoffTime t
    have hL := cutoffTime_ge (ht w hw).1 ((ht w hw).2.trans hT₁)
    have hJ₀ : Measurable (fun l => J (t,l)) := hJ.comp (measurable_const.prodMk measurable_id)
    have hEq : (fun z => ENNReal.ofReal (I t (z*t))) = fun z => J (t,z*t) :=
      funext fun z => ((hJE _ (ht w hw) (z*t)).2).symm
    have hSet : Ioi t = Ioc t L ∪ Ioi L := by
      ext l
      constructor
      · intro hh
        by_cases hl : l ≤ L
        · exact Or.inl ⟨hh,hl⟩
        · exact Or.inr (lt_of_not_ge hl)
      · rintro (hl|hl)
        · exact hl.1
        · exact hL.trans_lt hl
    change movingPareto (fun z => ENNReal.ofReal (I t (z*t))) = _
    rw [hEq,movingPareto_physical_time (ht w hw).1 hJ₀,hSet]
    have hDisj : Disjoint (Ioc t L) (Ioi L) :=
      disjoint_left.mpr fun z (ha : z ∈ Ioc t L) (hb : z ∈ Ioi L) => not_lt_of_ge ha.2 hb
    rw [lintegral_union measurableSet_Ioi hDisj]
    rw [hKept w hw]
  have hG₀ : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    have ht₀ := ht w hw
    have hI := (common_long_angular_tail X B ht₀ hl.1.le hW hW hLaw (m.mask _ ht₀)).2.1
    change 0 ≤ movingHeatTimeDensity (Real.exp w) l*I (Real.exp w) l
    exact mul_nonneg (by unfold movingHeatTimeDensity; have := ht₀.1.trans hl.1; positivity) hI
  have hEqV : V = U+∫⁻ w,R w ∂μ := by
    unfold V U Comparison.average
    rw [ofReal_integral_eq_lintegral_ofReal hg hG₀,← lintegral_add_right _ hR]
    exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono he)
  have hTail := common_angular_tail_log_budget X B hT₁ zero_le_one hP hW hLaw m
    (H := fun _ => W) (fun _ _ => hW) (fun _ _ => hMass)
  have hT : (∫⁻ w,R w ∂μ) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ (hTail.trans_eq (by unfold K; simp only [mul_one]))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    let t := Real.exp w
    have ht₀ := ht w hw
    have hL := cutoffTime_ge ht₀.1 (ht₀.2.trans hT₁)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl₀ : 0 < l := ht₀.1.trans_le (hL.trans hl.le)
    have hn₀ : 0 ≤ movingHeatTimeDensity t l := by unfold movingHeatTimeDensity; positivity
    have hp := (common_long_angular_tail X B ht₀ (hL.trans hl.le) hW hW hLaw (m.mask _ ht₀)).1.1
    change ENNReal.ofReal (movingHeatTimeDensity t l)*J (t,l) ≤ _
    rw [(hJE _ ht₀ l).2,← ENNReal.ofReal_mul hn₀]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hn₀
    exact le_add_of_nonneg_left hp
  rw [hEqV]
  exact ⟨le_self_add,add_le_add le_rfl hT⟩

end YauGap.Geometry
