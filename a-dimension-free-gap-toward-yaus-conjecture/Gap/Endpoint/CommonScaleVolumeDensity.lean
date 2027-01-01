module

public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonSpatialJets
public import Gap.Moving.BandHeatPair
public import Gap.Moving.AuxiliaryQuarticMass

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Heat
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem stressHeatApply_eq_measureHeat_of_density {τ : Measure (Amb n)}
    {W : Amb n → ℝ} (hW : AEStronglyMeasurable W τ) (hWp : ∀ᵐ y ∂τ, 0 ≤ W y)
    (l : ℝ) (x : Amb n) :
    stressHeatApply τ W l x = measureHeat (τ.withDensity (fun y => ENNReal.ofReal (W y))) l x := by
  unfold stressHeatApply measureHeat
  rw [integral_withDensity_eq_integral_toReal_smul₀ hW.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hWp] with y hy
  simp only [ENNReal.toReal_ofReal hy,smul_eq_mul,mul_comm]

theorem CommonPhysicalSources.correction_integral_bound (Q : CommonPhysicalSources hn p h s ι)
    {l : ℝ} (hl : l ∈ Ioc 0 Q.U) :
    let C := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
      (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
    Integrable (Q.correction l) (weighted ρ) ∧
      (∀ᵐ y ∂weighted ρ, 0 ≤ Q.correction l y) ∧
      (∫ y, Q.correction l y ∂weighted ρ) ≤ C*l^4 := by
  let τ := weighted ρ
  let g i := weightedH2Value p (Q.component i).q
  let R i := auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (Q.component i).ε) l p
    ((Q.component i).auxiliary l)
  have hp (i : ι) (hi : i ∈ Q.indices) :
      Integrable (R i) τ ∧ (∫ y, R i y ∂τ) ≤
        commonAuxiliaryCorrectionCoeff (Q.component i).ε*l^4*(Q.component i).M^2*‖g i‖^2 := by
    let O := Q.component i
    have hU := hl.2.trans (Q.within_times i hi)
    have hgBound : ∀ᵐ y ∂τ, |g i y| ≤ O.M := by
      filter_upwards [commonObstacle_absolute_bounds O,Lp.coeFn_abs (g i)] with y hy he
      exact he ▸ hy
    exact auxiliary_quartic_mass hn p h (pow_pos O.ε_pos 2)
      (by unfold commonAuxiliaryCorrectionCoeff; positivity)
      O.M_nonneg hl.1 (by linarith only [hU, sq_nonneg O.ε]) (g i) hgBound le_rfl
  have hi (i : ι) (hi : i ∈ Q.indices) : Integrable (fun y => Q.c i*R i y) τ :=
    (hp i hi).1.const_mul _
  refine ⟨integrable_finsetSum _ hi,?_ ,?_⟩
  · refine Eventually.of_forall fun y => Finset.sum_nonneg fun i hi₀ => mul_nonneg (Q.positive i hi₀).le ?_
    refine mul_nonneg (mul_nonneg ?_ (pow_nonneg hl.1.le _)) (obstacleWeight_nonneg _ _ _)
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  · change (∫ y, ∑ i ∈ Q.indices, Q.c i*R i y ∂τ) ≤ _
    rw [integral_finsetSum _ hi]
    simp_rw [integral_const_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi₀
    exact (mul_le_mul_of_nonneg_left (hp i hi₀).2 (Q.positive i hi₀).le).trans_eq (by dsimp only [g]; ring)

/-- A common raw heat density paired against a round band has its
fixed-weight contribution given by the reversed heat transition.
The positive evolving correction is controlled by its trace mass. -/
theorem CommonPhysicalSources.density_round_band_integral (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {l : ℝ} (hl : l ∈ Ioc 0 Q.U) {S : Set (Amb n)} (hS : MeasurableSet S) :
    let C := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
      (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
    (∫ x in S, Q.density l x ∂round n) ≤
      (∫ y, ((roundTransition n l y) S).toReal ∂Q.law)+C*l^4 := by
  let τ := weighted ρ
  let ν := τ.withDensity (fun z => ENNReal.ofReal (Q.correction l z))
  let μ := (round n).restrict S
  have hτ := h.2.2.1.2.1
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (round_support n)
  have hLaw : ∀ᵐ y ∂Q.law, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le hτ
  obtain ⟨hi,hPos,hMass⟩ := Q.correction_integral_bound hl
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let B := ENNReal.ofReal ((∑ i ∈ Q.indices, Q.c i*(Q.component i).M^4)*p.upper)
  let _ : IsFiniteMeasure (B • round n) := ⟨by
    rw [smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure Q.law := isFiniteMeasure_of_le _ (Q.law_bound hs.le)
  have hνM : ν univ = ENNReal.ofReal (∫ y, Q.correction l y ∂τ) := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi hPos]
  let _ : IsFiniteMeasure ν := ⟨by rw [hνM]; exact ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le hτ
  have hW := Q.weight_bounded hs.le
  have hEq (x : Amb n) : Q.density l x = measureHeat (Q.law+ν) l x := by
    rw [Q.density_eq_stressHeat hs.le hl,stressHeatApply_eq_measureHeat_of_density
      (hW.2.1.add hi.aestronglyMeasurable) (hPos.mono fun y hy => add_nonneg (hW.1 y) hy)]
    change measureHeat (τ.withDensity (fun y => ENNReal.ofReal (Q.weight y+Q.correction l y))) l x = _
    congr 1
    rw [show Q.law+ν = τ.withDensity ((fun y => ENNReal.ofReal (Q.weight y))+
      (fun y => ENNReal.ofReal (Q.correction l y))) by
      unfold CommonPhysicalSources.law ν
      rw [withDensity_add_right₀ _ hi.aemeasurable.ennreal_ofReal]]
    apply withDensity_congr_ae
    filter_upwards [hPos] with y hy
    exact ENNReal.ofReal_add (hW.1 y) hy
  have hTest {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
      measureHeat μ l y = ((roundTransition n l y) S).toReal := (roundTransition_real_apply hn hl.1 hy hS).symm
  let σ := Q.law+ν
  have hLawAdd : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := by
    change ∀ᵐ y ∂(Q.law + ν), ‖y‖ = Real.sqrt n
    exact ae_add_measure_iff.mpr ⟨hLaw,hν⟩
  calc
    _ = ∫ x, measureHeat (Q.law+ν) l x ∂μ := integral_congr_ae (Eventually.of_forall hEq)
    _ = ∫ y, measureHeat μ l y ∂(Q.law+ν) := integral_measureHeat_swap hn hμ hLawAdd hl.1
    _ = (∫ y, measureHeat μ l y ∂Q.law)+(∫ y, measureHeat μ l y ∂ν) := by
      have he : measureHeat μ l = weightedHeatDensity (kernel n) μ (fun _ => 1) l := by
        funext z
        simp [measureHeat,weightedHeatDensity]
      have hC := (weightedHeatDensity_smooth hn hμ hl.1 (contDiff_const (c := (1:ℝ)))).continuous
      have hh {θ : Measure (Amb n)} [IsFiniteMeasure θ] (hw : ∀ᵐ y ∂θ, ‖y‖ = Real.sqrt n) :
          Integrable (measureHeat μ l) θ := by
        have hw' : ∀ᵐ y ∂θ, y ∈ Metric.sphere (0:Amb n) (Real.sqrt n) :=
          hw.mono (fun _ hy => by simpa only [Metric.mem_sphere,dist_zero_right] using hy)
        rw [he,← Measure.restrict_eq_self_of_ae_mem hw']
        exact hC.continuousOn.integrableOn_compact (isCompact_sphere _ _)
      exact integral_add_measure (hh hLaw) (hh hν)
    _ ≤ _ := by
      have hVal : (∫ y, measureHeat μ l y ∂Q.law) = ∫ y, ((roundTransition n l y) S).toReal ∂Q.law :=
        integral_congr_ae (hLaw.mono fun _ hy => hTest hy)
      have hN : ∫ y, measureHeat μ l y ∂ν ≤ (ν univ).toReal := by
        have hOne := integral_measureHeat_le_of_density hn hμ hν hl.1
          (K := 1) (hν.mono fun y hy => by
            let _ : IsProbabilityMeasure (roundTransition n l y) := roundTransition_probability hn hl.1 hy
            rw [hTest hy,← ENNReal.toReal_one]
            exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
        rw [integral_measureHeat_swap hn hμ hν hl.1] at hOne
        simpa only [one_mul] using hOne
      rw [hVal]
      apply add_le_add le_rfl (hN.trans ?_)
      rw [hνM,ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)]
      exact hMass

end YauGap.Endpoint
