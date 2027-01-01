module
public import Gap.Recovery.ActualPhaseEnergyLaw
public import Gap.Recovery.ActualPhaseP25First
public import Gap.Recovery.ActualPhaseSupportMeasure

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

def phaseOriginalSupport (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (a : ℝ) (i : ℕ) (t : ℝ) : Set (Amb (I k).dim) := {x|a<P.phaseWeight i t x}

def phaseOriginalSupportEnergy (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (a : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x in phaseOriginalSupport P a i t,
    (I k).ρ x*⟪(I k).A x (gradS ((amplitudeLevel i)⁻¹ • r.a k) x),
      gradS ((amplitudeLevel i)⁻¹ • r.a k) x⟫_ℝ ∂round (I k).dim

theorem phaseOriginalSupport_measurable (a : ℝ) (i : ℕ) (t : ℝ) :
    MeasurableSet (phaseOriginalSupport P a i t) :=
  measurableSet_lt measurable_const ((activationWeight_smooth K).continuous.measurable.comp
    ((P.ctx_measurable i).comp (measurable_const.prodMk measurable_id)))

theorem phaseOriginalSupportEnergy_nonneg (a : ℝ) (i : ℕ) (t : ℝ) :
    0≤phaseOriginalSupportEnergy P a i t := by
  apply integral_nonneg_of_ae
  exact (ae_restrict_of_ae ((round_support (I k).dim).mono fun x hx=>
    mul_nonneg ((I k).pair.2.2.2 x hx).1.le (((I k).pair.2.2.2 x hx).2.1.2.2.1 _)))

theorem phaseOriginalSupportEnergy_ofReal_measurable (a : ℝ) (i : ℕ) :
    Measurable (fun t=>ENNReal.ofReal (phaseOriginalSupportEnergy P a i t)) := by
  let d := gradS (fun x=>(amplitudeLevel i)⁻¹ • r.a k x)
  let G x := (I k).ρ x*⟪(I k).A x (d x),d x⟫_ℝ
  have hd : Continuous d := (contDiff_gradS ((r.smooth k).2.1.const_smul (amplitudeLevel i)⁻¹)).continuous
  have hG : Continuous G := (I k).pair.1.continuous.mul
    (((I k).pair.2.1.continuous.clm_apply hd).inner hd)
  let R : Set (ℝ×Amb (I k).dim) := {z|a<P.phaseWeight i z.1 z.2}
  have hR : MeasurableSet R := measurableSet_lt measurable_const
    ((activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i))
  have h0 : ∀ᵐ x ∂round (I k).dim,0≤G x := (round_support (I k).dim).mono fun x hx=>
    mul_nonneg ((I k).pair.2.2.2 x hx).1.le (((I k).pair.2.2.2 x hx).2.1.2.2.1 _)
  exact phase_moving_set_integral_measurable hG.measurable (round_integrable_of_continuous hG) h0 hR

/-- The actual original supported derivative energy is bounded as a
single amplitude-square bracket, by the exact physical w overlap.
There is no dependence on the regularization δ. -/
theorem actual_phase_support_energy_budget {δ C : ℝ} {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ) {a : ℝ} (ha : 0<a)
    (hNorm : (graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4) :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>ENNReal.ofReal (phaseOriginalSupportEnergy P a i t))≤
        ENNReal.ofReal (4*(phaseExteriorOverlapBound/a)) := by
  let τ := weighted (I k).ρ
  let ν := dyadicLogTime P.indices T
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let w (z : PhaseProduct (I k).dim) := P.phaseWeight z.2.1 z.2.2 z.1
  have hw : Measurable w := phaseProduct_of_rows_measurable _ (fun i=>
    (activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i))
  let Q : Set (PhaseProduct (I k).dim) := {z|a<w z}
  have hQ : MeasurableSet Q := measurableSet_lt measurable_const hw
  let H := phaseExteriorOverlapBound/a
  have hH : 0≤H := by unfold H phaseExteriorOverlapBound; positivity
  have hOver : ∀ᵐ x ∂τ,ν {z|(x,z)∈Q}≤ENNReal.ofReal H := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    apply dyadic_threshold_overlap _ P.indices T w hw ha (by unfold phaseExteriorOverlapBound;positivity)
    filter_upwards [S.second.overlap] with x hx
    refine (Finset.sum_le_sum (fun i hi=>lintegral_mono fun t=>ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right ((S.second.fields i hi).2.2.2.2.1 (t,x)).1))).trans (hx.trans ?_)
    unfold phaseExteriorOverlapBound
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  let g x := ⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ
  have hg : Continuous g := ((I k).pair.2.1.continuous.clm_apply
    (contDiff_gradS (r.smooth k).2.1).continuous).inner (contDiff_gradS (r.smooth k).2.1).continuous
  have hg₀ : ∀ᵐ x ∂τ,0≤g x := (I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
  let v := Q.indicator (fun _=>(1:ℝ))
  have hv : Measurable v := measurable_const.indicator hQ
  have hvB : ∀ᵐ z ∂τ.prod ν,0≤v z ∧ v z≤1 := ae_of_all _ fun z=>by
    by_cases hz:z∈Q <;> simp [v,hz]
  obtain ⟨hInt,hBound⟩ := overlap_stationary_density_cost τ ν Q hQ hH hOver g hg.measurable
    ((I k).pair.2.2.1.integrable hg) hg₀ v hv zero_le_one hvB
    (ae_of_all _ fun z hz=>Set.indicator_of_notMem hz _)
  have hE : energy τ (I k).A (r.a k)≤4 := by
    have h := hNorm
    let b := smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩
    change (graphClipNorm (p k) (I k).pair (r.s k) b)^2≤4 at h
    rw [graphClipNorm_square (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair (r.scale_pos k).le] at h
    have he : physicalGraphEnergy (p k) (I k).pair b=energy τ (I k).A (r.a k) :=
      smooth_graph_energy (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair ⟨r.a k,(r.smooth k).2.1⟩
    rw [he] at h
    linarith only [h,sq_nonneg ‖weightedH2Value (p k) b‖,mul_nonneg (r.scale_pos k).le (sq_nonneg ‖roundH2Gradient b‖)]
  have hEg : (∫ x,g x ∂τ)=energy τ (I k).A (r.a k) := intrinsic_grad (I k).pair (r.a k) (r.a k)
  rw [one_mul,hEg] at hBound
  have hCost : (∫⁻ z,ENNReal.ofReal (g z.1*v z) ∂τ.prod ν)≤ENNReal.ofReal (4*H) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt]
    · exact ENNReal.ofReal_le_ofReal (hBound.trans ((mul_le_mul_of_nonneg_left hE hH).trans_eq (mul_comm H 4)))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg₀,hvB] with z hz hz'
      exact mul_nonneg hz hz'.1
  let F (z : PhaseProduct (I k).dim) := ENNReal.ofReal (g z.1*v z)
  have hFm : Measurable F := ((hg.measurable.comp measurable_fst).mul hv).ennreal_ofReal
  change (∫⁻ z,F z ∂τ.prod ν)≤_ at hCost
  rw [lintegral_prod_symm _ hFm.aemeasurable,lintegral_dyadic_logTime P.indices T _ hFm.lintegral_prod_left'] at hCost
  refine le_trans ?_ hCost
  unfold recoveryBracket
  apply Finset.sum_le_sum
  intro i hi
  let aM := amplitudeLevel i
  have hm : 0<aM := amplitudeLevel_pos i
  have hWeight : P.list.weight i=ENNReal.ofReal (aM^2) := by
    change ENNReal.ofReal aM^2=_
    rw [ENNReal.ofReal_pow hm.le]
  rw [hWeight,← lintegral_const_mul'' _]
  · apply lintegral_mono
    intro t
    let R := phaseOriginalSupport P a i t
    have hR : MeasurableSet R := phaseOriginalSupport_measurable (P:=P) a i t
    let g' x := ⟪(I k).A x (gradS (aM⁻¹ • r.a k) x),gradS (aM⁻¹ • r.a k) x⟫_ℝ
    have hgc : Continuous g' := ((I k).pair.2.1.continuous.clm_apply
      (contDiff_gradS ((r.smooth k).2.1.const_smul aM⁻¹)).continuous).inner
        (contDiff_gradS ((r.smooth k).2.1.const_smul aM⁻¹)).continuous
    have hi' : Integrable (R.indicator g') τ := ((I k).pair.2.2.1.integrable hgc).indicator hR
    have hi₀ : ∀ᵐ x ∂τ,0≤R.indicator g' x := (I k).pair.2.2.1.2.2.2.1.mono fun x hx=>by
      by_cases hxR:x∈R
      · rw [Set.indicator_of_mem hxR];exact hx.2.2.1 _
      · simp [hxR]
    have hEq : phaseOriginalSupportEnergy P a i t=∫ x,R.indicator g' x ∂τ := by
      change (∫ x in R,(I k).ρ x*g' x ∂round (I k).dim)=_
      rw [weighted_integral_eq_mul (I k).pair,← integral_indicator hR]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change R.indicator (fun x=>(I k).ρ x*g' x) x=(I k).ρ x*R.indicator g' x
        by_cases hxR:x∈R <;> simp [hxR]
    change ENNReal.ofReal (aM^2)*ENNReal.ofReal (phaseOriginalSupportEnergy P a i t)≤_
    rw [hEq,ofReal_integral_eq_lintegral_ofReal hi' hi₀,← lintegral_const_mul'' _]
    · apply le_of_eq
      apply lintegral_congr
      intro x
      by_cases hxR:x∈R
      · rw [Set.indicator_of_mem hxR,← ENNReal.ofReal_mul (sq_nonneg _)]
        unfold F v
        rw [Set.indicator_of_mem (show (x,i,t)∈Q from hxR),mul_one]
        congr 1
        unfold g g'
        rw [gradS_const_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
        field_simp [hm.ne']
      · rw [Set.indicator_of_notMem hxR,ENNReal.ofReal_zero,mul_zero]
        unfold F v
        rw [Set.indicator_of_notMem (show (x,i,t)∉Q from hxR),mul_zero,ENNReal.ofReal_zero]
    · exact (hgc.measurable.indicator hR).ennreal_ofReal.aemeasurable
  · exact (phaseOriginalSupportEnergy_ofReal_measurable (P:=P) a i).aemeasurable

end YauGap.Recovery
