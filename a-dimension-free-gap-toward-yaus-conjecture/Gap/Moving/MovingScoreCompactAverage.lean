module

public import Gap.Moving.ActualBandHeatMoments
public import Gap.Moving.WeakScoreUniformBound

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct InnerProductSpace
open scoped TensorProduct InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Recovery

/-- Positive-time averaging preserves a fixed norm bound up to the
explicit density cap on a compact interval away from heat time zero. -/
theorem moving_compact_average_norm_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {F : ℝ → V} {a t B : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ 1) (hB : 0 ≤ B)
    (hF : ContinuousOn F (Icc a 1)) (hFB : ∀ l ∈ Icc a 1, ‖F l‖ ≤ B) :
    ‖∫ l in Ioc t (cutoffTime t), movingHeatTimeDensity t l • F l‖ ≤ (96/a^97)*B := by
  let I := Ioc t (cutoffTime t)
  let G := fun l => movingHeatTimeDensity t l • F l
  let K := (96/a^97)*B
  let μ := volume.restrict I
  have hK : 0 ≤ K := by unfold K; positivity
  have ht₀ := ha.trans_le hat
  have hL : cutoffTime t ≤ 1 := by
    rw [cutoffTime]
    exact (Real.rpow_le_rpow ht₀.le ht (by norm_num)).trans_eq (Real.one_rpow _)
  have hS : I ⊆ Icc a 1 := fun _ hl => ⟨hat.trans hl.1.le,hl.2.trans hL⟩
  have hG : ContinuousOn G I := by
    have hd : ContinuousOn (movingHeatTimeDensity t) I := by
      unfold movingHeatTimeDensity
      exact continuousOn_const.div (continuous_id.pow 97).continuousOn
        (fun l hl => pow_ne_zero _ (ht₀.trans hl.1).ne')
    exact hd.smul (hF.mono hS)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact measure_Ioc_lt_top⟩
  have hb : ∀ᵐ l ∂μ, ‖G l‖ ≤ K := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioc] with l hl
    have hA := (hS hl).1
    have hl₀ := ha.trans_le hA
    have hP : movingHeatTimeDensity t l ≤ 96/a^97 := by
      unfold movingHeatTimeDensity
      have hNum : 96*t^96 ≤ 96 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ ht₀.le ht)
      exact (div_le_div_of_nonneg_right hNum (pow_nonneg hl₀.le _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos ha _) (pow_le_pow_left₀ ha.le hA _))
    have hPos : 0 ≤ movingHeatTimeDensity t l := by unfold movingHeatTimeDensity; positivity
    rw [show G l = movingHeatTimeDensity t l • F l from rfl,norm_smul,Real.norm_of_nonneg hPos]
    exact mul_le_mul hP (hFB _ (hS hl)) (norm_nonneg _) (by positivity)
  have hi := Integrable.of_bound (hG.aestronglyMeasurable measurableSet_Ioc) K hb
  have hNorm := (norm_integral_le_integral_norm (μ := μ) G).trans
    (integral_mono_ae hi.norm (integrable_const K) hb)
  have hMass : μ.real univ ≤ 1 := by
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (cutoffTime_ge ht₀ ht))]
    linarith only [hL,ht₀]
  change ‖∫ l, G l ∂μ‖ ≤ K
  apply hNorm.trans
  rw [integral_const,smul_eq_mul]
  exact mul_le_of_le_one_left hK hMass

set_option maxHeartbeats 1100000 in
/-- Both true truncated score primitives are bounded uniformly on
the fixed input's compact outer time range. -/
theorem actual_score_compact_average_bound {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) {a P : ℝ} (ha : 0 < a) {W : Amb n → ℝ}
    (hW : MemLp W 2 (weighted ρ)) (hP : 0 ≤ P) (hBound : ∀ᵐ y ∂weighted ρ, ‖W y‖ ≤ P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a 1, ∀ x, ‖x‖ = Real.sqrt n →
      ∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
      ‖∫ l in Ioc t (cutoffTime t), movingHeatTimeDensity t l*
        weakMovingHeatedAngle n (weighted ρ) A W l x e‖ ≤ K ∧
      ‖averagedWeakNormal n (weighted ρ) A W t (cutoffTime t) x e‖ ≤ K := by
  let τ := weighted ρ
  obtain ⟨B,hB,hU⟩ := weak_scores_uniform_bound hn pair (T := 1) ha hW.aestronglyMeasurable.aemeasurable hP hBound
  refine ⟨(96/a^97)*B,by positivity,?_⟩
  intro t ht x hx e he
  have hC := weak_score_time_continuous hn pair (L := 1) ha hx hW e
  constructor
  · exact moving_compact_average_norm_bound ha ht.1 ht.2 hB hC.1
      (fun l hl => (hU l hl x hx).1 e he)
  · let G := fun l : ℝ => l • lineComplement e (normalScoreVector n τ A W l x)
    have hG : ContinuousOn G (Icc a 1) := continuous_id.continuousOn.smul
      ((lineComplement e).continuous.comp_continuousOn hC.2.2)
    have hL (l : ℝ) (hl : l ∈ Icc a 1) : ‖G l‖ ≤ B := by
      rw [show G l = l • lineComplement e (normalScoreVector n τ A W l x) from rfl,
        norm_smul,Real.norm_of_nonneg (ha.trans_le hl.1).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans
        ((norm_lineComplement_le he _).trans (hU l hl x hx).2)
    have hE : averagedWeakNormal n τ A W t (cutoffTime t) x e =
        ∫ l in Ioc t (cutoffTime t), movingHeatTimeDensity t l • G l := by
      unfold averagedWeakNormal
      apply integral_congr_ae
      exact ae_of_all _ fun l => (smul_smul _ _ _).symm
    rw [hE]
    exact moving_compact_average_norm_bound ha ht.1 ht.2 hB hG hL

end YauGap.Moving
