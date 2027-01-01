module

public import Gap.Moving.ActualTimeIdentity
public import Gap.Angular.KillingBivectorIdentity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

open MeasureTheory Set Filter intervalIntegral YauGap.Recovery YauGap.Geometry YauGap.Heat
open scoped Topology TensorProduct

namespace YauGap.Moving

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Continuity of moving truncated positive-time integrals with the
original Pareto density. -/
theorem movingHeatTimeIntegral_continuousOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {F : ℝ → V} (hF : ContinuousOn F (Icc a (cutoffTime b))) :
    ContinuousOn (fun t => ∫ l in Ioc t (cutoffTime t), movingHeatTimeDensity t l • F l) (Icc a b) := by
  let c := cutoffTime b
  let J := Icc a c
  let P := fun l => (l^97)⁻¹ • F l
  let G := fun t => ∫ l in a..t, P l
  have hcut (t : ℝ) (ht : t ∈ Icc a b) : t ≤ cutoffTime t := by
    change t ≤ t^(11/12:ℝ)
    exact (Real.rpow_one t).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge (ha.trans_le ht.1) (ht.2.trans hb) (by norm_num : (11/12:ℝ) ≤ 1))
  have hbc : b ≤ c := hcut b (right_mem_Icc.mpr hab)
  have hac := hab.trans hbc
  have hI₀ : ContinuousOn (fun l : ℝ => (l^97)⁻¹) J :=
    ((continuous_id.pow 97).continuousOn.inv₀ (fun l (hl : l ∈ J) => pow_ne_zero _ (ha.trans_le hl.1).ne'))
  have hP : ContinuousOn P J := hI₀.smul hF
  have hInt : IntegrableOn P J := hP.integrableOn_compact isCompact_Icc
  have hG : ContinuousOn G J := by
    have h := continuousOn_primitive_interval (a := a) (b := c) (μ := volume) (f := P)
    rw [uIcc_of_le hac] at h
    exact h hInt
  have hδ : Continuous cutoffTime := Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 11/12)
  have hGc : ContinuousOn (G ∘ cutoffTime) (Icc a b) :=
    hG.comp hδ.continuousOn (fun t ht => ⟨ht.1.trans (hcut t ht),
      Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 (by norm_num)⟩)
  have hGa : ContinuousOn G (Icc a b) := hG.mono (fun t ht => ⟨ht.1,ht.2.trans hbc⟩)
  have hc : ContinuousOn (fun t => (96*t^96) • (G (cutoffTime t)-G t)) (Icc a b) :=
    (((continuous_id.pow 96).const_mul 96).continuousOn).smul (hGc.sub hGa)
  refine hc.congr ?_
  intro t ht
  have hδt : t ≤ cutoffTime t := hcut t ht
  have htc : cutoffTime t ≤ c :=
    Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 (by norm_num)
  have h₁ : IntervalIntegrable P volume a t := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hInt.mono_set (Icc_subset_Icc_right (ht.2.trans hbc))
  have h₂' : IntegrableOn P (Icc t (cutoffTime t)) := hInt.mono_set (Icc_subset_Icc ht.1 htc)
  have h₂ : IntervalIntegrable P volume t (cutoffTime t) := by
    apply IntegrableOn.intervalIntegrable
    rwa [uIcc_of_le hδt]
  have he : G (cutoffTime t)-G t = ∫ l in Ioc t (cutoffTime t), P l := by
    unfold G
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,add_sub_cancel_left,
      intervalIntegral.integral_of_le hδt]
  change (∫ l in Ioc t (cutoffTime t), movingHeatTimeDensity t l • F l) =
    (96*t^96) • (G (cutoffTime t)-G t)
  rw [he,← MeasureTheory.integral_smul]
  apply MeasureTheory.integral_congr_ae
  exact ae_of_all _ fun l => by
    change (96*t^96/l^97) • F l = (96*t^96) • ((l^97)⁻¹ • F l)
    rw [smul_smul]
    simp only [div_eq_mul_inv]

/-- The true kept normal-score vector varies continuously with the
physical outer time on positive compact intervals. -/
theorem averagedWeakNormal_moving_continuousOn {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {W : Amb n → ℝ} (hW : MemLp W 2 (weighted ρ)) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    ContinuousOn (fun t => averagedWeakNormal n (weighted ρ) A W t (cutoffTime t) x e) (Icc a b) := by
  let F := fun l => l • lineComplement e (normalScoreVector n (weighted ρ) A W l x)
  have hF : ContinuousOn F (Icc a (cutoffTime b)) := continuous_id.continuousOn.smul
    ((lineComplement e).continuous.comp_continuousOn
      (weak_score_time_continuous hn pair ha hx hW e).2.2)
  refine (movingHeatTimeIntegral_continuousOn ha hab hb hF).congr ?_
  intro t ht
  unfold averagedWeakNormal
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun l => (smul_smul _ _ _).symm)

/-- The equally truncated true angular scalar average is continuous
on positive compact intervals. -/
theorem weakMovingHeatedAngle_moving_continuousOn {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {W : Amb n → ℝ} (hW : MemLp W 2 (weighted ρ)) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    ContinuousOn (fun t => ∫ l in Ioc t (cutoffTime t),
      movingHeatTimeDensity t l*weakMovingHeatedAngle n (weighted ρ) A W l x e) (Icc a b) :=
  movingHeatTimeIntegral_continuousOn ha hab hb (weak_score_time_continuous hn pair ha hx hW e).1

end YauGap.Moving
