module

public import Gap.Selection.RankThreeLocalizedJetTest
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def rankThreeScaledCutJet (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → RankThree n) (x : Amb n) :
    WithLp 2 (RankThree n × RankThreeLieJetSpace n) :=
  WithLp.toLp 2 ((Real.sqrt t⁻¹*χ x) • U x,χ x • rankThreeJet U x)

def rankThreeCutEnergy (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → RankThree n) : ℝ :=
  ∫ x,‖rankThreeScaledCutJet t χ U x‖^2 ∂round n

theorem rankThreeScaledCutJet_continuous (t : ℝ) {χ : Amb n → ℝ} (hχ : Continuous χ)
    {U : Amb n → RankThree n} (hU : ContDiff ℝ ∞ U) :
    Continuous (rankThreeScaledCutJet t χ U) := by
  apply (WithLp.prod_continuous_toLp 2 (RankThree n) (RankThreeLieJetSpace n)).comp
  exact ((hχ.const_mul _).smul hU.continuous).prodMk (hχ.smul (rankThreeJet_continuous hU))

theorem rankThreeScaledCutJet_inner {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U V : Amb n → RankThree n) (x : Amb n) :
    ⟪rankThreeScaledCutJet t χ U x,rankThreeScaledCutJet t χ V x⟫_ℝ =
      (χ x)^2*⟪rankThreeJet U x,rankThreeJet V x⟫_ℝ + t⁻¹*((χ x)^2*⟪U x,V x⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(Real.sqrt t⁻¹*χ x) • U x,(Real.sqrt t⁻¹*χ x) • V x⟫_ℝ +
    ⟪χ x • rankThreeJet U x,χ x • rankThreeJet V x⟫_ℝ = _
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [show (Real.sqrt t⁻¹*χ x)*(Real.sqrt t⁻¹*χ x*⟪U x,V x⟫_ℝ) =
    (Real.sqrt t⁻¹)^2*((χ x)^2*⟪U x,V x⟫_ℝ) by ring,Real.sq_sqrt (inv_nonneg.mpr ht)]
  ring

theorem rankThreeScaledCutJet_normSq {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U : Amb n → RankThree n) (x : Amb n) :
    ‖rankThreeScaledCutJet t χ U x‖^2 =
      (χ x)^2*(‖rankThreeJet U x‖^2 + t⁻¹*‖U x‖^2) := by
  have h := rankThreeScaledCutJet_inner ht χ U U x
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

theorem rankThreeJetTest_pair_cutJet (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → RankThree n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundRankThreePair n (rankThreeJetTest t χ U) V =
      ∫ x,⟪rankThreeScaledCutJet t χ U x,rankThreeScaledCutJet t χ V x⟫_ℝ ∂round n := by
  have h₁ : Integrable (fun x => (χ x)^2*⟪rankThreeJet U x,rankThreeJet V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((rankThreeJet_continuous hU).inner (rankThreeJet_continuous hV)))
  have h₂ : Integrable (fun x => (χ x)^2*⟪U x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul (hU.continuous.inner hV.continuous))
  rw [rankThreeJetTest_pair hn t hχ hU hV]
  simp_rw [rankThreeScaledCutJet_inner ht]
  rw [integral_add h₁ (h₂.const_mul t⁻¹),integral_const_mul]

theorem rankThreeCutEnergy_nonneg (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → RankThree n) :
    0 ≤ rankThreeCutEnergy t χ U := integral_nonneg fun _ => sq_nonneg _

theorem rankThreeJetTest_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Amb n → RankThree n} (hU : ContDiff ℝ ∞ U)
    (hB : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) :
    RankThreeDualBound t (rankThreeJetTest t χ U) (Real.sqrt (rankThreeCutEnergy t χ U)) := by
  intro V hV
  have hu := (Smoothing.round_param n).integrable ((rankThreeScaledCutJet_continuous t hχ.continuous hU).norm.pow 2)
  have hv := (Smoothing.round_param n).integrable ((rankThreeScaledCutJet_continuous t hχ.continuous hV).norm.pow 2)
  have hI : Integrable (fun x => ‖rankThreeJet V x‖^2+t⁻¹*‖V x‖^2) (round n) :=
    ((Smoothing.round_param n).integrable ((rankThreeJet_continuous hV).norm.pow 2)).add
      (((Smoothing.round_param n).integrable (hV.continuous.norm.pow 2)).const_mul t⁻¹)
  have hVjet : (∫ x,‖rankThreeScaledCutJet t χ V x‖^2 ∂round n) ≤
      (∫ x,‖rankThreeJet V x‖^2 ∂round n)+t⁻¹*(∫ x,‖V x‖^2 ∂round n) := by
    refine (integral_mono_ae hv hI ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      change ‖rankThreeScaledCutJet t χ V x‖^2 ≤ ‖rankThreeJet V x‖^2+t⁻¹*‖V x‖^2
      rw [rankThreeScaledCutJet_normSq ht]
      have hc : (χ x)^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
      exact mul_le_of_le_one_left (by positivity) hc
    · exact (integral_add (((Smoothing.round_param n).integrable ((rankThreeJet_continuous hV).norm.pow 2)))
        (((Smoothing.round_param n).integrable (hV.continuous.norm.pow 2)).const_mul t⁻¹)).trans
        (congrArg _ (integral_const_mul _ _))
  rw [rankThreeJetTest_pair_cutJet hn ht hχ hU hV]
  exact (integral_inner_abs_le_norm_factors hu hv).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVjet) (Real.sqrt_nonneg _))

end YauGap.Selection
