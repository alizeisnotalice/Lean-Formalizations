module

public import Gap.Paper.FixedRankLocalizedJetTest
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankScaledCutJet (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → FixedRank n rank) (x : Amb n) :
    WithLp 2 (FixedRank n rank × FixedRankLieJetSpace n rank) :=
  WithLp.toLp 2 ((Real.sqrt t⁻¹*χ x) • U x,χ x • fixedRankJet U x)

def fixedRankCutEnergy (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → FixedRank n rank) : ℝ :=
  ∫ x,‖fixedRankScaledCutJet t χ U x‖^2 ∂round n

theorem fixedRankScaledCutJet_continuous (t : ℝ) {χ : Amb n → ℝ} (hχ : Continuous χ)
    {U : Amb n → FixedRank n rank} (hU : ContDiff ℝ ∞ U) :
    Continuous (fixedRankScaledCutJet t χ U) := by
  apply (WithLp.prod_continuous_toLp 2 (FixedRank n rank) (FixedRankLieJetSpace n rank)).comp
  exact ((hχ.const_mul _).smul hU.continuous).prodMk (hχ.smul (fixedRankJet_continuous hU))

theorem fixedRankScaledCutJet_inner {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U V : Amb n → FixedRank n rank) (x : Amb n) :
    ⟪fixedRankScaledCutJet t χ U x,fixedRankScaledCutJet t χ V x⟫_ℝ =
      (χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ + t⁻¹*((χ x)^2*⟪U x,V x⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(Real.sqrt t⁻¹*χ x) • U x,(Real.sqrt t⁻¹*χ x) • V x⟫_ℝ +
    ⟪χ x • fixedRankJet U x,χ x • fixedRankJet V x⟫_ℝ = _
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [show (Real.sqrt t⁻¹*χ x)*(Real.sqrt t⁻¹*χ x*⟪U x,V x⟫_ℝ) =
    (Real.sqrt t⁻¹)^2*((χ x)^2*⟪U x,V x⟫_ℝ) by ring,Real.sq_sqrt (inv_nonneg.mpr ht)]
  ring

theorem fixedRankScaledCutJet_normSq {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U : Amb n → FixedRank n rank) (x : Amb n) :
    ‖fixedRankScaledCutJet t χ U x‖^2 =
      (χ x)^2*(‖fixedRankJet U x‖^2 + t⁻¹*‖U x‖^2) := by
  have h := fixedRankScaledCutJet_inner ht χ U U x
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

theorem fixedRankJetTest_pair_cutJet (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → FixedRank n rank}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundFixedRankPair n (fixedRankJetTest t χ U) V =
      ∫ x,⟪fixedRankScaledCutJet t χ U x,fixedRankScaledCutJet t χ V x⟫_ℝ ∂round n := by
  have h₁ : Integrable (fun x => (χ x)^2*⟪fixedRankJet U x,fixedRankJet V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((fixedRankJet_continuous hU).inner (fixedRankJet_continuous hV)))
  have h₂ : Integrable (fun x => (χ x)^2*⟪U x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul (hU.continuous.inner hV.continuous))
  rw [fixedRankJetTest_pair hn t hχ hU hV]
  simp_rw [fixedRankScaledCutJet_inner ht]
  rw [integral_add h₁ (h₂.const_mul t⁻¹),integral_const_mul]

theorem fixedRankCutEnergy_nonneg (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → FixedRank n rank) :
    0 ≤ fixedRankCutEnergy t χ U := integral_nonneg fun _ => sq_nonneg _

theorem fixedRankJetTest_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Amb n → FixedRank n rank} (hU : ContDiff ℝ ∞ U)
    (hB : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) :
    FixedRankDualBound t (fixedRankJetTest t χ U) (Real.sqrt (fixedRankCutEnergy t χ U)) := by
  intro V hV
  have hu := (Smoothing.round_param n).integrable ((fixedRankScaledCutJet_continuous t hχ.continuous hU).norm.pow 2)
  have hv := (Smoothing.round_param n).integrable ((fixedRankScaledCutJet_continuous t hχ.continuous hV).norm.pow 2)
  have hI : Integrable (fun x => ‖fixedRankJet V x‖^2+t⁻¹*‖V x‖^2) (round n) :=
    ((Smoothing.round_param n).integrable ((fixedRankJet_continuous hV).norm.pow 2)).add
      (((Smoothing.round_param n).integrable (hV.continuous.norm.pow 2)).const_mul t⁻¹)
  have hVjet : (∫ x,‖fixedRankScaledCutJet t χ V x‖^2 ∂round n) ≤
      (∫ x,‖fixedRankJet V x‖^2 ∂round n)+t⁻¹*(∫ x,‖V x‖^2 ∂round n) := by
    refine (integral_mono_ae hv hI ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      change ‖fixedRankScaledCutJet t χ V x‖^2 ≤ ‖fixedRankJet V x‖^2+t⁻¹*‖V x‖^2
      rw [fixedRankScaledCutJet_normSq ht]
      have hc : (χ x)^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
      exact mul_le_of_le_one_left (by positivity) hc
    · exact (integral_add (((Smoothing.round_param n).integrable ((fixedRankJet_continuous hV).norm.pow 2)))
        (((Smoothing.round_param n).integrable (hV.continuous.norm.pow 2)).const_mul t⁻¹)).trans
        (congrArg _ (integral_const_mul _ _))
  rw [fixedRankJetTest_pair_cutJet hn ht hχ hU hV]
  exact (integral_inner_abs_le_norm_factors hu hv).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVjet) (Real.sqrt_nonneg _))

end YauGap.Selection
