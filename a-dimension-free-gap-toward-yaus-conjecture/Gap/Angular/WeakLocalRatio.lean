module

public import Gap.Angular.LocalRatioCutoff
public import Gap.Angular.WeakSobolevProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem weak_local_ratio_energy {W : Amb n → ℝ} {dW : Amb n → Amb n}
    (hW : VolumeHOne W dW) {B : ℝ} (hB : 0 ≤ B)
    (hWB : ∀ᵐ x ∂round n, |W x| ≤ B)
    (q : RoundDomain n) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ)
    {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀)
    (hψ₀ : ∀ x, |ψ x| ≤ D₀) (hψ₁ : ∀ x, |deriv ψ x| ≤ D₁)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let Q := roundH2Value q
    let dQ := roundH2Gradient q
    let ξ x := W x*ψ (Q x)
    let dξ x := ψ (Q x) • dW x+(W x*deriv ψ (Q x)) • dQ x
    VolumeHOne ξ dξ ∧
      (∫ x,(η x)^2*‖dξ x‖^2 ∂round n) ≤
        2*D₀^2*(∫ x,(η x)^2*‖dW x‖^2 ∂round n) +
          2*D₁^2*(∫ x,(W x*η x)^2*‖dQ x‖^2 ∂round n) := by
  let μ := round n
  let Q := roundH2Value q
  let dQ := roundH2Gradient q
  let V x := ψ (Q x)
  let dV x := deriv ψ (Q x) • dQ x
  let ξ := W*V
  let dξ x := ψ (Q x) • dW x+(W x*deriv ψ (Q x)) • dQ x
  have hV : VolumeHOne V dV := roundVolumeHOne_capped_comp q (hψ.of_le (by simp)) hψC
  have hξ : VolumeHOne ξ dξ := by
    simpa only [ξ,V,dV,dξ,smul_smul] using
      (volumeHOne_mul_bounded hW hV hB hD₀ hWB (ae_of_all μ fun x ↦ hψ₀ (Q x)))
  refine ⟨hξ,?_⟩
  obtain ⟨C,hηC⟩ := norm_ae_bounded_round (round_support n) hη.continuous.continuousOn
  have hηB : ∀ᵐ x ∂μ, |η x| ≤ C := hηC
  let J x := (η x)^2*‖dW x‖^2
  let K x := (W x*η x)^2*‖dQ x‖^2
  have hJ : Integrable J μ := by
    have h := memLp_round_bdd_smul hη.continuous.aestronglyMeasurable hW.2.1 hηB
    simpa only [J,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (by norm_num)
  have hK : Integrable K μ := by
    have h := memLp_round_bdd_smul hW.1.aestronglyMeasurable (Lp.memLp dQ) hWB
    have h' := memLp_round_bdd_smul hη.continuous.aestronglyMeasurable h hηB
    simpa only [K,smul_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm (η _)] using
      h'.integrable_norm_pow (by norm_num)
  have hI : Integrable (fun x ↦ (η x)^2*‖dξ x‖^2) μ := by
    have h := memLp_round_bdd_smul hη.continuous.aestronglyMeasurable hξ.2.1 hηB
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (by norm_num)
  change _ ≤ (2*D₀^2)*(∫ x,J x ∂μ)+(2*D₁^2)*(∫ x,K x ∂μ)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hJ.const_mul _) (hK.const_mul _)]
  apply integral_mono hI ((hJ.const_mul _).add (hK.const_mul _))
  intro x
  let f := ψ (Q x) • dW x
  let g := (W x*deriv ψ (Q x)) • dQ x
  have hN := sq_nonneg ‖f-g‖
  rw [norm_sub_sq_real] at hN
  have hSum : ‖f+g‖^2 ≤ 2*‖f‖^2+2*‖g‖^2 := by
    rw [norm_add_sq_real]
    linarith only [hN]
  have hU : ‖f‖^2 ≤ D₀^2*‖dW x‖^2 := by
    simp only [f,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hψ₀ (Q x)) 2) (sq_nonneg _)
  have hV₀ : ‖g‖^2 ≤ D₁^2*(W x)^2*‖dQ x‖^2 := by
    simp only [g,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm ((W x)^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hψ₁ (Q x)) 2) (sq_nonneg _))
      (sq_nonneg _)
  change (η x)^2*‖f+g‖^2 ≤ (2*D₀^2)*J x+(2*D₁^2)*K x
  have hSum' : ‖f+g‖^2 ≤ 2*(D₀^2*‖dW x‖^2)+2*(D₁^2*(W x)^2*‖dQ x‖^2) :=
    hSum.trans (by linarith only [hU,hV₀])
  refine (mul_le_mul_of_nonneg_left hSum' (sq_nonneg _)).trans_eq ?_
  simp only [J,K]
  ring

end YauGap.Geometry
