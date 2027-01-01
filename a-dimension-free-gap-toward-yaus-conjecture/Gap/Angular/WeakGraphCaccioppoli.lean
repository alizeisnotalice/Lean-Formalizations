module

public import Gap.Angular.WeakSobolevProduct
public import Gap.Angular.WeakSobolevGreen

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem roundDomain_volumeHOne_bounded (q : RoundDomain n) {Q : ℝ}
    (hB : ∀ᵐ x ∂round n, |roundH2Value q x| ≤ Q) :
    VolumeHOne (roundH2Value q) (roundH2Gradient q) := by
  let φ := sobolevIdentityCap Q
  have h := roundVolumeHOne_capped_comp q ((sobolevIdentityCap_smooth Q).of_le (by simp)) (sobolevIdentityCap_support Q)
  refine volumeHOne_congr_ae h ?_ ?_
  · exact hB.mono fun _ hx ↦ (sobolevIdentityCap_agree hx).1
  · filter_upwards [hB] with x hx
    change deriv φ (roundH2Value q x) • roundH2Gradient q x = roundH2Gradient q x
    rw [show deriv φ (roundH2Value q x) = 1 from (sobolevIdentityCap_agree hx).2,one_smul]

/-- The second test in (W15) is permitted on the actual bounded graph
solution: both the Laplace input and the cutoff may be nonsmooth. -/
theorem round_caccioppoli_bounded_graph (hn : 0 < n) (q : RoundDomain n)
    {η : Amb n → ℝ} {dη : Amb n → Amb n} (hη : VolumeHOne η dη)
    {Q N : ℝ} (hQ : 0 ≤ Q) (hN : 0 ≤ N)
    (hQb : ∀ᵐ x ∂round n, |roundH2Value q x| ≤ Q)
    (hNb : ∀ᵐ x ∂round n, |η x| ≤ N) :
    (∫ x, (η x)^2*‖roundH2Gradient q x‖^2 ∂round n) ≤
      2*(∫ x, roundH2D n q x*roundH2Value q x*(η x)^2 ∂round n) +
        4*(∫ x, (roundH2Value q x)^2*‖dη x‖^2 ∂round n) := by
  let μ := round n
  let U := roundH2Value q
  let V := roundH2Gradient q
  let D := roundH2D n q
  let L := η*η
  let dL x := η x • dη x+η x • dη x
  let F := U*L
  let K x := L x • V x+U x • dL x
  let J x := (η x)^2*‖V x‖^2
  let E x := (U x)^2*‖dη x‖^2
  let H x := ⟪V x,K x⟫_ℝ
  have hU : VolumeHOne U V := roundDomain_volumeHOne_bounded q hQb
  have hL : VolumeHOne L dL := volumeHOne_mul_bounded hη hη hN hN hNb hNb
  have hLb : ∀ᵐ x ∂μ, |L x| ≤ N^2 := hNb.mono fun x hx ↦ by
    exact (abs_mul _ _).trans_le (by simpa only [← pow_two] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hT : VolumeHOne F K := volumeHOne_mul_bounded hU hL hQ (sq_nonneg _) hQb hLb
  have hJI : Integrable J μ := by
    have hV := (Lp.memLp V).integrable_norm_pow (by norm_num)
    exact hV.bdd_mul (hη.1.aestronglyMeasurable.pow 2)
      (hNb.mono fun x hx ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact (sq_abs (η x)) ▸ pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hEI : Integrable E μ := by
    have hG := hη.2.1.integrable_norm_pow (by norm_num)
    exact hG.bdd_mul (hU.1.aestronglyMeasurable.pow 2)
      (hQb.mono fun x hx ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact (sq_abs (U x)) ▸ pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hHI : Integrable H μ := by
    let K' := hT.2.1.toLp K
    apply (L2.integrable_inner (𝕜 := ℝ) V K').congr
    filter_upwards [hT.2.1.coeFn_toLp] with x hx
    change ⟪V x,K' x⟫_ℝ = ⟪V x,K x⟫_ℝ
    rw [show K' x = K x from hx]
  have hP : ∀ x, (1/2)*J x ≤ H x+2*E x := by
    intro x
    have hNorm := sq_nonneg ‖η x • V x + (2*U x) • dη x‖
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right] at hNorm
    simp only [J,H,E,K,L,dL,Pi.mul_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    nlinarith only [hNorm]
  have hI := integral_mono (hJI.const_mul (1/2)) (hHI.add (hEI.const_mul 2)) hP
  change (∫ x, (1/2)*J x ∂μ) ≤ ∫ x, H x+2*E x ∂μ at hI
  rw [integral_const_mul,integral_add hHI (hEI.const_mul 2),integral_const_mul] at hI
  have hGreen := round_graph_green_HOne hn q hT
  have hLhs : (∫ x, D x*F x ∂μ) = ∫ x, D x*U x*(η x)^2 ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by simp only [F,L,Pi.mul_apply]; ring
  change (∫ x,D x*F x ∂μ) = ∫ x,H x ∂μ at hGreen
  rw [hLhs] at hGreen
  rw [← hGreen] at hI
  change (∫ x,J x ∂μ) ≤ 2*(∫ x,D x*U x*(η x)^2 ∂μ)+4*(∫ x,E x ∂μ)
  linarith only [hI]

end YauGap.Geometry
