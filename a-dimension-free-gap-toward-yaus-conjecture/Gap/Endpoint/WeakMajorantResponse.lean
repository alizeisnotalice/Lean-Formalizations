module

public import Gap.Endpoint.WeakMajorantLog

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- The physical differentiated-response test of (P:17) and (P:20).
Both the cutoff and the reciprocal of the majorant are used in the
closed volume graph. -/
theorem weak_round_majorant_response_gradient (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {ρ q : Amb n → ℝ} {dq : Amb n → Amb n} (hρ : Continuous ρ)
    (M f b : RoundDomain n) {B N : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hM : ∀ᵐ x ∂round n, roundH2Value M x ∈ Icc 1 B)
    (hq : VolumeHOne q dq) (hqB : ∀ᵐ x ∂round n, |q x| ≤ N)
    (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x)
    (hDom : ∀ᵐ x ∂round n, |roundH2Value f x|+|roundH2Value b x| ≤ roundH2Value M x)
    (hSource : ∀ᵐ x ∂round n, s*roundH2D n f x = ρ x*roundH2Value b x) :
    (∫ x, q x^2*‖roundH2Gradient f x‖^2/(roundH2Value M x)^2 ∂round n) ≤
      2*(∫ x, ρ x*q x^2/s ∂round n)+8*(∫ x,‖dq x‖^2 ∂round n)+
      8*∫ x, q x^2*‖roundH2Gradient M x‖^2/(roundH2Value M x)^2 ∂round n := by
  let μ := round n
  let U := roundH2Value M
  let D := roundH2Gradient M
  let a := roundH2Value f
  let da := roundH2Gradient f
  let v := roundH2Value b
  let L := roundH2D n f
  let R x := (U x)⁻¹
  let dR x := (-(U x^2)⁻¹) • D x
  let Q := q*R
  let dQ x := R x • dq x+q x • dR x
  let E x := q x^2*‖D x‖^2/(U x)^2
  let X x := ‖dq x‖^2
  let F x := ρ x*q x^2/s
  have hR : VolumeHOne R dR := bounded_round_graph_reciprocal M hM
  have hRB : ∀ᵐ x ∂μ, |R x| ≤ 1 := hM.mono fun x hx => by
    change |(U x)⁻¹| ≤ 1
    rw [abs_inv,abs_of_nonneg (zero_le_one.trans hx.1),inv_le_one₀ (zero_lt_one.trans_le hx.1)]
    exact hx.1
  have hQ : VolumeHOne Q dQ := volumeHOne_mul_bounded hq hR hN zero_le_one hqB hRB
  have hQB : ∀ᵐ x ∂μ, |Q x| ≤ N := by
    filter_upwards [hqB,hRB] with x hx hy
    change |q x*R x| ≤ N
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (by simpa only [mul_one] using hx)
  have haB : ∀ᵐ x ∂μ, |a x| ≤ B := by
    filter_upwards [hM,hDom] with x hx hy
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans hy).trans hx.2
  have hEnergy := round_caccioppoli_bounded_graph hn f hQ hB hN haB hQB
  have hX : Integrable X μ := hq.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hE : Integrable E μ := by
    have hR' := memLp_round_bdd_smul hR.1.aestronglyMeasurable (Lp.memLp D) hRB
    have hh := (hR'.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (hq.1.aestronglyMeasurable.pow 2) (c := N^2) (hqB.mono fun x hx => by
        change ‖(q x)^2‖ ≤ N^2
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    exact hh.congr (Eventually.of_forall fun x => by
      change q x^2*‖R x • D x‖^2 = E x
      simp only [R,E,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv]
      ring)
  have hF : Integrable F μ := by
    have h₀ := (memLp_roundSupport (round_support n) hρ).integrable
      (by norm_num : (1:ℝ≥0∞) ≤ 2)
    apply Integrable.div_const _ s
    exact h₀.mul_bdd (hq.1.aestronglyMeasurable.pow 2) (c := N^2) (hqB.mono fun x hx => by
      change ‖(q x)^2‖ ≤ N^2
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hLap : Integrable (fun x => L x*a x*Q x^2) μ := by
    have hLa := ((Lp.memLp L).integrable (by norm_num)).mul_bdd (Lp.aestronglyMeasurable a)
      (haB.mono fun _ hx => Real.norm_eq_abs _ ▸ hx)
    exact hLa.mul_bdd (hQ.1.aestronglyMeasurable.pow 2) (c := N^2) (hQB.mono fun x hx => by
      change ‖(Q x)^2‖ ≤ N^2
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hLap' : (∫ x,L x*a x*Q x^2 ∂μ) ≤ ∫ x,F x ∂μ := by
    apply integral_mono_ae hLap hF
    filter_upwards [hM,hDom,hSource,hρ₀] with x hx hD hS hρx
    have hU : 0 < U x := zero_lt_one.trans_le hx.1
    have haU : |a x| ≤ U x := (le_add_of_nonneg_right (abs_nonneg _)).trans hD
    have hvU : |v x| ≤ U x := (le_add_of_nonneg_left (abs_nonneg _)).trans hD
    have hav : a x*v x ≤ U x^2 := (le_abs_self _).trans (by
      rw [abs_mul,pow_two]
      exact mul_le_mul haU hvU (abs_nonneg _) hU.le)
    apply (le_div_iff₀ hs).2
    have hEq : L x*a x*Q x^2*s = ρ x*Q x^2*(a x*v x) := by
      linear_combination a x*Q x^2*hS
    change L x*a x*Q x^2*s ≤ ρ x*q x^2
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left hav (mul_nonneg hρx (sq_nonneg _))).trans_eq ?_
    change ρ x*(q x*(U x)⁻¹)^2*(U x)^2=_
    field_simp [hU.ne']
  have hJet : Integrable (fun x => (a x)^2*‖dQ x‖^2) μ :=
    (hQ.2.1.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      ((Lp.aestronglyMeasurable a).pow 2) (c := B^2) (haB.mono fun x hx => by
        change ‖(a x)^2‖ ≤ B^2
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hJet' : (∫ x,(a x)^2*‖dQ x‖^2 ∂μ) ≤ 2*(∫ x,X x ∂μ)+2*∫ x,E x ∂μ := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hX.const_mul 2) (hE.const_mul 2)]
    apply integral_mono_ae hJet ((hX.const_mul 2).add (hE.const_mul 2))
    filter_upwards [hM,hDom] with x hx hD
    have hU : 0 < U x := zero_lt_one.trans_le hx.1
    have haU : (a x)^2 ≤ U x^2 := (sq_abs (a x)) ▸
      pow_le_pow_left₀ (abs_nonneg _) ((le_add_of_nonneg_right (abs_nonneg _)).trans hD) 2
    have hForm : U x • dQ x = dq x-(q x*R x) • D x := by
      simp only [dQ,dR,R,smul_add,smul_smul]
      have hA : U x*(U x)⁻¹=1 := mul_inv_cancel₀ hU.ne'
      have hB : U x*(q x*-(U x^2)⁻¹)=-(q x*(U x)⁻¹) := by field_simp [hU.ne']
      rw [hA,hB,one_smul,neg_smul,sub_eq_add_neg]
    have hW : ‖(q x*R x) • D x‖^2=E x := by
      simp only [E,R,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,div_eq_mul_inv]
      ring
    have hSq := sq_nonneg ‖dq x+(q x*R x) • D x‖
    change (a x)^2*‖dQ x‖^2 ≤ 2*X x+2*E x
    calc
      _ ≤ U x^2*‖dQ x‖^2 := mul_le_mul_of_nonneg_right haU (sq_nonneg _)
      _ = ‖U x • dQ x‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      _ ≤ _ := by
        rw [hForm,norm_sub_sq_real,hW]
        rw [norm_add_sq_real,hW] at hSq
        unfold X
        linarith only [hSq]
  have hEqual : (∫ x,Q x^2*‖da x‖^2 ∂μ) = ∫ x,q x^2*‖da x‖^2/(U x)^2 ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (q x*(U x)⁻¹)^2*‖da x‖^2 = _
      simp only [mul_pow,inv_pow,div_eq_mul_inv]
      ring
  change (∫ x,Q x^2*‖da x‖^2 ∂μ) ≤
    2*(∫ x,L x*a x*Q x^2 ∂μ)+4*(∫ x,(a x)^2*‖dQ x‖^2 ∂μ) at hEnergy
  rw [hEqual] at hEnergy
  change (∫ x,q x^2*‖da x‖^2/(U x)^2 ∂μ) ≤ 2*(∫ x,F x ∂μ)+8*(∫ x,X x ∂μ)+8*∫ x,E x ∂μ
  linarith only [hEnergy,hLap',hJet']

end YauGap.Endpoint
