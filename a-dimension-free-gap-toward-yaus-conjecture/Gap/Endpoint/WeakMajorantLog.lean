module

public import Gap.Angular.WeakSmoothComposition
public import Gap.Angular.WeakGraphCaccioppoli
public import Gap.Angular.LocalRatioCutoff

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

theorem bounded_round_graph_reciprocal (M : RoundDomain n) {B : ℝ}
    (hB : ∀ᵐ x ∂round n, roundH2Value M x ∈ Icc 1 B) :
    VolumeHOne (fun x => (roundH2Value M x)⁻¹)
      (fun x => (-((roundH2Value M x)^2)⁻¹) • roundH2Gradient M x) := by
  obtain ⟨ψ,hψ,hC,hVal,hDeriv,_⟩ :=
    exists_local_ratio_cutoff_jet (M := B) (by norm_num : (0:ℝ) < 1/2)
  have hAbs : ∀ᵐ x ∂round n, |roundH2Value M x| ≤ B :=
    hB.mono fun x hx => by rw [abs_of_nonneg (zero_le_one.trans hx.1)]; exact hx.2
  refine volumeHOne_congr_ae
    (volumeHOne_comp_smooth_compact (roundDomain_volumeHOne_bounded M hAbs) hψ hC) ?_ ?_
  · filter_upwards [hB,hAbs] with x hx hX
    simpa only [one_div] using hVal _ ((by norm_num : (1/2:ℝ) ≤ 1).trans hx.1) hX
  · filter_upwards [hB,hAbs] with x hx hX
    rw [hDeriv _ ((by norm_num : (1/2:ℝ) < 1).trans_le hx.1) hX]

/-- The logarithmic-gradient test in (P:17) and (P:20) on the
actual weak round graph of the amplitude majorant. The estimate
does not use the upper bound B or any geometric constants. -/
theorem weak_round_majorant_log_gradient (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {ρ q : Amb n → ℝ} {dq : Amb n → Amb n} (hρ : Continuous ρ)
    (M : RoundDomain n) {B N : ℝ} (hN : 0 ≤ N)
    (hM : ∀ᵐ x ∂round n, roundH2Value M x ∈ Icc 1 B)
    (hq : VolumeHOne q dq) (hqB : ∀ᵐ x ∂round n, |q x| ≤ N)
    (hSource : ∀ᵐ x ∂round n, -(ρ x*roundH2Value M x) ≤ s*roundH2D n M x) :
    (∫ x, q x^2*‖roundH2Gradient M x‖^2/(roundH2Value M x)^2 ∂round n) ≤
      2*(∫ x, ρ x*q x^2/s ∂round n)+4*∫ x, ‖dq x‖^2 ∂round n := by
  let μ := round n
  let U := roundH2Value M
  let D := roundH2Gradient M
  let L := roundH2D n M
  let R x := (U x)⁻¹
  let dR x := (-(U x^2)⁻¹) • D x
  let Q := q*q
  let dQ x := q x • dq x+q x • dq x
  let T := Q*R
  let DT x := R x • dQ x+Q x • dR x
  let X x := ‖dq x‖^2
  let E x := q x^2*‖D x‖^2/(U x)^2
  let F x := ρ x*q x^2/s
  let I x := ⟪D x,DT x⟫_ℝ
  have hR : VolumeHOne R dR := bounded_round_graph_reciprocal M hM
  have hRB : ∀ᵐ x ∂μ, |R x| ≤ 1 := hM.mono fun x hx => by
    change |(U x)⁻¹| ≤ 1
    rw [abs_inv,abs_of_nonneg (zero_le_one.trans hx.1),inv_le_one₀ (zero_lt_one.trans_le hx.1)]
    exact hx.1
  have hQ : VolumeHOne Q dQ := volumeHOne_mul_bounded hq hq hN hN hqB hqB
  have hQB : ∀ᵐ x ∂μ, |Q x| ≤ N^2 := hqB.mono fun x hx => by
    change |q x*q x| ≤ N^2
    rw [abs_mul,← pow_two]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hT : VolumeHOne T DT :=
    volumeHOne_mul_bounded hQ hR (sq_nonneg N) zero_le_one hQB hRB
  have hI : Integrable I μ := by
    let G := hT.2.1.toLp DT
    apply (L2.integrable_inner (𝕜 := ℝ) D G).congr
    exact hT.2.1.coeFn_toLp.mono fun x hx => by
      change ⟪D x,G x⟫_ℝ = ⟪D x,DT x⟫_ℝ
      rw [show G x=DT x from hx]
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
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hP (x : Amb n) : E x ≤ -2*I x+4*X x := by
    have hIeq : I x = 2*(q x*R x)*⟪D x,dq x⟫_ℝ-E x := by
      simp only [I,DT,dQ,dR,Q,Pi.mul_apply,inner_add_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,R,E,div_eq_mul_inv]
      ring
    have hSq := sq_nonneg ‖(q x*R x) • D x - (2:ℝ) • dq x‖
    simp only [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right] at hSq
    have hSq' : 0 ≤ E x+4*X x-4*(q x*R x)*⟪D x,dq x⟫_ℝ := by
      convert hSq using 1
      simp only [E,X,R,inv_pow,div_eq_mul_inv]
      ring
    linarith only [hSq',hIeq]
  have hDom := integral_mono hE ((hI.const_mul (-2)).add (hX.const_mul 4)) hP
  change (∫ x,E x ∂μ) ≤ ∫ x, -2*I x+4*X x ∂μ at hDom
  rw [integral_add (hI.const_mul (-2)) (hX.const_mul 4),integral_const_mul,integral_const_mul] at hDom
  have hT' : ∀ᵐ x ∂μ, |T x| ≤ N^2 := by
    filter_upwards [hQB,hRB] with x hx hy
    change |Q x*R x| ≤ N^2
    exact (abs_mul _ _).trans_le (by
      calc |Q x| * |R x| ≤ |Q x| * 1 := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
           _ ≤ N^2 := by simpa only [mul_one] using hx)
  have hLT : Integrable (fun x => L x*T x) μ :=
    ((Lp.memLp L).integrable (by norm_num)).mul_bdd hT.1.aestronglyMeasurable hT'
  have hSource' : -(∫ x,I x ∂μ) ≤ ∫ x,F x ∂μ := by
    rw [← round_graph_green_HOne hn M hT,← integral_neg]
    apply integral_mono_ae hLT.neg hF
    filter_upwards [hSource,hM] with x hx hxM
    have hU : 0 < U x := zero_lt_one.trans_le hxM.1
    have hT₀ : 0 ≤ T x := mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr hU.le)
    have hTmul : T x*U x=q x^2 := by
      change q x*q x*(U x)⁻¹*U x=_
      field_simp [hU.ne']
    have hMul := mul_le_mul_of_nonneg_left hx hT₀
    change -(L x*T x) ≤ ρ x*q x^2/s
    apply (le_div_iff₀ hs).2
    linear_combination hMul + ρ x*hTmul
  change (∫ x,E x ∂μ) ≤ 2*(∫ x,F x ∂μ)+4*(∫ x,X x ∂μ)
  linarith only [hSource',hDom]

end YauGap.Endpoint
