module

public import Gap.Angular.ActualMaskResponse

open MeasureTheory Filter
open scoped ENNReal ContDiff

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem actualAmplitudeMask_graph_ae (p : RoundDensityBounds ρ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j)
    (l : ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    ((amplitudeScale l)⁻¹ • weightedH2Value p (amplitudeMaskGraph hχ hsupp hj l ha)) =ᵐ[weighted ρ]
      fun x ↦ amplitudeMask χ j l (a x) / amplitudeScale l := by
  let u := amplitudeMaskGraph hχ hsupp hj l ha
  have hu := weightedH2Value_smooth_ae p ((amplitudeMask_smooth hχ hsupp hj l).comp ha)
  filter_upwards [hu,Lp.coeFn_smul ((amplitudeScale l)⁻¹) (weightedH2Value p u)] with x hx hy
  change (((amplitudeScale l)⁻¹ • weightedH2Value p u : Lp ℝ 2 (weighted ρ)) : Amb n → ℝ) x = _
  rw [hy,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  exact congrArg (fun r : ℝ ↦ r*(amplitudeScale l)⁻¹) hx

/-- Pointwise summability of arbitrary finite collections of the true
dyadic responses, uniformly in the dimension, time scale and density. -/
theorem actualAmplitudeResponse_pointwise (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) (hc : ∀ x, |χ x| ≤ 1) {j : ℕ} (hj : 0 < j)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (J : Finset ℤ) :
    let Z l := amplitudeMaskGraph hχ hsupp hj l ha
    let q l := actualAmplitudeResponse hn p h.1.continuous hs (Z l) l
    let V := weightedH2Value p
    let X := weightedH2X p h.1.continuous s
    let C := (4*(j : ℝ)+1) * (2 : ℝ)^(2*(j : ℝ))
    ∀ᵐ x ∂weighted ρ, (∑ l ∈ J, |V (q l) x|) ≤ 16*C ∧
      (∑ l ∈ J, |X (q l) x|) ≤ 32*C := by
  dsimp only
  let Z l := amplitudeMaskGraph hχ hsupp hj l ha
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let q l := actualAmplitudeResponse hn p h.1.continuous hs (Z l) l
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let z l := (amplitudeScale l)⁻¹ • V (Z l)
  let C := (4*(j : ℝ)+1) * (2 : ℝ)^(2*(j : ℝ))
  have hz : ∀ᵐ x ∂weighted ρ, ∀ l ∈ J, z l x = amplitudeMask χ j l (a x) / amplitudeScale l :=
    (ae_ball_iff J.finite_toSet.countable).mpr (fun l _ ↦ actualAmplitudeMask_graph_ae p hχ hsupp hj l ha)
  have hC : ∀ᵐ x ∂weighted ρ, (∑ l ∈ J, |z l x|) ≤ C := hz.mono fun x hx ↦ by
    rw [Finset.sum_congr rfl (fun l hl ↦ congrArg abs (hx l hl))]
    exact sum_normalized_amplitudeMasks_le hsupp hc hj J (a x)
  have h1 := weightedPhysicalResolvent_iterate_sum_abs_le hn p h hs J z 1 hC
  have h2 := weightedPhysicalResolvent_iterate_sum_abs_le hn p h hs J z 2 hC
  have h3 := weightedPhysicalResolvent_iterate_sum_abs_le hn p h hs J z 3 hC
  have hv : ∀ᵐ x ∂weighted ρ, ∀ l ∈ J, V (q l) x = 8 * ((P (P (z l))) x - (P (P (P (z l)))) x) := by
    apply (ae_ball_iff J.finite_toSet.countable).mpr
    intro l _
    have he := actualAmplitudeResponse_value hn p h.1.continuous hs (Z l) l
    change V (q l) = (8 : ℝ) • (P (P (z l))-P (P (P (z l)))) at he
    rw [he]
    filter_upwards [Lp.coeFn_smul (8 : ℝ) (P (P (z l))-P (P (P (z l)))),
      Lp.coeFn_sub (P (P (z l))) (P (P (P (z l))))] with x hx hy
    simp only [hx,hy,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have hX : ∀ᵐ x ∂weighted ρ, ∀ l ∈ J, X (q l) x =
      8 * ((P (z l)) x - 2 * (P (P (z l))) x + (P (P (P (z l)))) x) := by
    apply (ae_ball_iff J.finite_toSet.countable).mpr
    intro l _
    let u := P (z l)
    let v := P (P (z l))
    let w := P (P (P (z l)))
    have he := actualAmplitudeResponse_X hn p h.1.continuous hs (Z l) l
    change X (q l) = (8 : ℝ) • (u-(2 : ℝ) • v+w) at he
    rw [he]
    filter_upwards [Lp.coeFn_smul (8 : ℝ) (u-(2 : ℝ) • v+w),Lp.coeFn_add (u-(2 : ℝ) • v) w,
      Lp.coeFn_sub u ((2 : ℝ) • v),Lp.coeFn_smul (2 : ℝ) v] with x hx hadd hsub hsm
    simp only [hx,hadd,hsub,hsm,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,u,v,w]
  filter_upwards [h1,h2,h3,hv,hX] with x ha hb hd hV hX'
  change (∑ l ∈ J, |P (z l) x|) ≤ C at ha
  change (∑ l ∈ J, |P (P (z l)) x|) ≤ C at hb
  change (∑ l ∈ J, |P (P (P (z l))) x|) ≤ C at hd
  constructor
  · calc
      _ ≤ ∑ l ∈ J, 8 * (|P (P (z l)) x| + |P (P (P (z l))) x|) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [hV l hl,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
        linarith only [hb,hd]
  · calc
      _ ≤ ∑ l ∈ J, 8 * (|P (z l) x| + 2*|P (P (z l)) x| + |P (P (P (z l))) x|) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [hX' l hl,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (abs_add_le _ _).trans
        apply add_le_add_left
        exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
        linarith only [ha,hb,hd]

end YauGap.Selection
