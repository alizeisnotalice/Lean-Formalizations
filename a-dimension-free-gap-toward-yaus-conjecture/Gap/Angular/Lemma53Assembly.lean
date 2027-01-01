module

public import Gap.Angular.SmoothMaskRepresentative

open MeasureTheory Filter Set
open scoped ContDiff Topology

@[expose] public section

namespace YauGap.Endpoint

open YauGap.Geometry YauGap.Moving YauGap.Selection

theorem chosen_graphClipNorm_eventually_bounded (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ i, RoundDensityBounds (I i).ρ) :
    ∀ᶠ i in atTop, (graphClipNorm (p i) (I i).pair (r.s i)
      (smoothGraphMap (I i).dim ⟨r.a i,(r.smooth i).2.1⟩))^2 ≤ 3 := by
  let E i := energy (weighted (I i).ρ) (I i).A (r.a i)
  let V i := r.s i * roundGradSq (I i).dim (r.a i)
  let d i := defectFormValue (weighted (I i).ρ) (I i).A (r.a i)
  have hEn (i : ℕ) : E i = d i + 1/2 := by
    have he := (I i).pair.2.2.1.variance_eq (r.smooth i).2.1.continuous
    rw [(r.centered i).2.1,r.unit_mass i] at he
    norm_num at he
    have hEq : d i = E i - (1/2) := by simp [d,defectFormValue,E,he]
    linarith only [hEq]
  have hD := (selected_response_defects_tendsto I r).2.1
  have hV := selected_central_gradient_tendsto I r
  have hEV : Tendsto (fun i ↦ 1+E i+V i) atTop (𝓝 (5/2)) := by
    simp_rw [hEn]
    have h := ((tendsto_const_nhds (x := (1:ℝ))).add (hD.add
      (tendsto_const_nhds (x := (1/2:ℝ))))).add hV
    norm_num at h ⊢
    exact h
  filter_upwards [hEV.eventually_le_const (by norm_num : (5/2:ℝ)<3)] with i hi
  have hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
  change (graphClipNorm (p i) (I i).pair (r.s i)
    (smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.a i) (r.smooth i).2.1))^2 ≤ 3
  have hNon : 0 ≤ massSq (weighted (I i).ρ) (r.a i) + E i + V i := by
    rw [r.unit_mass i]
    exact add_nonneg (add_nonneg zero_le_one ((I i).pair.2.2.1.energy_nonneg _))
      (mul_nonneg (r.scale_pos i).le (integral_nonneg fun _ ↦ sq_nonneg _))
  rw [graphClipNorm_smooth hn (p i) (I i).pair (r.s i) (r.smooth i).2.1,smoothFormNorm,
    Real.sq_sqrt hNon,r.unit_mass i]
  exact hi

/-- Lemma 5.3 for the selected test sequence. A single scalar cutoff and
numerical constants work before the input sequence, the dimensions, and the mask width.
All costs are stated for the literal physical weighted resolvent. -/
theorem lemma_5_3 :
    let χ := dyadicAmplitudeCutoff
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ContDiff ℝ ∞ χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x, |x| ≤ 1 → χ x = 1) ∧
      ∀ (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
        (p : ∀ i, RoundDensityBounds (I i).ρ) (j : ℕ) (hj : 2 ≤ j),
      let _ (i : ℕ) : IsProbabilityMeasure (weighted (I i).ρ) := (I i).pair.2.2.1.1
      let npos (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
      let z i l := amplitudeMaskGraph dyadicAmplitudeCutoff_smooth
        (fun _ hx ↦ dyadicAmplitudeCutoff_zero hx) (by omega : 0 < j) l (r.smooth i).2.1
      let P i := graphPhysicalP (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i)
      let y i l := actualAmplitudePredecessor (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
      let q i l := actualAmplitudeResponse (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
      let xq i l := actualAmplitudeSecondResponse (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
      let V i := weightedH2Value (p i)
      let X i := weightedH2X (p i) (I i).pair.1.continuous (r.s i)
      let N i := graphClipNorm (p i) (I i).pair (r.s i)
      let err i l := (N i (amplitudeScale l • q i l-z i l))^2
      let defc i l := (amplitudeScale l)^2*physicalGraphDefect (p i) (I i).pair (q i l) (q i l)
      (∀ i l, X i (y i l) = V i (q i l) ∧ V i (xq i l) = X i (q i l)) ∧
      (∀ i, Summable (err i) ∧ Summable (defc i)) ∧
      (limsup (fun i ↦ ∑' l, err i l) atTop + limsup (fun i ↦ ∑' l, defc i l) atTop ≤ C/j) ∧
      (∀ i, ∃ Q : ℤ → Amb (I i).dim → ℝ, ∃ hQ : ∀ l, ContDiff ℝ ∞ (Q l),
        (∀ l, smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (Q l) (hQ l) = q i l) ∧
        ∀ x, ‖x‖ = Real.sqrt (I i).dim →
          Summable (fun l ↦ |Q l x|) ∧ Summable (fun l ↦ |Xop (r.s i) (I i).ρ (Q l) x|) ∧
          (∑' l, |Q l x|) ≤ 16*(4*(j:ℝ)+1)*2^(2*(j:ℝ)) ∧
          (∑' l, |Xop (r.s i) (I i).ρ (Q l) x|) ≤ 32*(4*(j:ℝ)+1)*2^(2*(j:ℝ))) ∧
      ∀ᶠ i in atTop, (∀ S : Finset ℤ,
        (∑ l ∈ S, (amplitudeScale l)^2*amplitudePredecessorBudget (p i) (I i).pair (r.s i)
          (y i l) (q i l) (xq i l)) ≤ 1344*D*j) ∧
        (∀ (S : Finset ℤ) (T : Finset ℕ) (c : ℕ → ℝ),
          (∑ l ∈ S, (N i (∑ k ∈ T, c k • ((P i)^[k]) (z i l)))^2) ≤
            (∑ k ∈ T, |c k|)^2*D*j) := by
  obtain ⟨L,hL⟩ := dyadicAmplitudeCutoff_lipschitz
  let C := ((74*65+(441+64)*(9/2))*5*(L : ℝ)^2/(Real.log 2)^2)
  let D := 6*(5+5*(L : ℝ)^2/(Real.log 2)^2)
  refine ⟨C,D,by unfold C; positivity,by unfold D; positivity,
    dyadicAmplitudeCutoff_smooth,dyadicAmplitudeCutoff_mem_Icc,
    fun _ ↦ dyadicAmplitudeCutoff_one,?_⟩
  intro I B r p j hj
  let χ := dyadicAmplitudeCutoff
  have hχ := dyadicAmplitudeCutoff_smooth
  have hsupp (x : ℝ) : 2 < |x| → χ x = 0 := dyadicAmplitudeCutoff_zero
  have hc (x : ℝ) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (dyadicAmplitudeCutoff_mem_Icc x).1]
    exact (dyadicAmplitudeCutoff_mem_Icc x).2
  have hj₀ : 0 < j := by omega
  let npos (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
  have hLim := selected_dyadic_masks_limsup I r p hχ hL hsupp hc hj₀
  refine ⟨?_,hLim.1,hLim.2,?_,?_⟩
  · intro i l
    let z := amplitudeMaskGraph hχ hsupp hj₀ l (r.smooth i).2.1
    exact ⟨actualAmplitudeResponse_eq_X_predecessor (npos i) (p i) (I i).pair.1.continuous
      (r.scale_pos i) z l,actualAmplitudeSecondResponse_value (npos i) (p i)
      (I i).pair.1.continuous (r.scale_pos i) z l⟩
  · intro i
    simpa only [← mul_assoc] using actualAmplitudeResponse_smooth_pointwise (npos i) (p i) (I i).pair
      (r.scale_pos i) hχ hsupp hc hj₀ (r.smooth i).2.1
  · filter_upwards [chosen_graphClipNorm_eventually_bounded I r p] with i hi
    let A₀ := 5*(L : ℝ)^2/(Real.log 2)^2
    have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
    have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj₀
    have hDiv : 5*(L : ℝ)^2/(j*(Real.log 2)^2) ≤ A₀ * j := by
      rw [mul_comm (j : ℝ),← div_div]
      change A₀/(j:ℝ) ≤ A₀*j
      exact (div_le_self hA₀ hj₁).trans (le_mul_of_one_le_right hA₀ hj₁)
    have hSize : 2*(4*(j:ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)) ≤ 2*(5+A₀)*j := by
      nlinarith only [hj₁,hDiv]
    let K := (graphClipNorm (p i) (I i).pair (r.s i)
      (smoothGraphMap (I i).dim ⟨r.a i,(r.smooth i).2.1⟩))^2
    have hScale : 2*(5+A₀)*(j:ℝ)*K ≤ D*j := by
      calc
        _ ≤ 2*(5+A₀)*(j:ℝ)*3 := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = D*j := by unfold D A₀; ring
    constructor
    · intro S
      have he := (dyadic_masks_weighted_budgets (npos i) (p i) (I i).pair (r.scale_pos i)
        hχ hL hsupp hc hj₀ S (r.smooth i).2.1).1
      have he' := he.trans (mul_le_mul_of_nonneg_left hScale (by norm_num : (0:ℝ) ≤ 1344))
      convert he' using 1; ring
    · intro S T c
      let z l := amplitudeMaskGraph hχ hsupp hj₀ l (r.smooth i).2.1
      let N := graphClipNorm (p i) (I i).pair (r.s i)
      let P := graphPhysicalP (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i)
      have hS : (∑ l ∈ S, (N (z l))^2) ≤ D*j := by
        refine (smooth_dyadic_mask_form_sum (npos i) (p i) (I i).pair (r.scale_pos i).le
          hχ hL hsupp hc hj₀ S (r.smooth i).2.1).trans ?_
        exact (mul_le_mul_of_nonneg_right hSize (sq_nonneg _)).trans hScale
      change (∑ l ∈ S, (N (∑ k ∈ T, c k • (P^[k]) (z l)))^2) ≤ _
      calc
        _ ≤ ∑ l ∈ S, (∑ k ∈ T, |c k|)^2*(N (z l))^2 := by
          apply Finset.sum_le_sum
          intro l _
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (graphClipNorm_resolvent_polynomial (npos i) (p i) (I i).pair (r.scale_pos i) T c (z l)) 2
        _ ≤ _ := by
          rw [← Finset.mul_sum,mul_assoc]
          exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)

end YauGap.Endpoint
