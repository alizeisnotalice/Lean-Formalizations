module

public import Gap.Endpoint.TailResolvedForm
public import Gap.Endpoint.DyadicTailBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def resolvedClippedInput (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)]
    (c : ℝ) (u : RoundDomain n) : Lp ℝ 2 (weighted ρ) :=
  Lp.posPart (weightedH2Value p u-Lp.const 2 (weighted ρ) c)

private theorem resolvedClippedInput_nonneg (p : RoundDensityBounds ρ)
    [IsFiniteMeasure (weighted ρ)] (c : ℝ) (u : RoundDomain n) :
    ∀ᵐ x ∂weighted ρ, 0 ≤ resolvedClippedInput p c u x :=
  (Lp.coeFn_posPart _).mono (fun _ h => h.symm ▸ le_max_right _ _)

/-- (10.5)'s pre-resolvent tail is the sum of the two nonnegative clipped
parts at each higher label. The two parts are disjoint for the paired
obstacles and their sum is the absolute value of the signed truncation. -/
def physicalTailMarker (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {r : ℝ} (hr : 0 < r) (c : ℝ)
    (D : Finset ℕ) (up un : ℕ → RoundDomain n) (i : ℕ) : RoundDomain n :=
  (weightedGraphShift hn p h.1.continuous hr).symm
    (∑ d ∈ D, (resolvedClippedInput p c (up (i+d))+resolvedClippedInput p c (un (i+d))))

/-- Positivity of the actual weight resolvent prevents any truly large
amplitude retained in the tail from producing a spurious coefficient. -/
theorem actual_tail_marker_dominates (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {r c : ℝ} (hr : 0 < r)
    (D : Finset ℕ) (up un : ℕ → RoundDomain n) (i : ℕ) {d : ℕ} (hd : d ∈ D) :
    let P := weightedPhysicalResolvent hn p h.1.continuous hr
    let G j := resolvedClippedInput p c (up j)-resolvedClippedInput p c (un j)
    ∀ᵐ x ∂weighted ρ, |P (G (i+d)) x| ≤ weightedH2Value p (physicalTailMarker hn p h hr c D up un i) x := by
  dsimp only
  let P := weightedPhysicalResolvent hn p h.1.continuous hr
  let Gp j := resolvedClippedInput p c (up j)
  let Gn j := resolvedClippedInput p c (un j)
  let G j := Gp j-Gn j
  let F j := Gp (i+j)+Gn (i+j)
  let H := ∑ j ∈ D, F j
  have hComp : ∀ᵐ x ∂weighted ρ, ∀ j ∈ D, F j x = Gp (i+j) x+Gn (i+j) x :=
    (ae_ball_iff D.finite_toSet.countable).mpr fun j _ => Lp.coeFn_add (Gp (i+j)) (Gn (i+j))
  have hNon : ∀ᵐ x ∂weighted ρ, ∀ j ∈ D, 0 ≤ Gp (i+j) x ∧ 0 ≤ Gn (i+j) x :=
    (ae_ball_iff D.finite_toSet.countable).mpr fun j _ =>
       (resolvedClippedInput_nonneg p c (up (i+j))).and (resolvedClippedInput_nonneg p c (un (i+j)))
  have hDom : ∀ᵐ x ∂weighted ρ, |G (i+d) x| ≤ H x := by
    filter_upwards [hComp,hNon,Lp.coeFn_finsetSum D F,Lp.coeFn_sub (Gp (i+d)) (Gn (i+d))]
      with x hcomp hnon hsum hdiff
    change |(Gp (i+d)-Gn (i+d)) x| ≤ _
    rw [hdiff,Pi.sub_apply,hsum]
    rw [Finset.sum_apply]
    calc
      _ ≤ F d x := by
        rw [hcomp d hd]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hnon d hd).1,abs_of_nonneg (hnon d hd).2])
      _ ≤ _ := by
        apply Finset.single_le_sum (f := fun j => F j x) _ hd
        intro j hj
        rw [hcomp j hj]
        exact add_nonneg (hnon j hj).1 (hnon j hj).2
  have hUpper := weightedPhysicalResolvent_mono_ae hn p h hr (hDom.mono fun _ hx => (le_abs_self _).trans hx)
  have hNeg : ∀ᵐ x ∂weighted ρ, (-(G (i+d))) x ≤ H x := by
    filter_upwards [hDom,Lp.coeFn_neg (G (i+d))] with x hx he
    exact he ▸ (neg_le_abs _).trans hx
  have hLower := weightedPhysicalResolvent_mono_ae hn p h hr hNeg
  change ∀ᵐ x ∂weighted ρ, P (-(G (i+d))) x ≤ P H x at hLower
  rw [map_neg] at hLower
  change ∀ᵐ x ∂weighted ρ, |P (G (i+d)) x| ≤ P H x
  filter_upwards [hUpper,hLower,Lp.coeFn_neg (P (G (i+d)))] with x hu hl he
  rw [he,Pi.neg_apply] at hl
  exact abs_le.mpr ⟨by simpa only [neg_neg] using neg_le_neg hl,hu⟩

/-- The weak physical tail satisfies the dyadic form bound with the
square of the exponentially small shift factor. -/
theorem actual_tail_marker_form_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {s r c : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hc : 0 ≤ c)
    (I D : Finset ℕ) (m : ℕ) (hD : ∀ d ∈ D, m ≤ d)
    (up un : ℕ → RoundDomain n) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ J : Finset ℕ, (∑ l ∈ J, ((amplitudeLevel l) *
      (graphClipNorm p h s (up l)+graphClipNorm p h s (un l)))^2) ≤ B) :
    (∑ i ∈ I, (amplitudeLevel i)^2*(graphClipNorm p h s (physicalTailMarker hn p h hr c D up un i))^2) ≤
      (2*(1/2 : ℝ)^m)^2 * B := by
  let P := (weightedGraphShift hn p h.1.continuous hr).symm
  let N := graphClipSeminorm hn p h hs
  let Gp j := resolvedClippedInput p c (up j)
  let Gn j := resolvedClippedInput p c (un j)
  let F j := amplitudeLevel j*(N (up j)+N (un j))
  have hG (i d : ℕ) : N (P (Gp (i+d)+Gn (i+d))) ≤ N (up (i+d))+N (un (i+d)) := by
    rw [map_add]
    exact (map_add_le_add N _ _).trans (add_le_add
      (graphClipNorm_tail_positive_resolvent hn p h hs hr hc _) (graphClipNorm_tail_positive_resolvent hn p h hs hr hc _))
  have hTail (i : ℕ) : N (physicalTailMarker hn p h hr c D up un i) ≤
      ∑ d ∈ D, (N (up (i+d))+N (un (i+d))) := by
    change N (P (∑ d ∈ D, (Gp (i+d)+Gn (i+d)))) ≤ _
    rw [map_sum]
    classical
    induction D using Finset.induction_on with
    | empty => simp
    | insert d E hd hE =>
      rw [Finset.sum_insert hd,Finset.sum_insert hd]
      exact (map_add_le_add N _ _).trans (add_le_add (hG i d) (hE fun j hj => hD j (Finset.mem_insert_of_mem hj)))
  calc
    _ ≤ ∑ i ∈ I, (∑ d ∈ D, (1/2:ℝ)^d * F (i+d))^2 := by
      apply Finset.sum_le_sum
      intro i _
      change (amplitudeLevel i)^2*(N (physicalTailMarker hn p h hr c D up un i))^2 ≤ _
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (amplitudeLevel_pos i).le (apply_nonneg N _))
      calc
        _ ≤ amplitudeLevel i*(∑ d ∈ D, (N (up (i+d))+N (un (i+d)))) :=
          mul_le_mul_of_nonneg_left (hTail i) (amplitudeLevel_pos i).le
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          unfold F
          rw [← mul_assoc,← amplitudeLevel_add_shift]
    _ ≤ _ := finite_dyadic_tail_square_le I D m hD F hB hF

end YauGap.Endpoint
