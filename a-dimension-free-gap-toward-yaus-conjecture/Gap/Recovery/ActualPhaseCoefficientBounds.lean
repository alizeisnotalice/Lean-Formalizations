module
public import Gap.Recovery.ActualPhaseCoefficientPreinputs
public import Gap.Recovery.PhysicalSignedResolventLaplacian

@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Recovery InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0<s} {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}
namespace CommonOrderObstacleFamily
variable (O : CommonOrderObstacleFamily hn p pair hs ha L)

def coefficientFixedBound (j : ℕ) : ℝ := max 1 (baseMaskPointwiseBound j)
def coefficientFixedLapBound (L : NNReal) (j : ℕ) : ℝ :=
  2*coefficientFixedBound j/((coefficientOrderParameters L j).ε/2)

theorem coefficientFixedBound_pos (j : ℕ) : 1≤coefficientFixedBound j := le_max_left _ _
theorem coefficientFixedLapBound_nonneg (L : NNReal) (j : ℕ) : 0≤coefficientFixedLapBound L j :=
  div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (coefficientFixedBound_pos j))) (half_pos (coefficientOrderParameters L j).ε_pos).le

theorem input_G_abs_le (p : RoundDensityBounds ρ) (U : PhysicalCoefficientInput ρ) {B : ℝ}
    (hU : ∀ᵐ x ∂round n,|U.g x|≤B) : ∀ᵐ x ∂weighted ρ,|U.G x|≤B := by
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.weighted_le) hU,U.hG] with x hx he
  rw [he]
  exact hx

theorem tailInput_nonneg (j i : ℕ) (x : Amb n) : 0≤(O.tailInput j i).g x := by
  change 0≤(∑ d∈Finset.Ico ((j+1)/2) (O.N j),(O.pairInput j (i+d)).g) x
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun d _=>O.pair_nonneg j (i+d) x

theorem coefficient_domain_bounds {j : ℕ} (hj : 0<j)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) (i : ℕ) :
    let B := coefficientFixedBound j
    let D := coefficientFixedLapBound L j
    (∀ᵐ x ∂round n,|roundH2Value (O.signedDomain j i) x|≤B ∧
      |roundH2D n (O.signedDomain j i) x|≤D*ρ x/s) ∧
    (∀ᵐ x ∂round n,roundH2Value (O.tailDomain j i) x∈Icc 0 B ∧
      |roundH2D n (O.tailDomain j i) x|≤D*ρ x/s) := by
  intro B D
  let ε := (coefficientOrderParameters L j).ε/2
  have hε : 0<ε := half_pos (coefficientOrderParameters L j).ε_pos
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hS := input_G_abs_le p (B:=B) (O.signedInput j i) ((O.signed_bound hj hZero i).mono fun _ hx=>hx.trans (le_max_right (1:ℝ) _))
  have hTailAbs := input_G_abs_le p (B:=B) (O.tailInput j i) ((O.tail_bound hj hZero i).mono fun x hx=>hx.trans (le_max_right (1:ℝ) _))
  have hTail : ∀ᵐ x ∂weighted ρ,(O.tailInput j i).G x∈Icc 0 B := by
    filter_upwards [hTailAbs,(O.tailInput j i).hG] with x hx he
    have hn := O.tailInput_nonneg j i x
    rw [← he] at hn
    exact ⟨hn,(le_abs_self _).trans hx⟩
  have hSD := (actual_signed_resolvent_bounded_laplacian hn p pair hs hε (O.signedInput j i).G hS).2
  have hTD := (actual_resolvent_bounded_laplacian hn p pair hs hε (O.tailInput j i).G hTail).2
  refine ⟨?_,?_⟩
  · filter_upwards [hSD] with x hx
    change |roundH2Value (O.signedDomain j i) x|≤B ∧ |-roundH2D n (O.signedDomain j i) x|≤D*ρ x/s at hx
    exact ⟨hx.1,by simpa only [abs_neg] using hx.2⟩
  · filter_upwards [hTD,round_support n] with x hx hR
    change roundH2Value (O.tailDomain j i) x∈Icc 0 B ∧ |-roundH2D n (O.tailDomain j i) x|≤(B/ε)*ρ x/s at hx
    have hρ := (pair.2.2.2 x hR).1
    have hB : 0≤B := zero_le_one.trans (coefficientFixedBound_pos j)
    have hL : (B/ε)*ρ x/s≤D*ρ x/s := by
      unfold D coefficientFixedLapBound
      change (B/ε)*ρ x/s≤(2*B/ε)*ρ x/s
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [hB]) hε.le) hρ.le) hs.le
    exact ⟨hx.1,(by simpa only [abs_neg] using hx.2 : |roundH2D n (O.tailDomain j i) x|≤(B/ε)*ρ x/s).trans hL⟩

end CommonOrderObstacleFamily
end YauGap.Endpoint
