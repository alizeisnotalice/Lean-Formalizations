module

public import Gap.Endpoint.ActualBaseMarker
public import Gap.Endpoint.ActualCoefficientPointwise

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The genuine base responses have a summable pointwise family at each
fixed order. The constant is preserved under taking any finite sublist. -/
theorem actual_base_response_sum_abs (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 0 < j)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (R : Finset ℕ) :
    let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i) (retainedMaskLabel i)
    ∀ᵐ x ∂weighted ρ, (∑ i ∈ R, |weightedH2Value p (q i) x|) ≤ baseMaskPointwiseBound j := by
  have hk := actualAmplitudeResponse_pointwise hn p h hs dyadicAmplitudeCutoff_smooth
    (fun _ => dyadicAmplitudeCutoff_zero)
    (fun x => abs_le.mpr ⟨by linarith only [(dyadicAmplitudeCutoff_mem_Icc x).1],
      (dyadicAmplitudeCutoff_mem_Icc x).2⟩) hj ha (R.map retainedMaskLabel)
  filter_upwards [hk] with x hx
  simp only [Finset.sum_map] at hx
  exact hx.1.trans (by unfold baseMaskPointwiseBound; gcongr; norm_num)

/-- The actual positive base marker family has bounded overlap on both
the standing-stress law and the volume law. This bound uses only the
fixed order, before choosing the tested phase or the inputs. -/
theorem positiveObstacleMarker_sum (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {s ε θ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hθ : 0 ≤ θ) {j : ℕ} (hj : 0 < j)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (R : Finset ℕ) (up : ℕ → RoundDomain n)
    (hObstacle :
      let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
        (retainedMaskLabel i)
      ∀ i ∈ R, ∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (up i) x-weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) x)
        (obstacleZ p h s ε (up i) x-obstacleZ p h s ε (q i) x) = 0) :
    let F i := positiveObstacleMarker hn p h hs hε θ (up i)
    (∀ i ∈ R, ∀ᵐ x ∂weighted ρ, 0 ≤ F i x) ∧
      (∀ᵐ x ∂weighted ρ, (∑ i ∈ R, F i x) ≤ baseMaskPointwiseBound j) := by
  classical
  let τ := weighted ρ
  let V := weightedH2Value p
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
    (retainedMaskLabel i)
  let G i := Lp.posPart (V (up i)-Lp.const 2 τ (2*θ))
  let P := obstacleValueResolvent hn p h hs (half_pos hε)
  let F i := positiveObstacleMarker hn p h hs hε θ (up i)
  have hG₀ (i : ℕ) : ∀ᵐ x ∂τ, 0 ≤ G i x :=
    (Lp.coeFn_posPart (V (up i)-Lp.const 2 τ (2*θ))).mono fun x hx => hx ▸ le_max_right _ _
  have hBound (i : ℕ) (hi : i ∈ R) : ∀ᵐ x ∂τ, V (up i) x ≤ V (q i) x :=
    obstacle_solution_below hn p h hs.le hε.le (hObstacle i hi)
  have hGle (i : ℕ) (hi : i ∈ R) : ∀ᵐ x ∂τ, G i x ≤ |V (q i) x| := by
    filter_upwards [hBound i hi,Lp.coeFn_posPart (V (up i)-Lp.const 2 τ (2*θ)),
      Lp.coeFn_sub (V (up i)) (Lp.const 2 τ (2*θ)),Lp.coeFn_const 2 τ (2*θ)] with x hU hPos hSub hC
    rw [show G i x = _ from hPos,hSub,Pi.sub_apply,hC]
    exact max_le (by simp only [Function.const_apply]; linarith only [hU,hθ,le_abs_self (V (q i) x)])
      (abs_nonneg _)
  constructor
  · intro i hi
    have hZ : ∀ᵐ x ∂τ, Lp.const 2 τ 0 x ≤ G i x := by
      filter_upwards [hG₀ i,Lp.coeFn_const 2 τ (0:ℝ)] with x hx hC
      rwa [hC]
    have hh := obstacleValueResolvent_mono hn p h hs (half_pos hε) hZ
    rw [obstacleValueResolvent_const hn p h hs (half_pos hε)] at hh
    filter_upwards [hh,Lp.coeFn_const 2 τ (0:ℝ)] with x hx hC
    change Lp.const 2 τ 0 x ≤ F i x at hx
    rwa [hC] at hx
  · let M := baseMaskPointwiseBound j
    have hS : ∀ᵐ x ∂τ, (∑ i ∈ R, G i) x ≤ Lp.const 2 τ M x := by
      filter_upwards [R.eventually_all.mpr hGle,actual_base_response_sum_abs hn p h hs hj ha R,
        Lp.coeFn_fun_finsetSum R G,Lp.coeFn_const 2 τ M] with x hE hB he hC
      rw [hC,he]
      exact (Finset.sum_le_sum hE).trans hB
    have hHm := obstacleValueResolvent_mono hn p h hs (half_pos hε) hS
    rw [obstacleValueResolvent_const hn p h hs (half_pos hε)] at hHm
    change ∀ᵐ x ∂τ, P (∑ i ∈ R, G i) x ≤ Lp.const 2 τ M x at hHm
    rw [map_sum] at hHm
    filter_upwards [hHm,Lp.coeFn_fun_finsetSum R (fun i => P (G i)),Lp.coeFn_const 2 τ M]
      with x hx he hC
    rw [he,hC] at hx
    exact hx

end YauGap.Endpoint
