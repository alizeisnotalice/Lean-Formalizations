module

public import Gap.Endpoint.ScaledMajorantActivationLiteral
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Limit
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- All homogeneous inequalities of the original global majorant survive
division by a positive physical amplitude. This construction never
reapplies the majorant operator to a separately normalized triple. -/
theorem scaled_global_majorant_inputs (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (f g b : SmoothSphereTests n)
    (hfg : weightedH2X p pair.1.continuous s (smoothGraphMap n f) =
      weightedH2Value p (smoothGraphMap n g))
    (hgb : weightedH2X p pair.1.continuous s (smoothGraphMap n g) =
      weightedH2Value p (smoothGraphMap n b)) :
    let M₀ := actualAmplitudeMajorant hn p pair hs (smoothGraphMap n f)
      (smoothGraphMap n g) (smoothGraphMap n b)
    let M := c • M₀
    let f' : SmoothSphereTests n := ⟨c • f.val,(SmoothSphereTests.smooth f).const_smul c⟩
    let g' : SmoothSphereTests n := ⟨c • g.val,(SmoothSphereTests.smooth g).const_smul c⟩
    (∀ᵐ y ∂weighted ρ, 0 ≤ weightedH2Value p M y) ∧
    (∀ᵐ y ∂weighted ρ, -(weightedH2Value p M y) ≤ weightedH2X p pair.1.continuous s M y) ∧
    (∀ᵐ y ∂round n, |f'.val y|+|g'.val y| ≤ roundH2Value M y) ∧
    (∀ᵐ y ∂round n, s*lapS f'.val y = -(ρ y*g'.val y)) ∧
    (weightedH2Value p M =ᵐ[weighted ρ] fun y => c*weightedH2Value p M₀ y) ∧
    (roundH2Value M =ᵐ[round n] fun y => c*roundH2Value M₀ y) := by
  intro M₀ M f' g'
  obtain ⟨hOrder,hX⟩ := actualAmplitudeMajorant_order hn p pair hs
    (smoothGraphMap n f) (smoothGraphMap n g) (smoothGraphMap n b) hfg hgb
  obtain ⟨hMA,hEq⟩ := smooth_chain_activation_charge hn p pair hs f g b hfg hgb
  have hV : weightedH2Value p M =ᵐ[weighted ρ] fun y => c*weightedH2Value p M₀ y := by
    change weightedH2Value p (c • M₀) =ᵐ[weighted ρ] _
    rw [map_smul]
    exact Lp.coeFn_smul c _
  have hR : roundH2Value M =ᵐ[round n] fun y => c*roundH2Value M₀ y := by
    change roundH2Value (c • M₀) =ᵐ[round n] _
    rw [map_smul]
    exact Lp.coeFn_smul c _
  have hX' : weightedH2X p pair.1.continuous s M =ᵐ[weighted ρ] fun y =>
      c*weightedH2X p pair.1.continuous s M₀ y := by
    change weightedH2X p pair.1.continuous s (c • M₀) =ᵐ[weighted ρ] _
    rw [map_smul]
    exact Lp.coeFn_smul c _
  refine ⟨?_,?_,?_,?_,hV,hR⟩
  · filter_upwards [hOrder,hV] with x hx hv
    rw [hv]
    exact mul_nonneg hc.le ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hx)
  · filter_upwards [hX,hX',hV] with x hx hXx hVx
    rw [hXx,hVx]
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left hx hc.le
  · filter_upwards [hMA,hR] with x hx hRx
    change |c*f.val x|+|c*g.val x| ≤ roundH2Value M x
    rw [hRx,abs_mul,abs_mul,abs_of_pos hc,← mul_add]
    exact mul_le_mul_of_nonneg_left hx hc.le
  · filter_upwards [hEq] with x hx
    change s*lapS (c • f.val) x = -(ρ x*(c*g.val x))
    rw [lapS_smul c (SmoothSphereTests.smooth f),Pi.smul_apply,smul_eq_mul]
    calc
      _ = c*(s*lapS f.val x) := by ring
      _ = _ := by rw [hx]; ring

end YauGap.Endpoint
