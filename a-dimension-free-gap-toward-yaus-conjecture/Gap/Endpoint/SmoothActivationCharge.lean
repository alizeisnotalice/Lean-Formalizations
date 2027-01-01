module

public import Gap.Endpoint.WeakMarkerLaplacian
public import Gap.Selection.WeightedSmoothGraph
public import Gap.Angular.ActualClippingMajorant

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Limit
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The normalized smooth amplitude and charge occurring in the physical
activation are those of the same closed weak X chain. -/
theorem smooth_chain_activation_charge (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    (f g b : SmoothSphereTests n)
    (hfg : weightedH2X p h.1.continuous s (smoothGraphMap n f) = weightedH2Value p (smoothGraphMap n g))
    (hgb : weightedH2X p h.1.continuous s (smoothGraphMap n g) = weightedH2Value p (smoothGraphMap n b)) :
    let M := actualAmplitudeMajorant hn p h hs (smoothGraphMap n f) (smoothGraphMap n g) (smoothGraphMap n b)
    (∀ᵐ y ∂round n, |f.val y|+|g.val y| ≤ roundH2Value M y) ∧
    (∀ᵐ y ∂round n, s*lapS f.val y = -(ρ y*g.val y)) := by
  let F := smoothGraphMap n f
  let X := weightedH2X p h.1.continuous s F
  let M := actualAmplitudeMajorant hn p h hs F (smoothGraphMap n g) (smoothGraphMap n b)
  let Xg := weightedH2Value p (smoothGraphMap n g)
  let Xf := weightedH2Value p F
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hfV : Xf =ᵐ[round n] f.val := hAC.ae_le (weightedH2Value_smooth_ae p (SmoothSphereTests.smooth f))
  have hgV : Xg =ᵐ[round n] g.val := hAC.ae_le (weightedH2Value_smooth_ae p (SmoothSphereTests.smooth g))
  have hRg : roundH2D n F =ᵐ[round n] fun y => -lapS f.val y := roundH2D_smooth_ae (SmoothSphereTests.smooth f)
  have hMajor := (actualAmplitudeMajorant_order hn p h hs F (smoothGraphMap n g) (smoothGraphMap n b) hfg hgb).1
  constructor
  · filter_upwards [hfV,hgV,hAC.ae_le hMajor,hAC.ae_le (p.volumeToWeighted_ae (roundH2Value M))]
      with y hfY hgY hMY hR
    change |Xf y|+|Xg y| ≤ weightedH2Value p M y at hMY
    change weightedH2Value p M y = roundH2Value M y at hR
    rw [hfY,hgY,hR] at hMY
    exact hMY
  · filter_upwards [hRg,hgV,weightedH2X_volume_charge p h s F] with y hfY hgY hQ
    change ρ y*X y = s*roundH2D n F y at hQ
    have he : X = Xg := hfg
    rw [he,hgY,hfY,mul_neg] at hQ
    exact (eq_neg_of_add_eq_zero_left (by linarith only [hQ]))

end YauGap.Endpoint
