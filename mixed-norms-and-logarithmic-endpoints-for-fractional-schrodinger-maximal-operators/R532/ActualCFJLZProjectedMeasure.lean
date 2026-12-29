module
public import R532.ActualCFJLZSpatialOverlap

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology

def actualProjectionMeasure (μ:Measure Plane)(E:Set Plane)(v S k:ℝ)(Q:GridIndex):Measure Plane:=
  (μ.restrict (E∩projectionMap v S ⁻¹' gridSquare (0,0) (k^2) Q)).map (projectionMap v S)

theorem actualProjectionMeasure_apply (μ:Measure Plane)(E:Set Plane)(hE:MeasurableSet E)(v S k:ℝ)(Q:GridIndex)
    (A:Set Plane)(hA:MeasurableSet A):
    actualProjectionMeasure μ E v S k Q A=μ (E∩projectionMap v S ⁻¹' (gridSquare (0,0) (k^2) Q∩A)):=by
  unfold actualProjectionMeasure
  rw [Measure.map_apply (projectionMap_measurable _ _) hA,
    Measure.restrict_apply ((projectionMap_measurable _ _) hA)]
  congr 1
  ext z
  constructor
  · rintro ⟨hA,hE,hQ⟩
    exact ⟨hE,hQ,hA⟩
  · rintro ⟨hE,hQ,hA⟩
    exact ⟨hA,hE,hQ⟩

theorem projection_square_inter_subset {v S k r:ℝ}(hS:0<S)(hk:0 ≤ k)(hr:0 ≤ r)
    (Q:GridIndex)(a z:Plane)
    (hz:projectionMap v S z ∈ gridSquare (0,0) (k^2) Q∩closedSquare a r):
    projectionMap v S ⁻¹' (gridSquare (0,0) (k^2) Q∩closedSquare a r)⊆
      projectionBox v S (min r (k^2)) z:=by
  intro w hw
  rw [projectionBox_preimage _ hS]
  change projectionMap v S w ∈ (Icc ((projectionMap v S z).1-min r (k^2)) ((projectionMap v S z).1+min r (k^2)) ×ˢ Icc ((projectionMap v S z).2-min r (k^2)) ((projectionMap v S z).2+min r (k^2)))
  rcases hz with ⟨hzQ,hzA⟩
  rcases hw with ⟨hwQ,hwA⟩
  let x:=projectionMap v S w
  let y:=projectionMap v S z
  have hA₁:|x.1-y.1| ≤ r:=abs_le.mpr ⟨by linarith [hwA.1.1,hzA.1.2],by linarith [hwA.1.2,hzA.1.1]⟩
  have hA₂:|x.2-y.2| ≤ r:=abs_le.mpr ⟨by linarith [hwA.2.1,hzA.2.2],by linarith [hwA.2.2,hzA.2.1]⟩
  have hQ₁:|x.1-y.1| ≤ k^2:=abs_le.mpr ⟨by linarith [hwQ.1.1,hzQ.1.2],by linarith [hwQ.1.2,hzQ.1.1]⟩
  have hQ₂:|x.2-y.2| ≤ k^2:=abs_le.mpr ⟨by linarith [hwQ.2.1,hzQ.2.2],by linarith [hwQ.2.2,hzQ.2.1]⟩
  have h1:=abs_le.mp (le_min hA₁ hQ₁)
  have h2:=abs_le.mp (le_min hA₂ hQ₂)
  exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩

/-- After genuine restriction to the half-retained pair set, the measure
on a true rescaled tile has exactly the smaller-scale linear growth
and secondary mass bound. No extra Frostman hypothesis is added. -/
theorem actualProjectionMeasure_growth (μ:Measure Plane)[IsFiniteMeasure μ]
    (E R:Set Plane)(hE:MeasurableSet E)(hR:MeasurableSet R)(hRE:R⊆E)
    (v:ℝ){S k B₁ B₂:ℝ}(hS:0<S)(hk:1 ≤ k)(hB₁:0 ≤ B₁)(hB₂:0 ≤ B₂)
    (hRet:∀z ∈ R,(∀r,1 ≤ r → r ≤ 2*k^2 → (μ.restrict E).real (projectionBox v S r z) ≤ 2*B₁*r)∧
       (μ.restrict E).real (projectionBox v S (2*k^2) z) ≤ B₂)
    (Q:GridIndex):
    (∀a r,1 ≤ r → (actualProjectionMeasure μ R v S k Q).real (closedSquare a r) ≤ 2*B₁*min r (k^2))∧
      (actualProjectionMeasure μ R v S k Q).real univ ≤ B₂:=by
  let σ:=actualProjectionMeasure μ R v S k Q
  constructor
  · intro a r hr
    let T:=R∩projectionMap v S ⁻¹' (gridSquare (0,0) (k^2) Q∩closedSquare a r)
    have hMass:σ.real (closedSquare a r)=μ.real T:=by
      unfold Measure.real σ T
      rw [actualProjectionMeasure_apply μ R hR _ _ _ _ _ (closedSquare_measurable _ _)]
    rw [hMass]
    by_cases hT:T.Nonempty
    · obtain ⟨z,hz⟩:=hT
      have H:=projection_square_inter_subset hS (by linarith:0 ≤ k) (by linarith:0 ≤ r) Q a z hz.2
      have hsub:T⊆projectionBox v S (min r (k^2)) z∩E:=
        fun y hy=>⟨H hy.2,hRE hy.1⟩
      have hmin:1 ≤ min r (k^2):=le_min hr (one_le_pow₀ hk)
      have hmin':min r (k^2) ≤ 2*k^2:=by
        have H:=min_le_right r (k^2)
        linarith [sq_nonneg k]
      have hBound:μ.real T ≤ (μ.restrict E).real (projectionBox v S (min r (k^2)) z):=by
        unfold Measure.real
        rw [Measure.restrict_apply (projectionBox_measurable _ _ _ _)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      exact hBound.trans ((hRet z hz.1).1 _ hmin hmin')
    · rw [Set.not_nonempty_iff_eq_empty.mp hT,measureReal_empty]
      positivity [show 0 ≤ min r (k^2) from (show 0 ≤ (1:ℝ) by norm_num).trans (le_min hr (one_le_pow₀ hk))]
  · let T:=R∩projectionMap v S ⁻¹' gridSquare (0,0) (k^2) Q
    have hMass:σ.real univ=μ.real T:=by
      unfold Measure.real σ T
      rw [actualProjectionMeasure_apply μ R hR _ _ _ _ _ MeasurableSet.univ,Set.inter_univ]
    rw [hMass]
    by_cases hT:T.Nonempty
    · obtain ⟨z,hz⟩:=hT
      have hSub:T⊆projectionBox v S (2*k^2) z∩E:=by
        intro y hy
        refine ⟨?_,hRE hy.1⟩
        rw [projectionBox_preimage _ hS]
        let x:=projectionMap v S y
        let w:=projectionMap v S z
        exact ⟨⟨by linarith [hy.2.1.1,hz.2.1.2,sq_nonneg k],by linarith [hy.2.1.2,hz.2.1.1,sq_nonneg k]⟩,
          ⟨by linarith [hy.2.2.1,hz.2.2.2,sq_nonneg k],by linarith [hy.2.2.2,hz.2.2.1,sq_nonneg k]⟩⟩
      have hBound:μ.real T ≤ (μ.restrict E).real (projectionBox v S (2*k^2) z):=by
        unfold Measure.real
        rw [Measure.restrict_apply (projectionBox_measurable _ _ _ _)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)
      exact hBound.trans ((hRet z hz.1).2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hT,measureReal_empty]
      exact hB₂

end R532.CFJLZSelection
