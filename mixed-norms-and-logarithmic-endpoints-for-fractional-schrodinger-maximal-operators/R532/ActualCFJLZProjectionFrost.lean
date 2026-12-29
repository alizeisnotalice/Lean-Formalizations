module
public import R532.ActualCFJLZProjectionBank

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Case (i) of the actual projection Frostman bound, from source (2.3)
at all physical squares of side ≥1; the rounding of very small
normalized balls is handled by the genuine physical side 1. -/
theorem projection_frost_linear (μ:Measure Plane)[IsFiniteMeasure μ]
    (hGrowth:∀(c:Plane)(l:ℝ),1 ≤ l → μ.real (closedSquare c l) ≤ l)
    (o:Plane){W D δ:ℝ}(hW:0<W)(hD:2 ≤ D)(hδ:0<δ)(hMin:1 ≤ D*δ*W)
    (B:Set Plane)(hB:MeasurableSet B)(y:Plane){r:ℝ}(hr:δ ≤ r):
    normalizedSquareMeasure μ o W B (physicalEuclideanBall y r) ≤ 
      ENNReal.ofReal ((D*W)*r) :=by
  have hr0:=hδ.trans_le hr
  have hD0:0 ≤ D:=by linarith
  let l:=max 1 (2*r*W)
  have hL:1 ≤ l:=le_max_left _ _
  have hPre:MeasurableSet (normalizeSquare o W ⁻¹' physicalEuclideanBall y r):=
    normalizeSquare_measurable _ _ (physicalEuclideanBall_measurable y r)
  unfold normalizedSquareMeasure
  rw [Measure.map_apply (normalizeSquare_measurable _ _) (physicalEuclideanBall_measurable y r),
    Measure.restrict_apply hPre]
  let A:=normalizeSquare o W ⁻¹' physicalEuclideanBall y r∩B
  have hsub:A⊆closedSquare (o.1+W*(y.1-r),o.2+W*(y.2-r)) l:=
    inter_subset_left.trans (normalizedSquareBall_subset o hW hr0 (le_max_right 1 (2*r*W)) y)
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((hGrowth _ _ hL).trans (by
    apply max_le
    · nlinarith only [hMin,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hD0) hW.le]
    · nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hr0.le) hW.le]))

/-- Case (ii): the actual affine normalization of (2.9) in a tile of
side W (in the source W=2K²), including both extreme ball scales. -/
theorem projection_frost_dimension (μ:Measure Plane)[IsFiniteMeasure μ]
    (o₀ o:Plane){K W D δ d C:ℝ}(hK:2 ≤ K)(hW:0<W)(hD:0<D)(hδ:0<δ)
    (hMin:1/K ≤ D*δ)(hWidth:2*W/K^2 ≤ D)(hd:0 ≤ d)(hC:0 ≤ C)
    (E B:Set Plane)(hE:MeasurableSet E)(hB:MeasurableSet B)(hBE:B⊆E)
    (hSub:E⊆halfOpenSquare o₀ (K^2))
    (hGrowth:∀c l,K ≤ l → l ≤ K^2 → μ.real (E∩closedSquare c l) ≤ C*(l/K^2)^d)
    (y:Plane){r:ℝ}(hr:δ ≤ r):
    normalizedSquareMeasure μ o W B (physicalEuclideanBall y r) ≤ ENNReal.ofReal ((C*D^d)*r^d) :=by
  have hr0:=hδ.trans_le hr
  have hK0:0<K:=by linarith
  have hK2:0<K^2:=sq_pos_of_pos hK0
  have hPre:MeasurableSet (normalizeSquare o W ⁻¹' physicalEuclideanBall y r):=
    normalizeSquare_measurable _ _ (physicalEuclideanBall_measurable y r)
  unfold normalizedSquareMeasure
  rw [Measure.map_apply (normalizeSquare_measurable _ _) (physicalEuclideanBall_measurable y r),
    Measure.restrict_apply hPre]
  let A:=normalizeSquare o W ⁻¹' physicalEuclideanBall y r∩B
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  change μ.real A ≤ _
  rw [mul_assoc,←Real.mul_rpow hD.le hr0.le]
  have hCE:μ.real E ≤ C:=by
    have HH:=hGrowth o₀ (K^2) (by nlinarith) le_rfl
    have hh:E⊆closedSquare o₀ (K^2):=hSub.trans (by intro z hz;exact ⟨⟨hz.1.1,hz.1.2.le⟩,⟨hz.2.1,hz.2.2.le⟩⟩)
    rw [inter_eq_self_of_subset_left hh,div_self hK2.ne',Real.one_rpow,mul_one] at HH
    exact HH
  by_cases hLarge:1 ≤ D*r
  · exact (measureReal_mono (inter_subset_right.trans hBE : A⊆E) (measure_ne_top _ _)).trans
      (hCE.trans (by nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_rpow hLarge hd) hC]))
  · let l:=max K (2*r*W)
    have hl:K ≤ l:=le_max_left _ _
    have hD':2*W ≤ D*K^2:=(div_le_iff₀ hK2).mp hWidth
    have hL:l/K^2 ≤ D*r:=by
      apply (div_le_iff₀ hK2).mpr
      apply max_le
      · have H:=mul_le_mul_of_nonneg_right (hMin.trans (mul_le_mul_of_nonneg_left hr hD.le)) hK2.le
        rw [show (1/K)*K^2=K by field_simp] at H
        exact H
      · nlinarith only [mul_le_mul_of_nonneg_right hD' hr0.le]
    have hl':l ≤ K^2:=by simpa using (div_le_iff₀ hK2).mp (hL.trans (le_of_not_ge hLarge))
    have hc:=normalizedSquareBall_subset o hW hr0 (le_max_right K (2*r*W)) y
    let c:Plane:=(o.1+W*(y.1-r),o.2+W*(y.2-r))
    have hsub:A⊆E∩closedSquare c l:=fun z hz=>⟨hBE hz.2,hc hz.1⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((hGrowth c l hl hl').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (hK0.le.trans hl) hK2.le) hL hd) hC))

end R532.CFJLZSelection
