module
public import R532.ActualCFJLZNormalizeSquare

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Actual restriction and image normalization of (2.9), including the
lower end down to c/H and the upper end r about 1. -/
theorem normalizedSquare_frostman (μ:Measure Plane)[IsFiniteMeasure μ]
    (o:Plane){K H D d C:ℝ}(hK:2≤K)(hH:0<H)(hHK:H≤K)(hD:2≤D)(hd:0≤d)(hC:0≤C)
    (E B:Set Plane)(hE:MeasurableSet E)(hB:MeasurableSet B)
    (hBE:B⊆E)(hEsub:E⊆halfOpenSquare o (K^2))
    (hGrowth:∀c l,K≤l→l≤K^2→μ.real (E∩closedSquare c l)≤C*(l/K^2)^d)
    (y:Plane){r:ℝ}(hr:1/H≤D*r)(hr1:r≤1):
    normalizedSquareMeasure μ o (K^2) B (physicalEuclideanBall y r)≤
      ENNReal.ofReal ((C*D^d)*r^d) :=by
  have hK0:0<K:=by linarith
  have hD0:0<D:=by linarith
  have hr0:0<r:=pos_of_mul_pos_right ((div_pos (by norm_num) hH).trans_le hr) hD0.le
  have hS:0<K^2:=sq_pos_of_pos hK0
  have hPre:MeasurableSet (normalizeSquare o (K^2) ⁻¹' physicalEuclideanBall y r):=
    normalizeSquare_measurable _ _ (physicalEuclideanBall_measurable y r)
  unfold normalizedSquareMeasure
  rw [Measure.map_apply (normalizeSquare_measurable _ _) (physicalEuclideanBall_measurable y r),
    Measure.restrict_apply hPre]
  let A:=normalizeSquare o (K^2) ⁻¹' physicalEuclideanBall y r∩B
  change μ A≤_
  have hA:μ A≠∞:=measure_ne_top _ _
  rw [←ENNReal.ofReal_toReal hA]
  apply ENNReal.ofReal_le_ofReal
  change μ.real A≤_
  have hCE:μ.real E≤C:=by
    have H:=hGrowth o (K^2) (by nlinarith) le_rfl
    have hSub:E⊆closedSquare o (K^2):=hEsub.trans (by
      intro z hz
      exact ⟨⟨hz.1.1,hz.1.2.le⟩,⟨hz.2.1,hz.2.2.le⟩⟩)
    rw [inter_eq_self_of_subset_left hSub,div_self hS.ne',Real.one_rpow,mul_one] at H
    exact H
  rw [mul_assoc,←Real.mul_rpow hD0.le hr0.le]
  by_cases hh:1≤D*r
  · have hR:1≤(D*r)^d:=Real.one_le_rpow hh hd
    have hsub:A⊆E:=inter_subset_right.trans hBE
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (hCE.trans (by nlinarith only [mul_le_mul_of_nonneg_left hR hC]))
  · let l:=max K (2*r*K^2)
    have hlK:K≤l:=le_max_left _ _
    have hl2:l≤K^2:=max_le (by nlinarith) (by
      have H:(2:ℝ)*r≤D*r:=mul_le_mul_of_nonneg_right hD hr0.le
      nlinarith only [mul_le_mul_of_nonneg_right (H.trans (le_of_not_ge hh)) (sq_nonneg K)])
    have hbox:=normalizedSquareBall_subset o hS hr0 (le_max_right K (2*r*K^2)) y
    let c:Plane:=(o.1+K^2*(y.1-r),o.2+K^2*(y.2-r))
    have hsub:A⊆E∩closedSquare c l:=by
      intro z hz
      exact ⟨hBE hz.2,hbox hz.1⟩
    have hL:l/K^2 ≤ D*r:=by
      apply (div_le_iff₀ hS).mpr
      apply max_le
      · have h1:1/K≤1/H:=one_div_le_one_div_of_le hH hHK
        have h2:(1/K)*K^2≤(D*r)*K^2:=mul_le_mul_of_nonneg_right (h1.trans hr) (sq_nonneg K)
        rw [show (1/K)*K^2=K by field_simp] at h2
        exact h2
      · nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hr0.le) (sq_nonneg K)]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((hGrowth c l hlK hl2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (hK0.le.trans hlK) hS.le) hL hd) hC))

end R532.CFJLZSelection
