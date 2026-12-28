module
public import R545.ActualFoldVector

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

/-- Every reflected lattice branch is an isometry. Within a fixed
parity the enlarged inverse balls are disjoint at sufficiently small
scale. No restriction of μ to a branch is asserted to be ANC. -/
theorem actual_fold_ANC {d:ℕ}(μ:Measure (EVec d)){c r₀:ℝ}(hc:1 ≤ c)
    (φ:ℝ → ℝ) (hANC:wideEuclideanANC μ c r₀ φ):
    wideEuclideanANC (μ.map (foldVector (d:=d))) (c+2) (min r₀ (1/c))
      (fun t=>(2:ℝ)^d*max 0 (φ t)):=by
  intro z r hr hr₀ t ht ht1 e he a
  let A:=ball z r∩euclideanSlab e a (t*r)
  let V:=foldVector (d:=d)⁻¹'ball z ((c+2)*r)
  have hA:MeasurableSet A:=measurableSet_ball.inter (euclideanSlab_measurable _ _ _)
  have hF:(Measurable (foldVector (d:=d))):=(foldVector_lipschitz d).continuous.measurable
  have hV:MeasurableSet V:=hF measurableSet_ball
  let D (a':Fin d → Bool) (k:Fin d → ℤ):Set (EVec d):=foldCell k a'∩(foldVector⁻¹'A)
  let B (a':Fin d → Bool) (k:Fin d → ℤ):Set (EVec d):=ball (foldInverse k a' z) (c*r)
  let P:=ENNReal.ofReal (φ t)
  have hcR:c*r ≤ 1:=by
    have hh:=hr₀.trans (min_le_right _ _)
    simpa [mul_comm] using (le_div_iff₀ (by linarith : 0 < c)).mp hh
  have hCover:foldVector⁻¹'A⊆⋃a':Fin d → Bool,⋃k:Fin d → ℤ,D a' k:=by
    intro x hx
    obtain ⟨k,a',hk⟩:=foldCell_cover x
    exact mem_iUnion.mpr ⟨a',mem_iUnion.mpr ⟨k,hk,hx⟩⟩
  have hLocal (a':Fin d → Bool) (k:Fin d → ℤ):μ (D a' k) ≤ P*μ (B a' k∩V):=by
    by_cases hD:D a' k=∅
    · rw[hD,measure_empty];exact bot_le
    · obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hD
      let y:=foldInverse k a' z
      have hFz:foldAffine k a' y=z:=foldAffine_inverse k a' z
      have hxDist:dist x y < r:=by
        rw[←foldAffine_dist k a' x y,hFz,←foldAffine_eq k a' hx.1]
        exact hx.2.1
      have hBG:B a' k⊆V:=by
        intro w hw
        have hwY:dist w y < c*r:=hw
        have hwX:dist w x < (c+1)*r:= (dist_triangle w y x).trans_lt (by rw[dist_comm y x];nlinarith)
        have hLip:dist (foldVector w) (foldVector x) ≤ dist w x:=by
          simpa using (foldVector_lipschitz d).dist_le_mul w x
        have hxZ:dist (foldVector x) z < r:=hx.2.1
        exact (dist_triangle (foldVector w) (foldVector x) z).trans_lt (by nlinarith)
      rw[inter_eq_left.mpr hBG]
      have hSub:D a' k⊆ball y r∩euclideanSlab (foldReflect a' e)
          (a-⟪e,foldTranslation k a'⟫) (t*r):=by
        intro w hw
        have hW:dist w y < r:=by
          rw[←foldAffine_dist k a' w y,hFz,←foldAffine_eq k a' hw.1]
          exact hw.2.1
        refine ⟨hW,?_⟩
        have hh:|⟪e,foldVector w⟫-a| < t*r:=hw.2.2
        rw[foldAffine_eq k a' hw.1,foldAffine_inner] at hh
        change |⟪foldReflect a' e,w⟫-(a-⟪e,foldTranslation k a'⟫)| < t*r
        convert hh using 2 <;> ring
      exact (measure_mono hSub).trans (hANC y r hr (hr₀.trans (min_le_left _ _)) t ht ht1
        (foldReflect a' e) (by rw[foldReflect_norm,he]) _)
  have hDisj (a':Fin d → Bool):Pairwise (fun k j:Fin d → ℤ=>Disjoint (B a' k∩V) (B a' j∩V)):=by
    intro k j hkj
    apply Disjoint.mono inter_subset_left inter_subset_left
    exact ball_disjoint_ball ((show c*r+c*r ≤ 2 by linarith).trans (foldInverse_separated a' k j hkj z))
  have hSum (a':Fin d → Bool):(∑'k:Fin d → ℤ,μ (D a' k)) ≤ P*μ V:=by
    calc
      _  ≤  ∑'k:Fin d → ℤ,P*μ (B a' k∩V):=ENNReal.tsum_le_tsum (hLocal a')
      _ = P*(∑'k:Fin d → ℤ,μ (B a' k∩V)):=by rw[ENNReal.tsum_mul_left]
      _  ≤  _:=by
        apply mul_le_mul_right
        rw[←measure_iUnion (hDisj a') (fun k=>(measurableSet_ball.inter hV))]
        exact measure_mono (iUnion_subset fun _=>inter_subset_right)
  rw[Measure.map_apply hF hA,Measure.map_apply hF measurableSet_ball]
  change μ (foldVector⁻¹'A) ≤ ENNReal.ofReal ((2:ℝ)^d*max 0 (φ t))*μ V
  calc
    _  ≤  μ (⋃a':Fin d → Bool,⋃k:Fin d → ℤ,D a' k):=measure_mono hCover
    _  ≤  ∑'a':Fin d → Bool,μ (⋃k:Fin d → ℤ,D a' k):=measure_iUnion_le _
    _  ≤  ∑'a':Fin d → Bool,P*μ V:=ENNReal.tsum_le_tsum fun a'=>(measure_iUnion_le _).trans (hSum a')
    _ = _:=by
      rw[tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      rw[←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
      simp[P,max_comm,ENNReal.ofReal_max]

end
end R545.Actual
