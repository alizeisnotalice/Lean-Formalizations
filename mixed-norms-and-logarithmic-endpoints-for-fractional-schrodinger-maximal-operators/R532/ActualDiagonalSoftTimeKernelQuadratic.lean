module
public import R532.ActualDiagonalSoftTimeFarFamily
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal Classical Topology BigOperators
noncomputable section

theorem diagonalSoftTimeWeight_quadratic {ι:Type*}(J:Finset ι)(C:ι→Set ℝ)
    (hC:∀j∈J,MeasurableSet (C j))(hV:∀j∈J,volume (C j)≠⊤)
    (hDisj:(↑J:Set ι).PairwiseDisjoint C)(Q:Set ℝ)(hQ:MeasurableSet Q)
    (hCov:⋃j∈J,C j=Q)(hVQ:volume Q≠⊤)
    {δ h:ℝ}(hδ:0<δ)(hh:0≤h)(hDiam:∀j∈J,∀y∈C j,∀z∈C j,|z-y|≤h)
    (g:ℝ→ℝ)(hg:Measurable g)(hg0:∀y,0≤g y)(hg1:∀y,g y≤1)
    (q:ℝ)(hq:0≤q)(hMass:∀j∈J,(∫y in C j,g y)≤q*volume.real (C j)):
    (∫⁻z,ENNReal.ofReal (diagonalSoftTimeWeight δ z.1 z.2)*ENNReal.ofReal (g z.1)*ENNReal.ofReal (g z.2)
        ∂((volume.restrict Q).prod (volume.restrict Q)))≤
      ENNReal.ofReal (6*Real.sqrt h)*(∫⁻x in Q,(ENNReal.ofReal (g x))^2)+
      ENNReal.ofReal (8*q^2*volume.real Q*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z)):=by
  let μ:=volume.restrict Q
  have : IsFiniteMeasure μ:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVQ⟩
  have Hnear:=annular_schur_lintegral μ _ (diagonalSoftTimeNearKernel_measurable δ h) (fun y=>ENNReal.ofReal (g y))
    hg.ennreal_ofReal (ENNReal.ofReal (6*Real.sqrt h))
    (fun x=>(lintegral_mono' (show μ≤volume from Measure.restrict_le_self) le_rfl).trans (diagonalSoftTimeNearKernel_row hδ hh x))
    (fun y=>by simp_rw[diagonalSoftTimeNearKernel_symm δ h _ y]
               exact (lintegral_mono' (show μ≤volume from Measure.restrict_le_self) le_rfl).trans (diagonalSoftTimeNearKernel_row hδ hh y))
  have Hfar:=diagonalSoftTimeFar_quadratic J C hC hV hDisj Q hQ hCov hVQ hδ hh hDiam g hg hg0 hg1 q hq hMass
  have he(z:ℝ×ℝ):ENNReal.ofReal (diagonalSoftTimeWeight δ z.1 z.2)=diagonalSoftTimeNearKernel δ h z+
      ENNReal.ofReal (diagonalSoftTimeFarWeight δ h z.1 z.2):=by
    unfold diagonalSoftTimeNearKernel diagonalSoftTimeFarWeight
    by_cases H:|z.2-z.1|≤2*h
    · simp[H,not_lt_of_ge H]
    · simp[H,lt_of_not_ge H]
  simp_rw[he,add_mul]
  have hM:Measurable (fun z:ℝ×ℝ=>diagonalSoftTimeNearKernel δ h z*ENNReal.ofReal (g z.1)*ENNReal.ofReal (g z.2)):=
    ((diagonalSoftTimeNearKernel_measurable δ h).mul (hg.ennreal_ofReal.comp measurable_fst)).mul
      (hg.ennreal_ofReal.comp measurable_snd)
  rw[lintegral_add_left hM]
  exact add_le_add Hnear Hfar
end
end R532
