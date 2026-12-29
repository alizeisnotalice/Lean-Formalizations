module
public import R532.ActualDiagonalSoftTimeFarCell
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal Classical Topology BigOperators
noncomputable section

theorem diagonalSoftTimeFar_family {ι:Type*}(J:Finset ι)(C:ι→Set ℝ)
    (hC:∀j∈J,MeasurableSet (C j))(hV:∀j∈J,volume (C j)≠⊤)
    (hDisj:(↑J:Set ι).PairwiseDisjoint C)(Q:Set ℝ)(_hQ:MeasurableSet Q)(hCov:⋃j∈J,C j=Q)
    {δ h:ℝ}(hδ:0<δ)(hh:0≤h)(hDiam:∀j∈J,∀y∈C j,∀z∈C j,|z-y|≤h)
    (g:ℝ→ℝ)(hg:Measurable g)(hg0:∀y,0≤g y)(hg1:∀y,g y≤1)
    (q:ℝ)(hq:0≤q)(hMass:∀j∈J,(∫y in C j,g y)≤q*volume.real (C j))(x:ℝ):
    (∫y in Q,diagonalSoftTimeFarWeight δ h x y*g y)≤
      8*q*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z):=by
  have hI:Integrable (diagonalSoftTimeWeight δ x):=(diagonalSoftTimeWeight_row hδ x).1
  have hF:=diagonalSoftTimeFarWeight_product_integrable hδ h x g hg hg0 hg1
  calc
    _=∑j∈J,∫y in C j,diagonalSoftTimeFarWeight δ h x y*g y:=by
      rw[←hCov,integral_biUnion_finset J hC hDisj (fun j _=>hF.integrableOn)]
    _≤∑j∈J,8*q*(∫z in C j,diagonalSoftTimeWeight δ x z):=Finset.sum_le_sum (fun j hj=>
      diagonalSoftTimeFar_cell hδ hh (C j) (hC j hj) (hV j hj) (hDiam j hj) g hg hg0 hg1 q hq (hMass j hj) x)
    _=8*q*(∫z in Q,diagonalSoftTimeWeight δ x z):=by
      rw[←Finset.mul_sum,←integral_biUnion_finset J hC hDisj (fun j _=>hI.integrableOn),hCov]
    _≤8*q*(∫z,diagonalSoftTimeWeight δ x z):=mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hI (ae_of_all _ (diagonalSoftTimeWeight_nonneg hδ x))) (by positivity)
    _=_:=by rw[(diagonalSoftTimeWeight_row hδ x).2];ring

theorem diagonalSoftTimeFar_family_mass {ι:Type*}(J:Finset ι)(C:ι→Set ℝ)
    (hC:∀j∈J,MeasurableSet (C j))(hDisj:(↑J:Set ι).PairwiseDisjoint C)
    (Q:Set ℝ)(_hQ:MeasurableSet Q)(hCov:⋃j∈J,C j=Q)(hV:volume Q≠⊤)
    (g:ℝ→ℝ)(hg:Measurable g)(hg0:∀y,0≤g y)(hg1:∀y,g y≤1)
    (q:ℝ)(_hq:0≤q)(hMass:∀j∈J,(∫y in C j,g y)≤q*volume.real (C j)):
    (∫y in Q,g y)≤q*volume.real Q:=by
  have : IsFiniteMeasure (volume.restrict Q):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hV⟩
  have hI:IntegrableOn g Q:=(integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y=>by rw[Real.norm_of_nonneg (hg0 y)];exact hg1 y)
  have hSub:∀j∈J,C j⊆Q:=by
    intro j hj y hy
    rw[←hCov]
    exact mem_iUnion₂.mpr ⟨j,hj,hy⟩
  calc
    _=∑j∈J,∫y in C j,g y:=by
      rw[←hCov,integral_biUnion_finset J hC hDisj (fun j hj=>hI.mono_set (hSub j hj))]
    _≤∑j∈J,q*volume.real (C j):=Finset.sum_le_sum hMass
    _=_:=by
      rw[←Finset.mul_sum]
      unfold Measure.real
      rw[←ENNReal.toReal_sum (fun j hj=>ne_top_of_le_ne_top hV (measure_mono (hSub j hj))),
        ←measure_biUnion_finset hDisj hC,hCov]

theorem diagonalSoftTimeFar_quadratic {ι:Type*}(J:Finset ι)(C:ι→Set ℝ)
    (hC:∀j∈J,MeasurableSet (C j))(hV:∀j∈J,volume (C j)≠⊤)
    (hDisj:(↑J:Set ι).PairwiseDisjoint C)(Q:Set ℝ)(hQ:MeasurableSet Q)(hCov:⋃j∈J,C j=Q)(hVQ:volume Q≠⊤)
    {δ h:ℝ}(hδ:0<δ)(hh:0≤h)(hDiam:∀j∈J,∀y∈C j,∀z∈C j,|z-y|≤h)
    (g:ℝ→ℝ)(hg:Measurable g)(hg0:∀y,0≤g y)(hg1:∀y,g y≤1)
    (q:ℝ)(hq:0≤q)(hMass:∀j∈J,(∫y in C j,g y)≤q*volume.real (C j)):
    (∫⁻z,ENNReal.ofReal (diagonalSoftTimeFarWeight δ h z.1 z.2)*ENNReal.ofReal (g z.1)*ENNReal.ofReal (g z.2)
        ∂((volume.restrict Q).prod (volume.restrict Q)))≤
      ENNReal.ofReal (8*q^2*volume.real Q*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z)):=by
  let μ:=volume.restrict Q
  have : IsFiniteMeasure μ:=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVQ⟩
  have hB:0≤∫z,diagonalSoftTimeWeightBase z:=integral_nonneg fun z=>diagonalSoftTimeWeight_nonneg (by norm_num) 0 z
  let A:=8*q*Real.sqrt δ*(∫z,diagonalSoftTimeWeightBase z)
  have hA:0≤A:=by dsimp[A];positivity
  have hG:Integrable g μ:=(integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y=>by rw[Real.norm_of_nonneg (hg0 y)];exact hg1 y)
  have hK:=diagonalSoftTimeFarWeight_measurable δ h
  have hKm:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (diagonalSoftTimeFarWeight δ h z.1 z.2)*ENNReal.ofReal (g z.1)*ENNReal.ofReal (g z.2)):=
    (hK.ennreal_ofReal.mul (hg.ennreal_ofReal.comp measurable_fst)).mul (hg.ennreal_ofReal.comp measurable_snd)
  rw[lintegral_prod _ hKm.aemeasurable]
  calc
    _≤∫⁻x,ENNReal.ofReal (A*g x)∂μ:=by
      apply lintegral_mono
      intro x
      have hFF:Integrable (fun y=>diagonalSoftTimeFarWeight δ h x y*g y) μ:=
        (diagonalSoftTimeFarWeight_product_integrable hδ h x g hg hg0 hg1).integrableOn
      have hpt:∀y,ENNReal.ofReal (diagonalSoftTimeFarWeight δ h x y)*ENNReal.ofReal (g x)*ENNReal.ofReal (g y)=
          ENNReal.ofReal (diagonalSoftTimeFarWeight δ h x y*g y)*ENNReal.ofReal (g x):=by
        intro y
        rw[ENNReal.ofReal_mul (diagonalSoftTimeFarWeight_nonneg hδ h x y)]
        ring
      simp_rw[hpt]
      have hFm:Measurable (fun y=>ENNReal.ofReal (diagonalSoftTimeFarWeight δ h x y*g y)):=
        ((hK.comp ((measurable_const (a:=x)).prodMk measurable_id)).mul hg).ennreal_ofReal
      rw[lintegral_mul_const _ hFm,
        ←ofReal_integral_eq_lintegral_ofReal hFF (ae_of_all _ fun y=>mul_nonneg (diagonalSoftTimeFarWeight_nonneg hδ h x y) (hg0 y)),
        ←ENNReal.ofReal_mul (integral_nonneg fun y=>mul_nonneg (diagonalSoftTimeFarWeight_nonneg hδ h x y) (hg0 y))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (diagonalSoftTimeFar_family J C hC hV hDisj Q hQ hCov hδ hh hDiam g hg hg0 hg1 q hq hMass x) (hg0 x))
    _=ENNReal.ofReal (A*(∫x,g x∂μ)):=by
      rw[←ofReal_integral_eq_lintegral_ofReal (hG.const_mul A) (ae_of_all _ fun x=>mul_nonneg hA (hg0 x)),integral_const_mul]
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (diagonalSoftTimeFar_family_mass J C hC hDisj Q hQ hCov hVQ g hg hg0 hg1 q hq hMass) hA).trans_eq ?_
      dsimp[A];ring
end
end R532
