module
public import R529.RegularTangent
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n k:ℕ}

lemma euclideanHausdorff_lipschitz_image {X Y:Type*}[MetricSpace X][MetricSpace Y]
    [MeasurableSpace X][BorelSpace X][MeasurableSpace Y][BorelSpace Y]
    {f:X→Y}{s:Set X}{C:ℝ≥0}(h:LipschitzOnWith C f s)(e:ℕ):
    μHE[e] (f '' s)≤(C:ℝ≥0∞)^e*μHE[e] s:=by
  simp only [euclideanHausdorffMeasure_def,smul_apply,nnreal_smul_coe_apply]
  have H:=h.hausdorffMeasure_image_le (show (0:ℝ)≤e by positivity)
  rw [ENNReal.rpow_natCast] at H
  rw [mul_left_comm ((C:ℝ≥0∞)^e)]
  gcongr

/-- Strict differentiability gives a genuine local area upper estimate, with
a dimension-only factor. The domain is first renormalized by the injective
derivative, so anisotropy is measured by its actual volume determinant. -/
lemma strictChart_volume_bound {ψ:Space k→Space n}{L:Space k→L[ℝ] Space n}{t:Space k}
    (hψ:HasStrictFDerivAt ψ L t)(hL:Function.Injective L):
    ∃ V: Set (Space k),IsOpen V ∧ t∈V ∧ ∀ s⊆V,
      μHE[k] (ψ '' s)≤(2:ℝ≥0∞)^k*ENNReal.ofReal L.toLinearMap.normDet*volume s:=by
  let E:=L.range
  let B:Space k ≃ₗ[ℝ] E:=LinearEquiv.ofBijective L.toLinearMap.rangeRestrict
    ⟨fun x y h=>hL (congrArg Subtype.val h),fun y=>by
      obtain ⟨x,hx⟩:=y.property
      exact ⟨x,Subtype.ext hx⟩⟩
  let C:=B.toContinuousLinearEquiv
  let φ:E→Space n:=ψ ∘ C.symm
  have hD: HasStrictFDerivAt φ E.subtypeL (C t):=by
    have hψ' : HasStrictFDerivAt ψ L (C.symm (C t)):=by simpa only [C.symm_apply_apply] using hψ
    have hd:=hψ'.comp (C t) (show HasStrictFDerivAt C.symm
      (C.symm: E→L[ℝ] Space k) (C t) from C.symm.hasStrictFDerivAt)
    have he:L ∘L (C.symm:E→L[ℝ] Space k)=E.subtypeL:=by
      apply ContinuousLinearMap.ext
      intro x
      have H:=C.apply_symm_apply x
      exact congrArg Subtype.val H
    rw [he] at hd
    exact hd
  have hnorm:‖E.subtypeL‖₊≤1:=by exact_mod_cast E.norm_subtypeL_le
  obtain ⟨N,hN,hLip⟩:=hD.exists_lipschitzOnWith_of_nnNorm_lt 2 (hnorm.trans_lt (by norm_num))
  obtain ⟨W,hWN,hWo,hWt⟩:=mem_nhds_iff.mp hN
  let V:=C ⁻¹' W
  refine ⟨V,hWo.preimage C.continuous,hWt,?_⟩
  intro s hs
  have hCS:C '' s⊆N:=by
    rintro _ ⟨x,hx,rfl⟩
    exact hWN (hs hx)
  have hφ:ψ '' s=φ '' (C '' s):=by simp [φ,Set.image_image]
  have hr:Module.finrank ℝ E=k:=by
    have H:=LinearMap.finrank_range_of_inj (f:=L.toLinearMap) hL
    simpa [E] using H
  have hCdet:C.toLinearMap.normDet=L.toLinearMap.normDet:=
    LinearMap.normDet_codRestrict (fun x=>LinearMap.mem_range_self _ _)
  have hm:μHE[k] (C '' s)=ENNReal.ofReal L.toLinearMap.normDet*volume s:=by
    have H:=C.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
    simpa [hCdet] using H
  rw [hφ]
  exact (euclideanHausdorff_lipschitz_image (hLip.mono hCS) k).trans_eq
    (by rw [hm,mul_assoc];norm_num)

end
end R529
