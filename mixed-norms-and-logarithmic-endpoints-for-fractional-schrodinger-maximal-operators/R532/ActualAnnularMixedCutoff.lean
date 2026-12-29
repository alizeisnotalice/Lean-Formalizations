module
public import R532.ActualAnnularMixedPartition
public import R532.ActualAnnularCubicFinalMass

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

def mixedCutoff (a:ℝ)(ξ:ℝ):ℂ:=localFrequencyCutoff (2*(ξ-a))

theorem mixedCutoff_smooth (a:ℝ):ContDiff ℝ ∞ (mixedCutoff a):=
  localFrequencyCutoff_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem mixedCutoff_one (a ξ:ℝ)(hξ:ξ∈Icc (a-1/4) (a+1/4)):mixedCutoff a ξ=1:=by
  unfold mixedCutoff localFrequencyCutoff
  rw[actualLocalCutoff_one (by constructor <;> linarith[hξ.1,hξ.2])]
  norm_num

theorem mixedCutoff_support (a:ℝ):Function.support (mixedCutoff a)⊆Ioo (a-3/8) (a+3/8):=by
  intro ξ hξ
  have H:actualLocalCutoff (2*(ξ-a))≠0:=fun he=>hξ (by simp[mixedCutoff,localFrequencyCutoff,he])
  have HH:=actualLocalCutoff_support H
  exact ⟨by linarith[HH.1],by linarith[HH.2]⟩

theorem mixedCutoff_band (a:ℝ)(ha:|a|≤3/4):∀ξ∉Icc (-9/8:ℝ) (9/8),mixedCutoff a ξ=0:=by
  intro ξ hξ
  by_contra h
  have H:=mixedCutoff_support a h
  have hA:=abs_le.mp ha
  exact hξ ⟨by linarith[H.1,hA.1],by linarith[H.2,hA.2]⟩

theorem mixedCutoff_ioc (a:ℝ):∀ξ∉Ioc (a-3/8) (a+3/8),mixedCutoff a ξ=0:=by
  intro ξ hξ
  by_contra h
  have H:=mixedCutoff_support a h
  exact hξ ⟨H.1,H.2.le⟩

theorem mixedDerivative_separation (C:ℕ→ℝ)(c:ℝ)(hc:0<c)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)
    (x y:ℝ)(hx:x∈Icc (-2:ℝ) 2)(hy:y∈Icc (-2:ℝ) 2)(hxy:x<y):
    c*(y-x)≤|deriv φ x-deriv φ y|:=by
  let P:=annularPhaseOfClass C c φ hc hφ
  obtain ⟨z,hz,he⟩:=exists_deriv_eq_slope (deriv φ) hxy
    (P.hdphi.mono (Icc_subset_Icc hx.1 hy.2)) (fun z hz=>(P.hDD z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩).differentiableAt.differentiableWithinAt)
  have hZ:z∈Icc (-2:ℝ) 2:=⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
  have hD:=hφ.nondegenerate z (phaseIcc_inside hZ)
  rw[iteratedDeriv_succ,iteratedDeriv_one,he,abs_div,abs_of_pos (sub_pos.mpr hxy)] at hD
  rw[abs_sub_comm]
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hD

end
end R532
