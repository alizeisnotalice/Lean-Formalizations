module
public import R532.ActualCFJLZExceptionalStage
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

def planeChart:Plane≃ᵐ ℝ×ℝ:=
  (MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _=>ℝ))

@[simp] theorem planeChart_apply (x:Plane):planeChart x=(x 0,x 1):=rfl

@[simp] theorem planeChart_symm_apply (x:ℝ×ℝ):planeChart.symm x=planePair x.1 x.2:=by
  ext i
  fin_cases i <;> rfl

theorem planeChart_preserving:MeasurePreserving planeChart volume volume:=by
  exact (volume_preserving_piFinTwo (fun _=>ℝ)).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem planePair_preserving:MeasurePreserving (fun x:ℝ×ℝ=>planePair x.1 x.2) volume volume:=by
  convert planeChart_preserving.symm using 1
  funext x
  exact (planeChart_symm_apply x).symm

theorem plane_integral_prod {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (f:Plane→F)(hf:Integrable f volume):
    (∫z,f z)=∫x:ℝ,∫t:ℝ,f (planePair x t):=by
  have hh:=planeChart_preserving.symm.integral_comp planeChart.symm.measurableEmbedding f
  simp only [planeChart_symm_apply] at hh
  rw [←hh]
  exact integral_prod _ (planePair_preserving.integrable_comp_of_integrable hf)

theorem plane_integrable_separable {f g:ℝ→ℝ}(hf:Integrable f volume)(hg:Integrable g volume):
    Integrable (fun z:Plane=>f (z 0)*g (z 1)) volume:=by
  have hh:=hf.mul_prod hg
  exact planeChart_preserving.integrable_comp_of_integrable hh

theorem plane_integral_separable {f g:ℝ→ℝ}(hf:Integrable f volume)(hg:Integrable g volume):
    (∫z:Plane,f (z 0)*g (z 1))=(∫x,f x)*(∫t,g t):=by
  rw [plane_integral_prod _ (plane_integrable_separable hf hg)]
  simp only [planePair_zero,planePair_one,integral_const_mul,integral_mul_const]

theorem phase_leaf_box_full_q {φ:ℝ→ℝ}{a A H K M R:ℝ}(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (hM:0 ≤ M)(hR:0 ≤ R)(h₂:∀u∈phaseDomain,|iteratedDeriv 2 φ u| ≤ M)
    (ha:a∈phaseDomain)(hA:0 < A)(hAH:A ≤ H)(hHK:H ≤ K)(ξ:Plane)
    (hξ:ξ 0∈phaseDomain)(hx:|ξ 0-a| ≤ 2/A+2/H)(hy:|ξ 1-φ (ξ 0)| ≤ R/K^2):
    ξ∈phaseBox φ a A 4 (R+16*M):=by
  have hH:0 < H:=hA.trans_le hAH
  have hK:0 < K:=hH.trans_le hHK
  have hx':|ξ 0-a| ≤ 4/A:=by
    have hh:=div_le_div_of_nonneg_left (by norm_num:0 ≤ (2:ℝ)) hA hAH
    linarith [show 2/A+2/A=4/A by ring]
  refine ⟨hx',?_⟩
  have ht:=phase_taylor_second hM hf h₂ ha hξ
  have hsq:=pow_le_pow_left₀ (abs_nonneg (ξ 0-a)) hx' 2
  have hh:|ξ 1-φ a-deriv φ a*(ξ 0-a)| ≤ R/K^2+M*(4/A)^2:=by
    rw [show ξ 1-φ a-deriv φ a*(ξ 0-a)=(ξ 1-φ (ξ 0))+(φ (ξ 0)-φ a-deriv φ a*(ξ 0-a)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hy (ht.trans (mul_le_mul_of_nonneg_left hsq hM)))
  have hKK:A^2 ≤ K^2:=pow_le_pow_left₀ hA.le (hAH.trans hHK) _
  calc
    _ ≤ R/A^2+M*(4/A)^2:=hh.trans (add_le_add (div_le_div_of_nonneg_left hR (sq_pos_of_pos hA) hKK) le_rfl)
    _ = _:=by ring

end
end R532.Decoupling
