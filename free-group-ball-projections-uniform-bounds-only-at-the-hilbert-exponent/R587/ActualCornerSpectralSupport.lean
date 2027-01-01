module
public import R587.ActualCornerSpectralLaw
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open MeasureTheory Set
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem actual_corner_spectrum_support (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)
    (hF:FreeFamily τ F)(Q:TracialProjection A){t:ℝ}(ht:0<t)(ht1:t<1)
    (hQ:Q.val∈F 0)(hTr:τ.complexTrace Q.val=t)(hTr₀:0<τ.realTrace Q.val)
    (U:ℕ→unitary A)(hU:∀i,(U i:A)∈F (i+1))(hh:∀i,TracialHaarUnitary τ (U i))(i:ℕ):
    spectrum ℝ (actualCornerRadial Q U t i)⊆Icc (-1) 1:=by
  let s:=actualCornerRadial Q U t i
  let f:=fun x:ℝ=>max 0 (|x|-1)
  have hf:Continuous f:=continuous_const.max (continuous_abs.sub continuous_const)
  have hs:=actualCornerRadial_selfadjoint Q U t i
  have H:=actual_corner_continuous_law τ F hF Q ht ht1 hQ hTr hTr₀ U hU hh i f hf
  have hzero:∀θ:ℝ,f (Real.cos θ)=0:=by
    intro θ
    unfold f
    rw [max_eq_left]
    linarith [Real.abs_cos_le_one θ]
  simp_rw [hzero,integral_zero] at H
  have hNonneg:0≤cfc f s:=(cfc_nonneg_iff _ _ hf.continuousOn hs).mpr (fun x _=>le_max_left ..)
  have hC: cfc f s=0:=(actualCornerTrace τ Q hTr₀).realTrace.faithful _ hNonneg H
  intro x hx
  have he:cfc f s=cfc (fun _:ℝ=>(0:ℝ)) s:=by rw [hC,cfc_const_zero]
  have hVal:=eqOn_of_cfc_eq_cfc he hf.continuousOn continuous_const.continuousOn hs hx
  change max 0 (|x|-1)=0 at hVal
  have hn:|x|-1≤0:=(le_max_right 0 (|x|-1)).trans_eq hVal
  exact abs_le.mp (by linarith)

end R587
