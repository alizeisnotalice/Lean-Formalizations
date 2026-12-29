module
public import R532.ActualOtherEdgeDual
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdge_finitePair_actual {α v D:ℝ}(hα:0<α)(hα1:α<1)(hv:1/4<v)(hv1:v<1/2)(hD:0≤D)(hEnergy:OtherEdgeRestrictedEnergy α D):
    ∃C≥0,∀J:Finset ℤ,(∀j∈J,0≤j)→∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→
      ∀f:ℤ→LinePacket,∀g:ℝ→ℂ,Measurable g→Integrable g→Integrable (fun x=>‖g x‖^(1/(1-v):ℝ))→
      ‖∫x,conj (g x)*otherEdgeForwardSum α v J T f x‖ₑ≤
        ENNReal.ofReal C*(∫⁻x,ENNReal.ofReal (otherEdgeInputMagnitude J f x)^(1/(2*v):ℝ))^(2*v)*
          (∫⁻x,‖g x‖ₑ^(1/(1-v):ℝ))^(1-v):=by
  let p:=1/(2*v)
  let r:=1/(1-2*v)
  let q:=1/(1-v)
  have hp:0<p:=one_div_pos.mpr (by linarith)
  have hr:0<r:=one_div_pos.mpr (by linarith)
  have hq:0<q:=one_div_pos.mpr (by linarith)
  have hpr:p.HolderConjugate r:=Real.holderConjugate_one_div (by linarith) (by linarith) (by ring)
  obtain ⟨C,hC,hRank⟩:=otherEdgeAdj_rank_actual hα hα1 hv hv1 hD hEnergy
  refine ⟨C^(1/r),Real.rpow_nonneg hC _,?_⟩
  intro J hJ T hT hTime f g hg hI hIq
  let A:=fun x=>ENNReal.ofReal (otherEdgeAdjMagnitude α v J T g x)
  let F:=fun x=>ENNReal.ofReal (otherEdgeInputMagnitude J f x)
  let G:=∫⁻x,‖g x‖ₑ^q
  have hAm:Measurable A:=(otherEdgeMagnitude_measurable α v J T hT g hg hI).ennreal_ofReal
  have hFm:Measurable F:=(otherEdgeInputMagnitude_measurable J f).ennreal_ofReal
  have HR:=hRank J hJ T hT hTime g hg hI hIq
  change (∫⁻x,A x^r)≤ENNReal.ofReal C*G^(r/q) at HR
  have H:=ENNReal.rpow_le_rpow HR (one_div_nonneg.mpr hr.le)
  rw[ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show (r/q)*(1/r)=1-v by
    unfold r q;field_simp[show 1-2*v≠0 by linarith,show 1-v≠0 by linarith] <;> ring,
    ENNReal.ofReal_rpow_of_nonneg hC (by positivity)] at H
  have hP:‖∫x,conj (g x)*otherEdgeForwardSum α v J T f x‖ₑ≤∫⁻x,A x*F x:=by
    rw[otherEdgeForwardSum_pair α v J T hT f g hg hI]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x=>?_ )
    rw[←ofReal_norm]; unfold A F; rw[←ENNReal.ofReal_mul (show 0≤otherEdgeAdjMagnitude α v J T g x from Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (otherEdge_pair_square α v J T f g x)
  have hHolder:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpr hFm.aemeasurable hAm.aemeasurable
  have hInv:1/p=2*v:=by unfold p;field_simp
  change (∫⁻x,F x*A x)≤(∫⁻x,F x^p)^(1/p)*(∫⁻x,A x^r)^(1/r) at hHolder
  have hP':(∫⁻x,A x*F x)≤(∫⁻x,F x^p)^(1/p)*(∫⁻x,A x^r)^(1/r):=by
    simpa only[mul_comm (A _) (F _)] using hHolder
  refine hP.trans (hP'.trans ((mul_le_mul_right H _).trans_eq ?_))
  rw[hInv]
  ring
end
end R532
