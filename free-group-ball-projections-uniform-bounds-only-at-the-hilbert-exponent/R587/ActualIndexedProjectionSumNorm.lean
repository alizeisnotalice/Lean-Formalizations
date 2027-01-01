module
public import R587.ActualIndexedProjectionSumEnergy
public import R587.ActualTracialSpectralInvariance
@[expose] public section
noncomputable section
namespace R587.IndexedProjection
open scoped CStarAlgebra ComplexOrder
open Polynomial Set
variable {I:Type} [DecidableEq I]
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem actual_freeProjection_cfc_in_span_closure (Q:I→A)(hQ:∀i,Q i*Q i=Q i)(hS:∀i,IsSelfAdjoint (Q i))
    (t:ℝ)(k:Finset I)(f:ℝ→ℝ)(hf:Continuous f):
    cfc f (∑i∈k,Q i)∈(freeProjectionSpan Q t k).topologicalClosure:=by
  let S:=∑i∈k,Q i
  have hs:IsSelfAdjoint S:=by
    unfold S IsSelfAdjoint
    rw [star_sum]
    apply Finset.sum_congr rfl;intro i hi;exact hS i
  have hPoly(P:Polynomial ℝ):Polynomial.aeval S P∈freeProjectionSpan Q t k:=by
    induction P using Polynomial.induction_on' with
    | add p q hp hq=>rw [map_add];exact (freeProjectionSpan Q t k).add_mem hp hq
    | monomial m c=>
      rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      exact (freeProjectionSpan Q t k).smul_mem c (freeProjectionSpan_sum_pow Q hQ t k m)
  let R:=‖S‖+1
  have hR:∀x∈spectrum ℝ S,x∈Icc (-R) R:=by
    intro x hx
    have H:=spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs,abs_le] at H
    dsimp [R];constructor <;> linarith [H.1,H.2]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨P,hP⟩:=exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn (ε/2) (by positivity)
  refine ⟨Polynomial.aeval S P,hPoly P,?_⟩
  rw [dist_eq_norm,←cfc_polynomial P S hs,←cfc_sub f P.eval S hf.continuousOn P.continuous.continuousOn]
  have H:‖cfc (fun x=>f x-P.eval x) S‖≤ε/2:=by
    apply norm_cfc_le (by positivity)
    intro x hx;rw [Real.norm_eq_abs,abs_sub_comm];exact (hP x (hR x hx)).le
  linarith

theorem actual_freeProjection_closure_sumEnergy (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(ht:0≤t)(ht1:t≤1)(hTr:∀i,τ.complexTrace (Q i)=t)
    (k:Finset I)(hkt:(k.card:ℝ)*t=1){x:A}(hx:x∈(freeProjectionSpan Q t k).topologicalClosure):
    τ.realTrace (star x*(∑i∈k,Q i)*x)≤4*freeProjectionEnergy τ x:=by
  let S:=∑i∈k,Q i
  have hC:IsClosed {x:A|τ.realTrace (star x*S*x)≤4*freeProjectionEnergy τ x}:=by
    apply isClosed_le
    · rw [show (fun x:A=>τ.realTrace (star x*S*x))=(fun x:A=>(τ.complexTrace (star x*S*x)).re) by funext x;rw [τ.re_eq]]
      fun_prop
    · unfold freeProjectionEnergy
      rw [show (fun x:A=>4*τ.realTrace (star x*x))=(fun x:A=>4*(τ.complexTrace (star x*x)).re) by funext x;rw [τ.re_eq]]
      fun_prop
  exact closure_minimal (fun x hx=>actual_freeProjection_span_sumEnergy τ F hF Q hMem hQ hS ht ht1 hTr k hkt hx) hC hx

/-- The literal uniform norm ≤4 of a sum of k free projections of trace 1/k.
The reduced trace Hilbert decomposition is proved by its dense word span,
followed by faithful CFC, rather than assuming a free-probability norm law. -/
theorem actual_freeProjection_sum_norm (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(ht:0≤t)(ht1:t≤1)(hTr:∀i,τ.complexTrace (Q i)=t)
    (k:Finset I)(hkt:(k.card:ℝ)*t=1):
    ‖∑i∈k,Q i‖≤4:=by
  let S:=∑i∈k,Q i
  have hs:0≤S:=by
    apply Finset.sum_nonneg
    intro i hi
    rw [←hQ i]
    exact (show 0 ≤ star (Q i)*Q i from star_mul_self_nonneg _).trans_eq (by rw [show star (Q i)=Q i from hS i])
  let f:=fun x:ℝ=>max 0 (x-4)
  have hf:Continuous f:=continuous_const.max (continuous_id.sub continuous_const)
  let z:=cfc f S
  have hz:=actual_freeProjection_cfc_in_span_closure Q hQ hS t k f hf
  have H:=actual_freeProjection_closure_sumEnergy τ F hF Q hMem hQ hS ht ht1 hTr k hkt hz
  change τ.realTrace (star z*S*z)≤4*τ.realTrace (star z*z) at H
  have hzS:IsSelfAdjoint z:=by unfold z;exact cfc_predicate f S
  rw [show star z=z from hzS] at H
  have hNonneg:0≤cfc (fun x:ℝ=>f x^2*(x-4)) S:=(cfc_nonneg_iff _ _ ((hf.pow 2).mul (continuous_id.sub continuous_const)).continuousOn hs.isSelfAdjoint).mpr (fun x hx=>by
    change 0 ≤ (max 0 (x-4))^2*(x-4)
    by_cases H:x≤4
    · rw [max_eq_left (sub_nonpos.mpr H)];simp
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_of_not_ge H)))
  have hEq:cfc (fun x:ℝ=>f x^2*(x-4)) S=z*S*z-(4:ℝ)•(z*z):=by
    let g:=fun x:ℝ=>f x*x*f x
    let h:=fun x:ℝ=>4*(f x*f x)
    have hg:Continuous g:=(hf.mul continuous_id).mul hf
    have hh:Continuous h:=continuous_const.mul (hf.mul hf)
    have he: (fun x:ℝ=>f x^2*(x-4))=(fun x=>g x-h x):=by funext x;dsimp [g,h];ring
    have hG:cfc g S=z*S*z:=by
      unfold g
      rw [cfc_mul (fun x=>f x*x) f S (hf.mul continuous_id).continuousOn hf.continuousOn,
        cfc_mul f (fun x:ℝ=>x) S hf.continuousOn continuous_id.continuousOn,cfc_id' ℝ S hs.isSelfAdjoint]
    have hH:cfc h S=(4:ℝ)•(z*z):=by
      unfold h
      rw [cfc_const_mul 4 (fun x=>f x*f x) S (hf.mul hf).continuousOn,cfc_mul f f S hf.continuousOn hf.continuousOn]
    rw [he,cfc_sub g h S hg.continuousOn hh.continuousOn,hG,hH]
  have hCompare:=τ.realTrace.nonneg hNonneg
  rw [hEq,τ.realTrace.map_sub,τ.realTrace.map_smul] at hCompare
  have hZero:τ.realTrace (cfc (fun x:ℝ=>f x^2*(x-4)) S)=0:=by
    rw [hEq,τ.realTrace.map_sub,τ.realTrace.map_smul]
    linarith
  have hC:=τ.realTrace.faithful _ hNonneg hZero
  haveI:Nontrivial A:=by
    refine ⟨⟨0,1,?_⟩⟩
    intro he
    have H:=congrArg τ.complexTrace he
    rw [map_zero,τ.normalized] at H
    exact zero_ne_one H
  have hN:=CStarAlgebra.norm_mem_spectrum_of_nonneg S hs
  have he:cfc (fun x:ℝ=>f x^2*(x-4)) S=cfc (fun _:ℝ=>(0:ℝ)) S:=by rw [hC,cfc_const_zero]
  have HN:=eqOn_of_cfc_eq_cfc he ((hf.pow 2).mul (continuous_id.sub continuous_const)).continuousOn continuous_const.continuousOn hs.isSelfAdjoint hN
  by_contra! h
  change f ‖S‖^2*(‖S‖-4)=0 at HN
  have Hf:0<f ‖S‖:=by unfold f;exact (sub_pos.mpr h).trans_le (le_max_right ..)
  exact (mul_ne_zero (pow_ne_zero _ Hf.ne') (sub_ne_zero.mpr h.ne')) HN

end R587.IndexedProjection
