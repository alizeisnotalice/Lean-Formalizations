module
public import R587.ActualTraceNorming
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeTracialNorm_nonneg (τ:ComplexTracialState A)(X:A){p:ℝ}(hp:0<p):
    0≤freeTracialNorm τ.realTrace X p:=
  Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)) _

theorem freeTracialNorm_zero (τ:ComplexTracialState A){p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace 0 p=0:=by
  unfold freeTracialNorm freeMoment
  rw [star_zero,zero_mul,cfc_apply_zero]
  simp [Real.zero_rpow (show p/2≠0 by positivity),Real.zero_rpow (inv_ne_zero hp.ne')]

theorem freeTracialNorm_add_le (τ:ComplexTracialState A)(X Y:A){p:ℝ}(hp:1<p):
    freeTracialNorm τ.realTrace (X+Y) p≤freeTracialNorm τ.realTrace X p+freeTracialNorm τ.realTrace Y p:=by
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:1/p+1/q=1:=by dsimp [q];field_simp [show p≠0 by linarith,show p-1≠0 by linarith];ring
  apply actual_tracial_norm_dual τ _ hp hq hpq (add_nonneg (freeTracialNorm_nonneg τ _ (by linarith)) (freeTracialNorm_nonneg τ _ (by linarith)))
  intro Z
  rw [star_add,add_mul,map_add,Complex.add_re,add_mul]
  exact add_le_add ((Complex.re_le_norm _).trans (actual_tracial_Holder τ X Z hp hq hpq))
    ((Complex.re_le_norm _).trans (actual_tracial_Holder τ Y Z hp hq hpq))

theorem freeTracialNorm_finsetSum_le (τ:ComplexTracialState A){I:Type*}(s:Finset I)(f:I→A){p:ℝ}(hp:1<p):
    freeTracialNorm τ.realTrace (∑i∈s,f i) p≤∑i∈s,freeTracialNorm τ.realTrace (f i) p:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [freeTracialNorm_zero τ (by linarith:0<p)]
  | insert a s ha ih=>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (freeTracialNorm_add_le τ _ _ hp).trans (add_le_add_right ih _)

end R587
