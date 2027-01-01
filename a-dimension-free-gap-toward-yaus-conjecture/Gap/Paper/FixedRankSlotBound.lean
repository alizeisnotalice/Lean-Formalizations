module
public import Gap.Paper.FixedRankHorizontal
public import Gap.Geometry.RankThreeStabilizer
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Classical
set_option maxHeartbeats 1600000
variable {n k:ℕ}

/-- Freeze all but one covariant slot of the genuine tensor. -/
theorem fixedRankPair_slot_linear (T:FixedRank n k)(v:Fin k→Amb n)(j:Fin k):
    ∃L:Amb n→ₗ[ℝ]ℝ,∀u,L u=fixedRankPair T (Function.update v j u):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let c(a:Fin k→Fin (n+2)):ℝ:=T.ofLp a*∏l∈Finset.univ.erase j,⟪e (a l),v l⟫_ℝ
  let L:Amb n→ₗ[ℝ]ℝ:=∑a,c a•(innerSL ℝ (e (a j))).toLinearMap
  refine ⟨L,?_⟩
  intro u
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.coe_coe,innerSL_apply_apply]
  change (∑a,c a*⟪e (a j),u⟫_ℝ)=_
  change _=∑a,T.ofLp a*∏l,⟪e (a l),Function.update v j u l⟫_ℝ
  apply Finset.sum_congr rfl
  intro a _
  have he:(fun l=>⟪e (a l),Function.update v j u l⟫_ℝ)=
      Function.update (fun l=>⟪e (a l),v l⟫_ℝ) j ⟪e (a j),u⟫_ℝ:=by
    funext l
    by_cases h:l=j
    · subst l;simp
    · simp [Function.update_of_ne h]
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ j),←Finset.erase_eq]
  unfold c
  ring

private theorem fixedRankPair_slot_radial_zero (hn:0<n){x:Amb n}(hx:‖x‖=Real.sqrt n)
    {T:FixedRank n k}(hT:fixedRankPullback (proj x) T=T)(v:Fin k→Amb n)(j:Fin k):
    fixedRankPair T (Function.update v j x)=0:=by
  rw [←fixedRankPair_proj_slots x hT]
  have he:(fun l=>proj x (Function.update v j x l))=
      Function.update (fun l=>proj x (v l)) j 0:=by
    funext l
    by_cases h:l=j
    · subst l;simp only [Function.update_self,proj_position_zero hn hx]
    · simp [Function.update_of_ne h]
  rw [he]
  exact fixedRankPair_update_zero _ _ _

theorem fixedRankSlot_stabilizer_sum (hn:0<n){x:Amb n}(hx:‖x‖=Real.sqrt n)
    (b:OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    (T:FixedRank n k)(hT:fixedRankPullback (proj x) T=T)(j:Fin k):
    let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let K(p:Fin (n+1)×Fin (n+1)):=planeKilling (b p.1:Amb n) (b p.2:Amb n)
    (∑p,∑a:Fin k→Fin (n+2),
      (fixedRankPair T (Function.update (fun l=>e (a l)) j (K p (e (a j)))))^2)=
      (2*(n:ℝ))*‖T‖^2:=by
  intro e K
  let H:=Fin (n+2)
  let I:=Fin (n+1)×Fin (n+1)
  let R:Type:={l:Fin k // l≠j}→H
  let E:(Fin k→H)≃H×R:=Equiv.funSplitAt j H
  let fill(i:H)(r:R):Fin k→H:=E.symm (i,r)
  let v(r:R)(l:Fin k):Amb n:=if h:l=j then 0 else e (r ⟨l,h⟩)
  have hFi(i:H)(r:R):fill i r j=i:=congrArg Prod.fst (E.apply_symm_apply (i,r))
  have hFr(i:H)(r:R)(l:Fin k)(hl:l≠j):fill i r l=r ⟨l,hl⟩:=
    congrArg (fun q:H×R=>q.2 ⟨l,hl⟩) (E.apply_symm_apply (i,r))
  have hUpd(i:H)(r:R)(u:Amb n):
      Function.update (fun l=>e (fill i r l)) j u=Function.update (v r) j u:=by
    funext l
    by_cases hl:l=j
    · subst l;simp
    · simp [Function.update_of_ne hl,v,hl,hFr i r l hl]
  have hBasis(i:H)(r:R):
      Function.update (v r) j (e i)=fun l=>e (fill i r l):=by
    funext l
    by_cases hl:l=j
    · subst l;simp [hFi]
    · simp [Function.update_of_ne hl,v,hl,hFr i r l hl]
  choose L hL using fun r:R=>fixedRankPair_slot_linear T (v r) j
  have hLx(r:R):L r x=0:=by rw [hL];exact fixedRankPair_slot_radial_zero hn hx hT _ _
  have hP(p:I)(i:H)(r:R):
      fixedRankPair T (Function.update (fun l=>e (fill i r l)) j (K p (e (fill i r j))))=
        L r (K p (e i)):=by rw [hFi,hUpd,hL]
  have hNorm:(∑i:H,∑r:R,(L r (e i))^2)=‖T‖^2:=by
    have hRow (i:H)(r:R):L r (e i)=T.ofLp (fill i r):=by
      rw [hL,hBasis]
      exact fixedRankPair_basis T (fill i r)
    simp_rw [hRow]
    rw [EuclideanSpace.real_norm_sq_eq]
    have he:=Equiv.sum_comp E.symm (fun a:Fin k→H=>(T.ofLp a)^2)
    rw [Fintype.sum_prod_type] at he
    exact he
  change (∑p:I,∑a:Fin k→H,(fixedRankPair T (Function.update (fun l=>e (a l)) j (K p (e (a j)))))^2)=_
  calc
    _ = ∑p:I,∑i:H,∑r:R,(L r (K p (e i)))^2:=by
      apply Finset.sum_congr rfl
      intro p _
      let G(a:Fin k→H):ℝ:=
        (fixedRankPair T (Function.update (fun l=>e (a l)) j (K p (e (a j)))))^2
      have he:=Equiv.sum_comp E.symm G
      rw [Fintype.sum_prod_type] at he
      rw [←he]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (fun z:ℝ=>z^2) (hP p i r)
    _ = ∑r:R,∑p:I,∑i:H,(L r (K p (e i)))^2:=by
      calc
        _ = ∑p:I,∑r:R,∑i:H,(L r (K p (e i)))^2:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _ = _:=Finset.sum_comm
    _ = ∑r:R,(2*(n:ℝ))*∑i:H,(L r (e i))^2:=by
      apply Finset.sum_congr rfl
      intro r _
      exact stabilizer_sum_scalar_slot hn hx b e (L r) (hLx r)
    _ = _ :=by rw [←Finset.mul_sum,Finset.sum_comm,hNorm]

end YauGap.Geometry
