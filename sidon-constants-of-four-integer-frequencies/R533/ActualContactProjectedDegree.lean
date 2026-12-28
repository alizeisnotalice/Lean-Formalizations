module
public import R533.ActualAffineComponentBound
public import R533.ActualContactClearedProjection
public import R533.ActualContactClearedSystemDegree
public import R533.ActualBezoutProjectedCount
public import R533.ActualContactDegreeIdentity

@[expose] public section
namespace R533.Actual
open ContactExpr MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F K R U I:Type*}[Field F][DecidableEq F][CharZero F]
 [Field K][IsAlgClosed K][CharZero K][Algebra F K]
 [Fintype R][Fintype U][Fintype I][DecidableEq R][DecidableEq U][DecidableEq I]

/-- Uniform degree constant depending only on the finite parameter and
contact dimensions and the bounded noncontact Laurent syntax degree. -/
def contactDimensionConstant (R U I:Type*)[Fintype R][Fintype U][Fintype I](B:ℕ):ℕ:=
  let n:=Fintype.card (ClearedContactVar R U I)
  let d:=B+4+Fintype.card I
  2^n*(n*d+1)^n

/-- Literal Lemma 9.1 quantitative finite projection for the true
complexified Laurent stationary contact equations; no generic-section
or Bézout theorem is assumed. The proof uses the exact equivalent
cleared system and the checked weighted affine component theorem. -/
theorem actual_contact_projected_degree (E:ContactExpr F R (Option U))(H B:ℕ)
    (hn:clearNeg E≤H)(hp:clearPos E≤H)(hb:clearBase E≤B):
    {t:K|∃x:R→K,∃u:U→K,∃z lam:I→K,ActualContactCritical (algebraMap F K) E x u z lam t}.ncard
      ≤contactDimensionConstant R U I B*(H+1)^Fintype.card I:=by
  classical
  let V:=ClearedContactVar R U I
  let n:=Fintype.card V
  let W:=H+1
  let d:=B+4+Fintype.card I
  let S:=clearedContactSystem (I:=I) (algebraMap F K) E
  let w:V→ℕ:=clearedContactWeight W
  let delta:V→ℕ:=Sum.elim (fun _=>d*W) (fun _=>d)
  let D:=d*W
  have hwp(j:V):0<w j:=by cases j <;> simp[w,clearedContactWeight,W]
  have hD(j:V):w j*delta j=D:=by cases j <;> simp[w,clearedContactWeight,delta,D,Nat.mul_comm]
  have hs(p:S):p.val.weightedTotalDegree w≤D:=by
    have h:=clearedContactSystem_degree (I:=I) (algebraMap F K) E W p p.property
    apply h.trans
    unfold clearedContactDegreeBudget D d W
    have h₁: (H+1)*(E.clearBase+2)≤(H+1)*(B+2):=Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.mul_le_mul_left (Fintype.card I) (show 1≤H+1 by omega)]
  have hR:Set.range (fun p:S=>p.val)=S:=by
    ext p
    constructor <;> intro h
    · rcases h with ⟨p,rfl⟩;exact p.property
    · exact ⟨⟨p,h⟩,rfl⟩
  have hComp:=R533.affine_weighted_component_bound (fun p:S=>p.val) w delta D hs hwp hD
  rw[hR] at hComp
  have hProj:=actual_cleared_contact_projection_eq (I:=I) (algebraMap F K) E
  have hFin:{t:K|∃x:R→K,∃u:U→K,∃z lam:I→K,ActualContactCritical (algebraMap F K) E x u z lam t}.Finite:=by
    have he:(contactExactEliminant (I:=I) E).rootSet K=
        {t:K|∃x:R→K,∃u:U→K,∃z lam:I→K,ActualContactCritical (algebraMap F K) E x u z lam t}:=by
      ext t
      rw[Polynomial.mem_rootSet_of_ne (contactExactEliminant_ne_zero E)]
      exact actual_contact_exact_projection E t
    rw[←he]
    exact Polynomial.rootSet_finite _ _
  rw[←hProj] at hFin
  change {t:K|∃x:R→K,∃u:U→K,∃z lam:I→K,ActualContactCritical (algebraMap F K) E x u z lam t}.ncard≤_
  rw[←hProj]
  refine (bezout_projected_minimal_count (Ideal.span S) clearTVar hFin).trans (hComp.trans ?_)
  have hSum:(∑j:V,w j*(delta j-1))≤n*D:=by
    calc
      _≤∑j:V,D:=Finset.sum_le_sum fun j _=>(Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (hD j)
      _=_:=by simp[n]
  have hL(i:I):(∑j:V,w j*(delta j-1))/w (Sum.inl i)+1≤(n*d+1)*W:=by
    simp only[w,clearedContactWeight,Sum.elim_inl,Nat.div_one]
    have h:=Nat.add_le_add_right hSum 1
    refine h.trans ?_
    rw[show n*D=n*d*W by simp[D,Nat.mul_assoc],Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.succ_pos H) _
  have hU(j:R ⊕ (U ⊕ (U ⊕ (I ⊕ Bool)))) :
      (∑j:V,w j*(delta j-1))/w (Sum.inr j)+1≤n*d+1:=by
    simp only[w,clearedContactWeight,Sum.elim_inr]
    apply Nat.add_le_add_right
    apply (Nat.div_le_div_right hSum).trans
    rw[show n*D=n*d*W by simp[D,Nat.mul_assoc],Nat.mul_div_cancel _ (Nat.succ_pos H)]
  change 2^n * (∏j:V,((∑k:V,w k*(delta k-1))/w j+1))≤
    (2^n*(n*d+1)^n)*W^Fintype.card I
  rw[Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw[Fintype.prod_sum_type]
  calc
    _≤(∏_i:I,((n*d+1)*W))*(∏_j:R ⊕ (U ⊕ (U ⊕ (I ⊕ Bool))),(n*d+1)):=
      Nat.mul_le_mul (Finset.prod_le_prod' fun i _=>hL i) (Finset.prod_le_prod' fun j _=>hU j)
    _=_:=by
      simp only[Finset.prod_const,Finset.card_univ,mul_pow]
      rw[show n=Fintype.card I+Fintype.card (R ⊕ (U ⊕ (U ⊕ (I ⊕ Bool)))) by simp[n,V,ClearedContactVar]]
      rw[pow_add]
      ac_rfl

end
end R533.Actual
