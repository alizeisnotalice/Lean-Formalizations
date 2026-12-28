module
public import R533.ActualContactClearedSystem
@[expose] public section
noncomputable section
namespace R533.Actual
open MvPolynomial ContactExpr Finset Set
open scoped BigOperators

variable {F K R U I:Type*} [Field F] [Field K]
    [Fintype R] [Fintype U] [Fintype I] [DecidableEq R] [DecidableEq U] [DecidableEq I]

/-- The actual assignment extends a Laurent critical point to the equivalent
denominator-cleared affine system. The lam'_i coordinate is lam_i/z_i^N. -/
def clearedContactAssignment (N:ℕ) (x:R→K) (u:U→K) (z lam:I→K) (T:K) :
    ClearedContactVar R U I→K :=
  Sum.elim z (Sum.elim x (Sum.elim u (Sum.elim (fun j=>(u j)⁻¹)
    (Sum.elim (fun i=>lam i/(z i)^N) (fun b=>if b then T else (∏ i:I,z i)⁻¹)))))

theorem actual_cleared_contact_solution (η:F→+*K) (E:ContactExpr F R (Option U))
    (x:R→K) (u:U→K) (z lam:I→K) (T:K)
    (h:ActualContactCritical η E x u z lam T) :
    ∀ p∈clearedContactSystem η E,
      MvPolynomial.eval (clearedContactAssignment (clearNeg E) x u z lam T) p=0 := by
  let a := clearedContactAssignment (clearNeg E) x u z lam T
  have hx : clearedReal a=x := rfl
  have hu : clearedUnit a=u := rfl
  have hz : clearedPosition a=z := rfl
  have hT : a clearTVar=T := rfl
  have hInv : a clearInvVar=(∏ i:I,z i)⁻¹ := rfl
  have hU (j:U) : a (clearUnitInvVar j)=(u j)⁻¹ := rfl
  have hlam : clearedActualWeight a (clearNeg E)=lam := by
    funext i
    change lam i/z i^clearNeg E*z i^clearNeg E = lam i
    exact div_mul_cancel₀ _ (pow_ne_zero _ (h.contact_ne_zero i))
  apply (cleared_contact_system_iff a η E).2
  refine ⟨?_,?_,?_⟩
  · rw [clearedInverse_eval,hInv,hz,inv_mul_cancel₀,sub_self]
    exact Finset.prod_ne_zero_iff.2 (fun i _=>h.contact_ne_zero i)
  · intro j
    rw [clearedUnit_eval,hu,hU,mul_inv_cancel₀,sub_self]
    exact h.unit_ne_zero j
  · rwa [hx,hu,hz,hlam,hT]

/-- Projection equality over an arbitrary field: no auxiliary root is lost
and no extraneous T is introduced by clearing denominators. -/
theorem actual_cleared_contact_projection_eq (η:F→+*K) (E:ContactExpr F R (Option U)) :
    {t:K | ∃ a∈MvPolynomial.zeroLocus K (Ideal.span (clearedContactSystem (I:=I) η E)),
      a clearTVar=t} =
      {t:K | ∃x:R→K,∃u:U→K,∃z lam:I→K,ActualContactCritical η E x u z lam t} := by
  ext t
  constructor
  · rintro ⟨a,ha,rfl⟩
    rw [MvPolynomial.zeroLocus_span] at ha
    have h : ∀p∈clearedContactSystem η E,MvPolynomial.eval a p=0 := by
      intro p hp
      simpa only [MvPolynomial.aeval_eq_eval] using ha p hp
    have H := (cleared_contact_system_iff a η E).1 h
    exact ⟨_,_,_,_,H.2.2⟩
  · rintro ⟨x,u,z,lam,h⟩
    let a := clearedContactAssignment (clearNeg E) x u z lam t
    refine ⟨a,?_,rfl⟩
    rw [MvPolynomial.zeroLocus_span]
    intro p hp
    rw [MvPolynomial.aeval_eq_eval]
    exact actual_cleared_contact_solution η E x u z lam t h p hp

end R533.Actual
