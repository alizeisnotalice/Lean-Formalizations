module
public import R533.ActualContactClearNumerator
@[expose] public section
noncomputable section
namespace R533.Actual
open MvPolynomial ContactExpr Finset Set
open scoped BigOperators

variable {F K R U I:Type*} [Field F] [Field K]
    [Fintype R] [Fintype U] [Fintype I] [DecidableEq R] [DecidableEq U] [DecidableEq I]

def clearedInverseEquation : ClearedContactPoly K R U I :=
  X clearInvVar * (∏ i:I, X (clearZVar i)) - 1

def clearedUnitEquation (u:U) : ClearedContactPoly K R U I :=
  X (clearUnitVar u) * X (clearUnitInvVar u) - 1

def clearedValueEquation (η:F→+*K) (E:ContactExpr F R (Option U)) (i:I) :
    ClearedContactPoly K R U I :=
  clearNumerator η i E - X clearTVar * X (clearZVar i)^clearNeg E

def clearedStationaryEquation (η:F→+*K) (E:ContactExpr F R (Option U)) (i:I) :
    ClearedContactPoly K R U I :=
  clearPaddedNumerator η i (clearNeg E) (E.eulerU none)

def clearedRealGradientEquation (η:F→+*K) (E:ContactExpr F R (Option U)) (r:R) :
    ClearedContactPoly K R U I :=
  ∑ i:I,X (clearLamVar i)*clearPaddedNumerator η i (clearNeg E) (E.partialR r)

def clearedUnitGradientEquation (η:F→+*K) (E:ContactExpr F R (Option U)) (u:U) :
    ClearedContactPoly K R U I :=
  ∑ i:I,X (clearLamVar i)*clearPaddedNumerator η i (clearNeg E) (E.eulerU (some u))

def clearedWeightEquation (N:ℕ) : ClearedContactPoly K R U I :=
  (∑ i:I,X (clearLamVar i)*X (clearZVar i)^N)-1

/-- A denominator-cleared algebraic system with the **same** projection onto T.
The actual λ_i is encoded as the new coordinate λ_i' times z_i^N, which
allows every weighted gradient equation to use one cleared numerator. -/
def clearedContactSystem (η:F→+*K) (E:ContactExpr F R (Option U)) :
    Set (ClearedContactPoly K R U I) :=
  {clearedInverseEquation,clearedWeightEquation (clearNeg E)} ∪
    Set.range (clearedUnitEquation (K:=K) (R:=R) (I:=I)) ∪
    Set.range (clearedValueEquation (I:=I) η E) ∪
    Set.range (clearedStationaryEquation (I:=I) η E) ∪
    Set.range (clearedRealGradientEquation (I:=I) η E) ∪
    Set.range (clearedUnitGradientEquation (I:=I) η E)

def clearedActualWeight (a:ClearedContactVar R U I→K) (N:ℕ) (i:I) : K :=
  a (clearLamVar i)*clearedPosition a i^N

theorem clearedInverse_eval (a:ClearedContactVar R U I→K) :
    MvPolynomial.eval a clearedInverseEquation =
      a clearInvVar*(∏i:I,clearedPosition a i)-1 := by
  simp [clearedInverseEquation,clearedPosition]

theorem clearedUnit_eval (a:ClearedContactVar R U I→K) (u:U) :
    MvPolynomial.eval a (clearedUnitEquation u) =
      clearedUnit a u*a (clearUnitInvVar u)-1 := by
  simp [clearedUnitEquation,clearedUnit]

theorem cleared_actual_aux (a:ClearedContactVar R U I→K)
    (hInv : MvPolynomial.eval a clearedInverseEquation=0)
    (hU : ∀ u,MvPolynomial.eval a (clearedUnitEquation u)=0) :
    (∀ i,clearedPosition a i≠0) ∧ (∀ u,clearedUnit a u≠0) ∧
      (∀u,a (clearUnitInvVar u)=(clearedUnit a u)⁻¹) := by
  rw [clearedInverse_eval,sub_eq_zero] at hInv
  have hz : (∏i:I,clearedPosition a i)≠0 := by
    intro hz
    rw [hz,mul_zero] at hInv
    exact zero_ne_one hInv
  have hU' (u:U) : clearedUnit a u*a (clearUnitInvVar u)=1 := by
    simpa only [clearedUnit_eval,sub_eq_zero] using hU u
  have hu (u:U) : clearedUnit a u≠0 := by
    intro hn
    exact (zero_ne_one : (0:K)≠1) (by simpa [hn] using hU' u)
  refine ⟨fun i=>Finset.prod_ne_zero_iff.mp hz i (mem_univ i),hu,?_⟩
  intro u
  rw [←one_div]
  apply (eq_div_iff (hu u)).2
  rw [mul_comm,hU' u]

theorem cleared_contact_system_iff (a:ClearedContactVar R U I→K)
    (η:F→+*K) (E:ContactExpr F R (Option U)) :
    (∀p∈clearedContactSystem η E,MvPolynomial.eval a p=0) ↔
      (MvPolynomial.eval a clearedInverseEquation=0 ∧
        (∀ u,MvPolynomial.eval a (clearedUnitEquation u)=0) ∧
        ActualContactCritical η E (clearedReal a) (clearedUnit a) (clearedPosition a)
          (clearedActualWeight a (clearNeg E)) (a clearTVar)) := by
  have H (hInv : MvPolynomial.eval a clearedInverseEquation=0)
      (hU : ∀ u,MvPolynomial.eval a (clearedUnitEquation u)=0) :
      (∀ i,MvPolynomial.eval a (clearedValueEquation η E i)=
        clearedPosition a i^clearNeg E *
         (contactEval η E (clearedReal a) (clearedUnit a) (clearedPosition a i)-a clearTVar)) ∧
      (∀ i,MvPolynomial.eval a (clearedStationaryEquation η E i)=
        clearedPosition a i^clearNeg E *
         contactEval η (E.eulerU none) (clearedReal a) (clearedUnit a) (clearedPosition a i)) ∧
      (∀ r,MvPolynomial.eval a (clearedRealGradientEquation η E r)=
        ∑ i,clearedActualWeight a (clearNeg E) i *
         contactEval η (E.partialR r) (clearedReal a) (clearedUnit a) (clearedPosition a i)) ∧
      (∀ u,MvPolynomial.eval a (clearedUnitGradientEquation η E u)=
        ∑ i,clearedActualWeight a (clearNeg E) i *
         contactEval η (E.eulerU (some u)) (clearedReal a) (clearedUnit a) (clearedPosition a i)) ∧
      MvPolynomial.eval a (clearedWeightEquation (clearNeg E)) =
        (∑ i,clearedActualWeight a (clearNeg E) i)-1 := by
    obtain ⟨hz,hu,hinv⟩:=cleared_actual_aux a hInv hU
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      rw [clearedValueEquation,map_sub,clearNumerator_eval a η i (hz i) hinv E,map_mul,map_pow,eval_X,eval_X]
      simp only [clearedPosition]
      ring
    · intro i
      exact clearPaddedNumerator_eval a η i _ (hz i) hinv _ (clearNeg_euler none E)
    · intro r
      unfold clearedRealGradientEquation
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,eval_X,clearPaddedNumerator_eval a η i _ (hz i) hinv _ (clearNeg_partial r E)]
      simp [clearedActualWeight,mul_assoc]
    · intro u
      unfold clearedUnitGradientEquation
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,eval_X,clearPaddedNumerator_eval a η i _ (hz i) hinv _ (clearNeg_euler (some u) E)]
      simp [clearedActualWeight,mul_assoc]
    · simp [clearedWeightEquation,clearedActualWeight,clearedPosition]
  constructor
  · intro h
    have hInv := h clearedInverseEquation (by simp [clearedContactSystem])
    have hU (u:U) := h (clearedUnitEquation u)
      (by simp [clearedContactSystem])
    obtain ⟨hz,hu,hinv⟩:=cleared_actual_aux a hInv hU
    obtain ⟨hV,hS,hR,hUG,hW⟩ := H hInv hU
    refine ⟨hInv,hU,⟨hu,hz,?_,?_,?_,?_,?_⟩⟩
    · intro i
      have hv := h (clearedValueEquation η E i)
        (by unfold clearedContactSystem; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩))))
      rw [hV i] at hv
      exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (hz i)))
    · intro i
      have hs := h (clearedStationaryEquation η E i)
        (by unfold clearedContactSystem; exact Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))
      rw [hS i] at hs
      exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (hz i))
    · intro r
      have hr := h (clearedRealGradientEquation η E r)
        (by unfold clearedContactSystem; exact Or.inl (Or.inr ⟨r,rfl⟩))
      rwa [hR r] at hr
    · intro u
      have hU0 := h (clearedUnitGradientEquation η E u)
        (by unfold clearedContactSystem; exact Or.inr ⟨u,rfl⟩)
      rwa [hUG u] at hU0
    · have hw := h (clearedWeightEquation (clearNeg E)) (by simp [clearedContactSystem])
      rwa [hW,sub_eq_zero] at hw
  · rintro ⟨hInv,hU,hCrit⟩ p hp
    obtain ⟨hV,hS,hR,hUG,hW⟩ := H hInv hU
    unfold clearedContactSystem at hp
    rcases hp with (((((hp|hp)|hp)|hp)|hp)|hp)
    · rcases hp with hp|hp
      · subst p; exact hInv
      · have he:p=clearedWeightEquation (clearNeg E):=hp
        subst p
        rw [hW,hCrit.weight_sum,sub_self]
    · obtain ⟨u,rfl⟩:=hp
      exact hU u
    · obtain ⟨i,rfl⟩:=hp
      rw [hV i,hCrit.contact_value i,sub_self,mul_zero]
    · obtain ⟨i,rfl⟩:=hp
      rw [hS i,hCrit.contact_stationary i,mul_zero]
    · obtain ⟨r,rfl⟩:=hp
      rw [hR r]
      exact hCrit.real_stationary r
    · obtain ⟨u,rfl⟩:=hp
      rw [hUG u]
      exact hCrit.unit_stationary u

end R533.Actual
