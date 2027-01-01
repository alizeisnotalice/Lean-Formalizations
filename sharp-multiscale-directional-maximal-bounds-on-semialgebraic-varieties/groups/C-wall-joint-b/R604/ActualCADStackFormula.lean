module
public import R604.ActualCADThomStackUniqueness

@[expose] public section
namespace R604
open Polynomial Set
open scoped Classical
noncomputable section

def cadSplitCoefficients {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):
    Fin (D+1)→MvPolynomial (Fin n) ℝ:=
  fun j=>(splitLastPolynomial p).coeff j.val

theorem cadSplitCoefficients_specialize {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)
    (hD:p.totalDegree≤D)(x:Ambient n):
    parameterPolynomial (cadSplitCoefficients (D:=D) p) x=
      parameterPolynomialSpecialize (splitLastPolynomial p) x:=by
  ext j
  by_cases hj:j≤D
  · let k:Fin (D+1):=⟨j,by omega⟩
    change (parameterPolynomial (cadSplitCoefficients (D:=D) p) x).coeff k.val=
      (parameterPolynomialSpecialize (splitLastPolynomial p) x).coeff k.val
    rw [parameterPolynomial_coeff,parameterPolynomialSpecialize,Polynomial.coeff_map]
    rfl
  · have h1: (parameterPolynomial (cadSplitCoefficients (D:=D) p) x).natDegree<j:=
      (parameterPolynomial_degree _ _).trans_lt (lt_of_not_ge hj)
    have h2: (parameterPolynomialSpecialize (splitLastPolynomial p) x).natDegree<j:=
      (Polynomial.natDegree_map_le.trans ((splitLastPolynomial_natDegree p).trans hD)).trans_lt (lt_of_not_ge hj)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,Polynomial.coeff_eq_zero_of_natDegree_lt h2]

def cadDerivativeAtomPolynomial {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(i:CADDerivativeIndex s D):
    MvPolynomial (Fin (n+1)) ℝ:=
  parameterDerivativePolynomial (cadSplitCoefficients (D:=D) (F i.1)) i.2.val

theorem cadDerivativeAtomPolynomial_eval {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D)(x:Ambient n)(t:ℝ):
    saEval (cadDerivativeAtomPolynomial F i) (concatAmbient x (scalarPoint t))=
      (cadSpecializedRealPolynomial F i x).eval t:=by
  unfold cadDerivativeAtomPolynomial
  rw [parameterDerivativePolynomial_eval,cadSplitCoefficients_specialize _ (hF i.1),
    cadSpecializedRealPolynomial_iterated_derivative]

theorem cadDerivativeAtomPolynomial_degree {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D):(cadDerivativeAtomPolynomial F i).totalDegree≤2*D:=by
  unfold cadDerivativeAtomPolynomial
  rw [two_mul]
  apply parameterDerivativePolynomial_degree
  intro j
  unfold cadSplitCoefficients
  by_cases h:(splitLastPolynomial (F i.1)).coeff j.val=0
  · simp [h]
  · exact (Nat.le_add_right _ _).trans ((splitLastPolynomial_coeff_degree _ _ h).trans (hF i.1))

def actualThomSignOfValue (r:ℝ):ThomSign:=
  if r=0 then .zero else if 0<r then .positive else .negative

theorem thomSignAtom_actual_sign_iff {m:ℕ}(P:MvPolynomial (Fin m) ℝ)(r:ℝ)(z:Ambient m):
    (thomSignAtom P (actualThomSignOfValue r)).holds z↔sameRealSign r (saEval P z):=by
  rcases lt_trichotomy r 0 with h|h|h
  · have hr:r≠0:=h.ne
    have h0:¬0<r:=not_lt_of_ge h.le
    simp only [actualThomSignOfValue,hr,h0,if_false,thomSignAtom,SAExpr.holds]
    change 0<saEval (-P) z↔sameRealSign r (saEval P z)
    have H:saEval (-P) z=-(saEval P z):=map_neg _ _
    rw [H,neg_pos]
    constructor
    · intro hz
      exact ⟨iff_of_true h hz,iff_of_false h0 (not_lt_of_ge hz.le)⟩
    · intro hz
      exact hz.1.mp h
  · simp only [actualThomSignOfValue,h,if_true,thomSignAtom,SAExpr.holds]
    change saEval P z=0↔sameRealSign 0 (saEval P z)
    exact ⟨fun hz=>by simp [sameRealSign,hz],fun H=>sameRealSign_zero_right H rfl⟩
  · have hr:r≠0:=h.ne'
    simp only [actualThomSignOfValue,hr,if_false,h,if_true,thomSignAtom,SAExpr.holds]
    change 0<saEval P z↔sameRealSign r (saEval P z)
    constructor
    · intro hz
      exact ⟨iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge hz.le),iff_of_true h hz⟩
    · intro hz
      exact hz.2.mp h

/-- The stack is described by only s(D+1) actual polynomial sign atoms.
The sign vector is sampled at a single base point of the connected region. -/
def cadThomStackFormula {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n)(k:ℕ)(b:Bool):SAExpr (n+1):=
  SAExpr.andList ((Finset.univ:Finset (CADDerivativeIndex s D)).toList.map
    (fun i=>thomSignAtom (cadDerivativeAtomPolynomial F i)
      (actualThomSignOfValue ((cadSpecializedRealPolynomial F i x).eval
      (cadStackSample (D:=D) F k b x)))))

theorem cadThomStackFormula_bound {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (x:Ambient n)(k:ℕ)(b:Bool):
    (cadThomStackFormula (D:=D) F x k b).size≤1+s*(D+1)*(2*D+2) ∧
    (cadThomStackFormula (D:=D) F x k b).degree≤2*D+1:=by
  let L:List (SAExpr (n+1)):=(Finset.univ:Finset (CADDerivativeIndex s D)).toList.map
    (fun i=>thomSignAtom (cadDerivativeAtomPolynomial F i)
      (actualThomSignOfValue ((cadSpecializedRealPolynomial F i x).eval
      (cadStackSample (D:=D) F k b x))))
  change (SAExpr.andList L).size≤_ ∧ (SAExpr.andList L).degree≤_
  have H:=SAExpr.andList_bound L (D:=2*D+1) (by
    intro a ha
    dsimp [L] at ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [thomSignAtom_size,thomSignAtom_degree]
    exact ⟨by omega,(cadDerivativeAtomPolynomial_degree F hF i).trans (Nat.le_succ _)⟩)
  simpa [L,Fintype.card_prod] using H

theorem cadThomStackFormula_exact {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)(hCon:IsPreconnected C)
    (x y:C)(k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b)(t:ℝ):
    (cadThomStackFormula (D:=D) F x.val k b).holds (concatAmbient y.val (scalarPoint t))↔
      realRootRank (cadRealRootUnion (D:=D) F y.val) t=k ∧
        decide (t∈cadRealRootUnion (D:=D) F y.val)=b:=by
  unfold cadThomStackFormula
  rw [SAExpr.andList_exact]
  have He:
    (∀a∈(Finset.univ:Finset (CADDerivativeIndex s D)).toList.map
      (fun i=>thomSignAtom (cadDerivativeAtomPolynomial F i)
        (actualThomSignOfValue ((cadSpecializedRealPolynomial F i x.val).eval
        (cadStackSample (D:=D) F k b x.val)))),a.holds (concatAmbient y.val (scalarPoint t)))↔
    ∀i:CADDerivativeIndex s D,sameRealSign ((cadSpecializedRealPolynomial F i y.val).eval
        (cadStackSample (D:=D) F k b y.val)) ((cadSpecializedRealPolynomial F i y.val).eval t):=by
    constructor
    · intro H i
      have HA:=H _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
      rw [thomSignAtom_actual_sign_iff,cadDerivativeAtomPolynomial_eval F hF] at HA
      have hS:=cadStackSample_same_sign F hF C hC hN hCon k b hk i x y
      exact ⟨hS.1.symm.trans HA.1,hS.2.symm.trans HA.2⟩
    · intro H a ha
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
      rw [thomSignAtom_actual_sign_iff,cadDerivativeAtomPolynomial_eval F hF]
      have hS:=cadStackSample_same_sign F hF C hC hN hCon k b hk i x y
      exact ⟨hS.1.trans (H i).1,hS.2.trans (H i).2⟩
  rw [He,cadFullDerivativePattern_iff_label F hF]
  have H:=cadStackSample_exact_label F C hN k b hk y
  constructor
  · intro h
    have hR:=congrArg (fun l=>l.1.val) h
    have hB:=congrArg Prod.snd h
    change realRootRank _ (cadStackSample (D:=D) F k b y.val)=realRootRank _ t at hR
    rw [H.1] at hR
    change decide (cadStackSample (D:=D) F k b y.val∈cadRealRootUnion (D:=D) F y.val)=decide (t∈_) at hB
    have hBb:decide (cadStackSample (D:=D) F k b y.val∈cadRealRootUnion (D:=D) F y.val)=b:=by
      cases b <;> simp_all
    exact ⟨hR.symm,hB.symm.trans hBb⟩
  · rintro ⟨hR,hB⟩
    apply Prod.ext
    · apply Fin.ext
      exact H.1.trans hR.symm
    · change decide (cadStackSample (D:=D) F k b y.val∈cadRealRootUnion (D:=D) F y.val)=decide (t∈_)
      have hBb:decide (cadStackSample (D:=D) F k b y.val∈cadRealRootUnion (D:=D) F y.val)=b:=by
        cases b <;> simp_all
      exact hBb.trans hB.symm

end
end R604
