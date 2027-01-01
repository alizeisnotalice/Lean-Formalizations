module
public import R604.ActualFarMarkerJoint
public import R604.ActualMarkerNearCoefficient

@[expose] public section
namespace R604
open Set Filter Polynomial MvPolynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

abbrev MarkerLinearSlots (n p:ℕ):=Fin n ⊕ ((Fin p×Fin n) ⊕ Fin p)

def markerReadX {n p:ℕ}(w:MarkerLinearSlots n p→ℝ):Ambient n:=
  WithLp.toLp 2 (fun i=>w (.inl i))
def markerReadU {n p:ℕ}(w:MarkerLinearSlots n p→ℝ)(j:Fin p):Ambient n:=
  WithLp.toLp 2 (fun i=>w (.inr (.inl (j,i))))
def markerReadA {n p:ℕ}(w:MarkerLinearSlots n p→ℝ)(j:Fin p):ℝ:=w (.inr (.inr j))

def markerLinearPack {n p:ℕ}(X:Ambient n)(U:Fin p→Ambient n)(a:Fin p→ℝ):MarkerLinearSlots n p→ℝ
  | .inl i=>X i
  | .inr (.inl (j,i))=>U j i
  | .inr (.inr j)=>a j

theorem markerLinearPack_X {n p:ℕ}(X:Ambient n)(U:Fin p→Ambient n)(a:Fin p→ℝ):
    markerReadX (markerLinearPack X U a)=X:=by ext i;rfl
theorem markerLinearPack_U {n p:ℕ}(X:Ambient n)(U:Fin p→Ambient n)(a:Fin p→ℝ):
    markerReadU (markerLinearPack X U a)=U:=by funext j;ext i;rfl
theorem markerLinearPack_A {n p:ℕ}(X:Ambient n)(U:Fin p→Ambient n)(a:Fin p→ℝ):
    markerReadA (markerLinearPack X U a)=a:=by funext j;rfl

theorem markerLinearPack_eta {n p:ℕ}(w:MarkerLinearSlots n p→ℝ):
    markerLinearPack (markerReadX w) (markerReadU w) (markerReadA w)=w:=by
  funext i
  rcases i with i|⟨j,i⟩|j <;> rfl

abbrev MarkerLinearDim (m n p:ℕ):=(m+2)+Fintype.card (MarkerLinearSlots n p)

def markerBaseY {m n p:ℕ}(i:Fin m):MvPolynomial (Fin (MarkerLinearDim m n p)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.castAdd 2 i))
def markerBaseT {m n p:ℕ}:MvPolynomial (Fin (MarkerLinearDim m n p)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.natAdd m (0:Fin 2)))
def markerBaseE {m n p:ℕ}:MvPolynomial (Fin (MarkerLinearDim m n p)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.natAdd m (1:Fin 2)))
def markerNamedX {m n p:ℕ}(i:Fin n):MvPolynomial (Fin (MarkerLinearDim m n p)) ℝ:=
  namedCoordinate (.inl i:MarkerLinearSlots n p)
def markerNamedU {m n p:ℕ}(j:Fin p)(i:Fin n):MvPolynomial (Fin (MarkerLinearDim m n p)) ℝ:=
  namedCoordinate (.inr (.inl (j,i)):MarkerLinearSlots n p)
def markerNamedA {m n p:ℕ}(j:Fin p):MvPolynomial (Fin (MarkerLinearDim m n p)) ℝ:=
  namedCoordinate (.inr (.inr j):MarkerLinearSlots n p)

theorem markerBaseY_eval {m n p:ℕ}(y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ):
    cadVectorEval (markerBaseY (m:=m) (n:=n) (p:=p)) (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))=y:=by
  ext i
  simp only [cadVectorEval,markerBaseY,PiLp.toLp_apply,saEval,MvPolynomial.eval_X,concatAmbient,Fin.addCases_left]
  exact cadTuplePoint_base y ![t,e] i

theorem markerBaseT_eval {m n p:ℕ}(y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ):
    saEval (markerBaseT (m:=m) (n:=n) (p:=p)) (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))=t:=by
  simp only [markerBaseT,saEval,MvPolynomial.eval_X,concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
  change cadTuplePoint y ![t,e] (Fin.natAdd m (0:Fin 2))=t
  rw [cadTuplePoint_suffix];rfl

theorem markerBaseE_eval {m n p:ℕ}(y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ):
    saEval (markerBaseE (m:=m) (n:=n) (p:=p)) (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))=e:=by
  simp only [markerBaseE,saEval,MvPolynomial.eval_X,concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
  change cadTuplePoint y ![t,e] (Fin.natAdd m (1:Fin 2))=e
  rw [cadTuplePoint_suffix];rfl

theorem markerNamedX_eval {m n p:ℕ}(y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ):
    cadVectorEval (markerNamedX (m:=m)) (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))=markerReadX w:=by
  ext i;simp [cadVectorEval,markerNamedX,namedCoordinate_eval,markerReadX]
theorem markerNamedU_eval {m n p:ℕ}(y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ)(j:Fin p):
    cadVectorEval (markerNamedU (m:=m) j) (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))=markerReadU w j:=by
  ext i;simp [cadVectorEval,markerNamedU,namedCoordinate_eval,markerReadU]
theorem markerNamedA_eval {m n p:ℕ}(y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ)(j:Fin p):
    saEval (markerNamedA (m:=m) j) (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))=markerReadA w j:=by
  simp [markerNamedA,namedCoordinate_eval,markerReadA]

def cadNearMarkerFormula {m n p:ℕ}(A:ℕ→SAExpr ((m+1)+n)):SAExpr (MarkerLinearDim m n p):=
  .conj ((A 0).subst (cadColumnSubst markerBaseY markerBaseT markerNamedX))
    (.conj (SAExpr.fixedAll (fun j:Fin p=>(A j.val).subst (cadColumnSubst markerBaseY markerBaseE (markerNamedU j))))
      (cadLinearRepresentationFormula markerNamedX markerNamedU markerNamedA))

theorem cadNearMarkerFormula_exact {m n p:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (y:Ambient m)(t e:ℝ)(w:MarkerLinearSlots n p→ℝ):
    (cadNearMarkerFormula A).holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))↔
      (A 0).holds (concatAmbient (cadTuplePoint y ![t]) (markerReadX w))∧
      (∀j:Fin p,(A j.val).holds (concatAmbient (cadTuplePoint y ![e]) (markerReadU w j)))∧
      markerReadX w=∑j:Fin p,markerReadA w j • markerReadU w j:=by
  unfold cadNearMarkerFormula
  simp only [SAExpr.holds,SAExpr.subst_holds,cadColumnSubst_eval,SAExpr.fixedAll_exact,
    cadLinearRepresentationFormula_exact,markerBaseY_eval,markerBaseT_eval,markerBaseE_eval,
    markerNamedX_eval,markerNamedU_eval,markerNamedA_eval]

def cadNearMarkerBudgetPoly (n p:ℕ):ℕ[X]:=
  Polynomial.C (6+3*n)+Polynomial.C (p+1)*(Polynomial.X+1)

theorem cadNearMarkerFormula_bound {m n p E:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (hAS:∀j,(A j).size≤E)(hAD:∀j,(A j).degree≤E):
    (cadNearMarkerFormula (p:=p) A).size≤(cadNearMarkerBudgetPoly n p).eval E∧
    (cadNearMarkerFormula (p:=p) A).degree≤(cadNearMarkerBudgetPoly n p).eval E:=by
  have hX:=cadColumnSubst_degree (L:=1) (markerBaseY (m:=m) (n:=n) (p:=p)) markerBaseT markerNamedX
    (by intro i;simp [markerBaseY]) (by simp [markerBaseT]) (fun i=>namedCoordinate_degree _)
  have hA:((A 0).subst (cadColumnSubst (markerBaseY (m:=m) (n:=n) (p:=p)) markerBaseT markerNamedX)).size≤E∧
    ((A 0).subst (cadColumnSubst (markerBaseY (m:=m) (n:=n) (p:=p)) markerBaseT markerNamedX)).degree≤E:=
      ⟨by simpa [SAExpr.subst_size] using hAS 0,(SAExpr.subst_degree _ hX _).trans (by simpa using hAD 0)⟩
  have hB:=SAExpr.fixedAll_bound (D:=E) (fun j:Fin p=>(A j.val).subst
    (cadColumnSubst (markerBaseY (m:=m) (n:=n) (p:=p)) markerBaseE (markerNamedU j))) (by
    intro j
    have hU:=cadColumnSubst_degree (L:=1) (markerBaseY (m:=m) (n:=n) (p:=p)) markerBaseE (markerNamedU j)
      (by intro i;simp [markerBaseY]) (by simp [markerBaseE]) (fun i=>namedCoordinate_degree _)
    exact ⟨by simpa [SAExpr.subst_size] using hAS j.val,(SAExpr.subst_degree _ hU _).trans (by simpa using hAD j.val)⟩)
  have hC:=cadLinearRepresentationFormula_bound (markerNamedX (m:=m) (n:=n) (p:=p)) markerNamedU markerNamedA
    (fun i=>(namedCoordinate_degree _).trans (by decide)) (fun j i=>namedCoordinate_degree _) (fun j=>namedCoordinate_degree _)
  simp only [Fintype.card_fin] at hB
  simp only [cadNearMarkerFormula,SAExpr.size,SAExpr.degree,max_le_iff,cadNearMarkerBudgetPoly,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_natCast,Polynomial.eval_one]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [hA.1,hA.2,hB.1,hB.2,hC.1,hC.2]

end
end R604
