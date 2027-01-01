module
public import R604.ActualCADRootGraphCover

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadFiniteFiberGraphBudget (n D:ℕ):ℕ:=
  let B:=cadBudget n (cadProjectionBudget D)
  1+B*D*(D+1)*D+B+2+D*(D+1)*(2*D+2)+(2*D+1)

def cadFiniteFiberGraphBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadBudgetPoly n).comp cadProjectionBudgetPoly
  1+B*X*(X+1)*X+B+2+X*(X+1)*(2*X+2)+(2*X+1)

theorem cadFiniteFiberGraphBudgetPoly_eval (n D:ℕ):(cadFiniteFiberGraphBudgetPoly n).eval D=cadFiniteFiberGraphBudget n D:=by
  simp [cadFiniteFiberGraphBudgetPoly,cadFiniteFiberGraphBudget,Polynomial.eval_comp,cadProjectionBudgetPoly_eval,cadBudgetPoly_eval]

/-- A finite-fiber Boolean relation is covered, on every genuinely
finite fiber, by polynomially many jointly semialgebraic SINGLE-VALUED
root graphs of polynomial description complexity. The same family
is selected for all parameters; no variable-length quantified roster. -/
theorem actual_quantitative_finite_fiber_root_graphs {n D:ℕ}(a:SAExpr (n+1))(hS:a.size≤D)(hD:a.degree≤D):
    ∃L:Finset (SAExpr (n+1)),L.card≤(cadFiniteFiberGraphBudgetPoly n).eval D∧
      (∀A∈L,lastCoordinateGraph A.denotation∧A.denotation⊆a.denotation∧A.size≤(cadFiniteFiberGraphBudgetPoly n).eval D∧A.degree≤(cadFiniteFiberGraphBudgetPoly n).eval D)∧
      ∀y:Ambient n,Set.Finite {t:ℝ|a.holds (concatAmbient y (scalarPoint t))}→∀t:ℝ,a.holds (concatAmbient y (scalarPoint t))→∃A∈L,A.holds (concatAmbient y (scalarPoint t)):=by
  let s:=a.atoms.card
  let e:=Fintype.equivFin (↥a.atoms)
  let F:Fin s→MvPolynomial (Fin (n+1)) ℝ:=fun i=>(e.symm (Fin.cast (Fintype.card_coe _).symm i)).val
  have hs:s≤D:=a.atoms_card.trans hS
  have hF:∀i,(F i).totalDegree≤D:=fun i=>(a.atoms_degree _ (e.symm (Fin.cast (Fintype.card_coe _).symm i)).property).trans hD
  have hAtom:∀p∈a.atoms,∃i,F i=p:=by
    intro p hp
    refine ⟨Fin.cast (Fintype.card_coe _) (e ⟨p,hp⟩),?_⟩
    simp [F]
  let I:=CADProjectionIndex s D
  let Q:=cadProjectionBudget D
  let P:Fin (Fintype.card I)→MvPolynomial (Fin n) ℝ:=fun j=>cadProjectionFamily (D:=D) F ((Fintype.equivFin I).symm j)
  have hP:∀i,(P i).totalDegree≤Q:=by
    intro i
    exact (cadProjectionFamily_degree F hF _).trans (by unfold Q cadProjectionBudget;omega)
  obtain ⟨T,hTC,hProp,hCover⟩:=actual_cad_bounded_cover n Q _ (cadProjectionBudget_card hs) P hP
  let B:=cadBudget n Q
  have hCell:∀A∈T,CADCellInvariant (cadProjectionFamily (D:=D) F) A:=by
    intro A hA
    have H:=(hProp A hA).1
    refine ⟨H.1,H.2.1,?_⟩
    intro i x hx y hy
    simpa [P] using H.2.2 ((Fintype.equivFin I) i) x hx y hy
  have hE:∀A:T,∃K:Finset (SAExpr (n+1)),K.card≤s*(D+1)*D∧
      (∀G∈K,lastCoordinateGraph G.denotation∧CADCellInvariant F G∧G.size≤A.val.size+2+s*(D+1)*(2*D+2)∧G.degree≤max A.val.degree (2*D+1))∧
      ∀y t,A.val.holds y→t∈cadRealRootUnion (D:=D) F y→∃G∈K,G.holds (concatAmbient y (scalarPoint t)):=
    fun A=>actual_cad_root_graph_one_base A.val F hF (hCell A.val A.property)
  choose K hKC hKP hKCv using hE
  let U:=T.attach.biUnion K
  let L:=U.filter (fun G=>∃x∈G.denotation,a.holds x)
  have hU:U.card≤B*(s*(D+1)*D):=by
    unfold U
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun A hA=>hKC A)).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_attach]
    exact Nat.mul_le_mul_right _ hTC
  have hBudget: B*D*(D+1)*D≤cadFiniteFiberGraphBudget n D:=by
    unfold B Q cadFiniteFiberGraphBudget
    dsimp only
    omega
  refine ⟨L,?_,?_,?_⟩
  · rw [cadFiniteFiberGraphBudgetPoly_eval]
    apply (Finset.card_filter_le _ _).trans (hU.trans ?_)
    have HH:=Nat.mul_le_mul_right B (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (D+1) hs))
    calc
      _≤B*(D*(D+1)*D):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (D+1) hs))
      _=_:=by ring
      _≤_:=hBudget
  · intro G hG
    obtain ⟨hGU,x,hx,hax⟩:=Finset.mem_filter.mp hG
    obtain ⟨A,hA,hGK⟩:=Finset.mem_biUnion.mp hGU
    have H:=hKP A G hGK
    have HA:=hProp A.val A.property
    rw [cadFiniteFiberGraphBudgetPoly_eval]
    refine ⟨H.1,?_,?_,?_⟩
    · intro z hz
      exact (a.holds_same_atom_signs x z (fun p hp=>by obtain ⟨i,rfl⟩:=hAtom p hp;exact H.2.1.2.2 i x hx z hz)).mp hax
    · have H1:=H.2.2.1
      have H2:=HA.2.1
      have H3:=Nat.mul_le_mul_right (2*D+2) (Nat.mul_le_mul_right (D+1) hs)
      unfold cadFiniteFiberGraphBudget
      change _≤1+B*D*(D+1)*D+B+2+D*(D+1)*(2*D+2)+(2*D+1)
      omega
    · have H1:=H.2.2.2
      have H2:=HA.2.2
      unfold cadFiniteFiberGraphBudget
      change _≤1+B*D*(D+1)*D+B+2+D*(D+1)*(2*D+2)+(2*D+1)
      omega
  · intro y hFin t ht
    obtain ⟨p,hpa,hNZ,hZero⟩:=actual_finite_fiber_active_atom a y t ht hFin
    obtain ⟨i,rfl⟩:=hAtom p hpa
    have hRoot:t∈cadRealRootUnion (D:=D) F y:=by
      unfold cadRealRootUnion
      apply Finset.mem_biUnion.mpr
      refine ⟨(i,0),Finset.mem_univ _,?_⟩
      have he:cadSpecializedRealPolynomial (D:=D) F (i,0) y=parameterPolynomialSpecialize (splitLastPolynomial (F i)) y:=by rw [cadSpecializedRealPolynomial_iterated_derivative];rfl
      rw [he]
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hNZ).mpr hZero)
    obtain ⟨A,hAT,hAy⟩:=hCover y
    obtain ⟨G,hGK,hGy⟩:=hKCv ⟨A,hAT⟩ y t hAy hRoot
    refine ⟨G,Finset.mem_filter.mpr ⟨?_,concatAmbient y (scalarPoint t),hGy,ht⟩,hGy⟩
    exact Finset.mem_biUnion.mpr ⟨⟨A,hAT⟩,Finset.mem_attach _ _,hGK⟩

end
end R604
