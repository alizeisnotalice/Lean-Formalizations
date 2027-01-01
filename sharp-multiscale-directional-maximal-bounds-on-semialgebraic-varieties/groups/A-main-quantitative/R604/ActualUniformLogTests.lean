module
public import R604.ActualFiberDifferentiabilityQuery

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadUniformLogAtoms {n:ℕ}(a:SAExpr (n+2))(D:ℕ):Finset (MvPolynomial (Fin (n+2)) ℝ):=
  a.atoms.biUnion (fun p=>(Finset.univ:Finset (Fin (D+1))).image (cadGraphAtomDerivative p))

theorem cadUniformLogAtoms_card {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D):
    (cadUniformLogAtoms a D).card≤D*(D+1):=by
  unfold cadUniformLogAtoms
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun p hp=>Finset.card_image_le.trans (show (Finset.univ:Finset (Fin (D+1))).card≤D+1 by simp))).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (a.atoms_card.trans hS)

theorem cadUniformLogAtoms_degree {n D:ℕ}(a:SAExpr (n+2))(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p∈cadUniformLogAtoms a D):p.totalDegree≤2*D:=by
  obtain ⟨q,hq,hp⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  exact cadGraphAtomDerivative_degree q ((a.atoms_degree q hq).trans hD) i

def cadUniformLogTest {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):Fin 5→SAExpr (n+2):=
  ![cadSimpleAtomTest p,.gtZero (cadGraphDT p),.gtZero (cadGraphLogDen p),.gtZero (cadGraphDZ p),.gtZero (cadGraphLogNumer p)]

def cadUniformLogTestBudget (D:ℕ):ℕ:=6*D+10

theorem cadUniformLogTest_bound {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D)(i:Fin 5):
    (cadUniformLogTest p i).size≤cadUniformLogTestBudget D∧(cadUniformLogTest p i).degree≤cadUniformLogTestBudget D:=by
  fin_cases i
  · change (cadSimpleAtomTest p).size≤_∧(cadSimpleAtomTest p).degree≤_
    have H:=cadSimpleAtomTest_bound p hp
    unfold cadUniformLogTestBudget
    exact ⟨H.1.trans (by omega),H.2.trans (by omega)⟩
  · change (SAExpr.gtZero (cadGraphDT p)).size≤_∧(SAExpr.gtZero (cadGraphDT p)).degree≤_
    exact ⟨by simp [SAExpr.size,cadUniformLogTestBudget],(cadGraphDT_degree p).trans (hp.trans (by unfold cadUniformLogTestBudget;omega))⟩
  · change (SAExpr.gtZero (cadGraphLogDen p)).size≤_∧(SAExpr.gtZero (cadGraphLogDen p)).degree≤_
    exact ⟨by simp [SAExpr.size,cadUniformLogTestBudget],(cadGraphLogDen_degree p hp).trans (by unfold cadUniformLogTestBudget;omega)⟩
  · change (SAExpr.gtZero (cadGraphDZ p)).size≤_∧(SAExpr.gtZero (cadGraphDZ p)).degree≤_
    exact ⟨by simp [SAExpr.size,cadUniformLogTestBudget],(cadGraphDZ_degree p).trans (hp.trans (by unfold cadUniformLogTestBudget;omega))⟩
  · change (SAExpr.gtZero (cadGraphLogNumer p)).size≤_∧(SAExpr.gtZero (cadGraphLogNumer p)).degree≤_
    exact ⟨by simp [SAExpr.size,cadUniformLogTestBudget],(cadGraphLogNumer_degree p hp).trans (by unfold cadUniformLogTestBudget;omega)⟩

def cadUniformLogQueryBudget (n D:ℕ):ℕ:=cadQEBudget (n+1) (D+cadUniformLogTestBudget D+1)

def cadUniformLogQuery {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D)(i:Fin 5):SAExpr (n+1):=
  cadGraphQuery a (cadUniformLogTest p i) hS hD (cadUniformLogTest_bound p hp i).1 (cadUniformLogTest_bound p hp i).2

theorem cadUniformLogQuery_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D)(i:Fin 5):
    (cadUniformLogQuery a hS hD p hp i).size≤cadUniformLogQueryBudget n D∧(cadUniformLogQuery a hS hD p hp i).degree≤cadUniformLogQueryBudget n D:=cadGraphQuery_bound _ _ _ _ _ _

def cadUniformLogZeroQuery {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+1):=
  cadGraphQuery a (.eqZero (cadTupleVar (n:=n) (k:=2) 1)) hS hD (E:=cadUniformLogTestBudget D)
    (by simp [SAExpr.size,cadUniformLogTestBudget]) ((cadTupleVar_degree _).trans (by unfold cadUniformLogTestBudget;omega))

theorem cadUniformLogZeroQuery_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadUniformLogZeroQuery a hS hD).size≤cadUniformLogQueryBudget n D∧(cadUniformLogZeroQuery a hS hD).degree≤cadUniformLogQueryBudget n D:=cadGraphQuery_bound _ _ _ _ _ _

theorem cadUniformLogZeroQuery_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    {V:Set (Ambient n)}{l r:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}(ha:a.denotation=parameterizedScalarGraph V l r g)
    (y:Ambient n)(hy:y∈V)(t:ℝ)(ht:t∈Ioo (l y) (r y)):
    (cadUniformLogZeroQuery a hS hD).holds (concatAmbient y (scalarPoint t))↔g y t=0:=by
  unfold cadUniformLogZeroQuery
  erw [cadGraphQuery_exact _ _ _ _ _ _ ha y hy t ht]
  change saEval (cadTupleVar (n:=n) (k:=2) 1) (cadTuplePoint y ![t,g y t])=0↔_
  rw [cadTupleVar_eval]
  rfl

end
end R604
