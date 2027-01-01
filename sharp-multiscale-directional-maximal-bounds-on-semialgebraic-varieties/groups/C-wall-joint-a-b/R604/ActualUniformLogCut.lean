module
public import R604.ActualUniformLogTests

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadUniformLogDiffBudget (n D:ℕ):ℕ:=cadQEBudget (n+1) (cadQEBudget (n+2) (cadDerivativeBudget n D))

def cadUniformLogRowCut {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D)(y:Ambient n):Finset ℝ:=
  cadParameterizedCoefficientCut p (2*D) y∪(Finset.univ:Finset (Fin 5)).biUnion (fun i=>cadUniformBooleanCut (cadUniformLogQuery a hS hD p hp i) y)

def cadUniformLogRowCutCardBudget (n D:ℕ):ℕ:=(2*D+1)*(2*D)+5*(cadUniformLogQueryBudget n D)^2

theorem cadUniformLogRowCut_card {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D)(y:Ambient n):
    (cadUniformLogRowCut a hS hD p hp y).card≤cadUniformLogRowCutCardBudget n D:=by
  unfold cadUniformLogRowCut cadUniformLogRowCutCardBudget
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add (cadParameterizedCoefficientCut_card p hp y)
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun i hi=>cadUniformBooleanCut_card _ (cadUniformLogQuery_bound a hS hD p hp i).1
    (cadUniformLogQuery_bound a hS hD p hp i).2 y)).trans
  simp

def cadUniformLogCut {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n):Finset ℝ:=
  insert 0 (cadUniformBooleanCut (cadGraphDifferentiabilityQuery a hS hD) y∪
    cadUniformBooleanCut (cadUniformLogZeroQuery a hS hD) y∪
      (cadUniformLogAtoms a D).attach.biUnion (fun p=>cadUniformLogRowCut a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y))

def cadUniformLogCutCardBudget (n D:ℕ):ℕ:=1+(cadUniformLogDiffBudget n D)^2+(cadUniformLogQueryBudget n D)^2+D*(D+1)*cadUniformLogRowCutCardBudget n D

theorem cadUniformLogCut_card {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n):
    (cadUniformLogCut a hS hD y).card≤cadUniformLogCutCardBudget n D:=by
  unfold cadUniformLogCut cadUniformLogCutCardBudget
  have hDiff:=cadUniformBooleanCut_card (cadGraphDifferentiabilityQuery a hS hD) (cadGraphDifferentiabilityQuery_bound a hS hD).1 (cadGraphDifferentiabilityQuery_bound a hS hD).2 y
  have hZero:=cadUniformBooleanCut_card (cadUniformLogZeroQuery a hS hD) (cadUniformLogZeroQuery_bound a hS hD).1 (cadUniformLogZeroQuery_bound a hS hD).2 y
  have hRows:((cadUniformLogAtoms a D).attach.biUnion (fun p=>cadUniformLogRowCut a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y)).card≤D*(D+1)*cadUniformLogRowCutCardBudget n D:=by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun p hp=>cadUniformLogRowCut_card a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y)).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_attach]
    exact Nat.mul_le_mul_right _ (cadUniformLogAtoms_card a hS)
  have H:=Finset.card_insert_le (0:ℝ) (cadUniformBooleanCut (cadGraphDifferentiabilityQuery a hS hD) y∪cadUniformBooleanCut (cadUniformLogZeroQuery a hS hD) y∪
      (cadUniformLogAtoms a D).attach.biUnion (fun p=>cadUniformLogRowCut a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y))
  have H2:=Finset.card_union_le (cadUniformBooleanCut (cadGraphDifferentiabilityQuery a hS hD) y∪cadUniformBooleanCut (cadUniformLogZeroQuery a hS hD) y)
      ((cadUniformLogAtoms a D).attach.biUnion (fun p=>cadUniformLogRowCut a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y))
  have H3:=Finset.card_union_le (cadUniformBooleanCut (cadGraphDifferentiabilityQuery a hS hD) y) (cadUniformBooleanCut (cadUniformLogZeroQuery a hS hD) y)
  change _≤(cadUniformLogDiffBudget n D)^2 at hDiff
  omega

theorem cadUniformLogCut_excludes_diff {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n){t:ℝ}(ht:t∉cadUniformLogCut a hS hD y):
    t∉cadUniformBooleanCut (cadGraphDifferentiabilityQuery a hS hD) y:=by
  intro H
  apply ht
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ H))

theorem cadUniformLogCut_excludes_zero {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n){t:ℝ}(ht:t∉cadUniformLogCut a hS hD y):
    t∉cadUniformBooleanCut (cadUniformLogZeroQuery a hS hD) y:=by
  intro H
  apply ht
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ H))

theorem cadUniformLogCut_excludes_row {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n)
    (p:MvPolynomial (Fin (n+2)) ℝ)(hp:p∈cadUniformLogAtoms a D){t:ℝ}(ht:t∉cadUniformLogCut a hS hD y):
    t∉cadUniformLogRowCut a hS hD p (cadUniformLogAtoms_degree a hD p hp) y:=by
  intro H
  apply ht
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,H⟩

end
end R604
