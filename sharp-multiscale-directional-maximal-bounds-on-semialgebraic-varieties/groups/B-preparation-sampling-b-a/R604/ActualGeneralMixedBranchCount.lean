module
public import R604.ActualPreparedMixedWallCount

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def actualBranchDomainBudget (n D:ℕ):ℕ:=
  ∑i:Fin (n+1),cadExistBlockBudget i.val n (cadBudget n D+2*i.val+2)

def actualBranchDomainBudgetPoly (n:ℕ):ℕ[X]:=
  ∑i:Fin (n+1),(cadExistBlockBudgetPoly i.val n).comp (cadBudgetPoly n+Polynomial.C (2*i.val+2))

theorem actualBranchDomainBudgetPoly_eval (n D:ℕ):
    (actualBranchDomainBudgetPoly n).eval D=actualBranchDomainBudget n D:=by
  unfold actualBranchDomainBudgetPoly actualBranchDomainBudget
  change (Polynomial.evalRingHom D) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change ((cadExistBlockBudgetPoly i.val n).comp (cadBudgetPoly n+Polynomial.C (2*i.val+2))).eval D = _
  simp [Polynomial.eval_comp,cadExistBlockBudgetPoly_eval,cadBudgetPoly_eval,Nat.add_assoc]

def actualBranchFrameBudgetPoly (n:ℕ):ℕ[X]:=
  1+Polynomial.C n*(2*(cadBudgetPoly n+1))+cadBudgetPoly n

theorem actualBranchFrameBudgetPoly_eval (n D:ℕ):
    (actualBranchFrameBudgetPoly n).eval D=cadFrameDegreeStep n (cadBudget n D):=by
  simp [actualBranchFrameBudgetPoly,cadFrameDegreeStep,cadBudgetPoly_eval]

def actualBranchCoefficientPoly (n:ℕ):ℕ[X]:=
  cadBudgetPoly n*(2*(actualBranchDomainBudgetPoly n)^2+Polynomial.C n*actualBranchFrameBudgetPoly n+5)^n*
    (actualBranchFrameBudgetPoly n+1)^(n+1)

theorem actualBranchCoefficientPoly_eval (n D:ℕ):
    (actualBranchCoefficientPoly n).eval D=
      cadBudget n D*(2*(actualBranchDomainBudget n D)^2+n*cadFrameDegreeStep n (cadBudget n D)+5)^n*
        (cadFrameDegreeStep n (cadBudget n D)+1)^(n+1):=by
  simp [actualBranchCoefficientPoly,cadBudgetPoly_eval,actualBranchDomainBudgetPoly_eval,actualBranchFrameBudgetPoly_eval]

/-- Full arbitrary fixed ambient dimension, genuine intrinsic dimension,
exact polynomial dependence on original semialgebraic complexity and
wall degree exponent a. No Barone--Basu or mixed-degree premise. -/
theorem actual_general_mixed_branch_count {n D a L:ℕ}{Y:Set (Ambient n)}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y a)
    (Q:MvPolynomial (Fin n) ℝ)(hL:Q.totalDegree≤L)(hL1:1≤L):
    Finite (actualTopologicalComponents {x∈Y|saEval Q x≠0})∧
    Nat.card (actualTopologicalComponents {x∈Y|saEval Q x≠0})≤(actualBranchCoefficientPoly n).eval D*L^a:=by
  obtain ⟨T,hT,hProp,hCover,hUnique⟩:=actual_cad_triangular_partition_preparation hY hDim
  let Z:={x∈Y|saEval Q x≠0}
  let F:SAExpr n→Set (Ambient n):=fun A=>{x∈A.denotation|saEval Q x≠0}
  let B:=cadBudget n D
  let M:=actualBranchDomainBudget n D
  let C:=cadFrameDegreeStep n B
  let H:=(2*M^2+n*C+5)^n*(C+1)^(n+1)*L^a
  have hEach:∀A∈T,Finite (actualTopologicalComponents (F A))∧Nat.card (actualTopologicalComponents (F A))≤H:=by
    intro A hA
    obtain ⟨hSub,hNon,hConn,hS,hD,X,hM,hDom⟩:=hProp A hA
    obtain ⟨b,hbS,hbD,hb⟩:=hDom
    have hmn:X.chart.m≤n:=by simpa using Fintype.card_le_of_injective X.chart.e X.chart.e.injective
    let i:Fin (n+1):=⟨X.chart.m,by omega⟩
    have hBD:cadExistBlockBudget X.chart.m n (B+2*X.chart.m+2)≤M:=by
      unfold M actualBranchDomainBudget
      exact Finset.single_le_sum (f:=fun i:Fin (n+1)=>cadExistBlockBudget i.val n (B+2*i.val+2))
        (fun j hj=>Nat.zero_le _) (Finset.mem_univ i)
    have hP:=X.chart.barrierWall_degree b (hbS.trans hBD) (hbD.trans hBD) Q hL
    have HC:=actual_prepared_mixed_wall_bound X b hb Q hP
    refine ⟨HC.1,HC.2.trans ?_⟩
    unfold preparedMixedWallBudget H
    change (2*(L+M^2)+2+n*C+1)^X.chart.m*(C+1)^(n+1)≤_
    have hBase:2*(L+M^2)+2+n*C+1≤(2*M^2+n*C+5)*L:=by
      nlinarith [Nat.mul_le_mul_left (2*M^2+n*C+3) hL1]
    have hPow:=Nat.pow_le_pow_left hBase X.chart.m
    rw [mul_pow] at hPow
    have hCm: (2*M^2+n*C+5)^X.chart.m≤(2*M^2+n*C+5)^n:=Nat.pow_le_pow_right (by omega) hmn
    have hLm:L^X.chart.m≤L^a:=Nat.pow_le_pow_right hL1 hM
    calc
      _≤((2*M^2+n*C+5)^X.chart.m*L^X.chart.m)*(C+1)^(n+1):=Nat.mul_le_mul_right _ hPow
      _≤((2*M^2+n*C+5)^n*L^a)*(C+1)^(n+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul hCm hLm)
      _=_:=by ring
  have hEq:Z=⋃A∈T,F A:=by
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩:=hCover x hx.1
      exact Set.mem_iUnion₂.mpr ⟨A,hA,hxA,hx.2⟩
    · intro hx
      obtain ⟨A,hA,hxA⟩:=Set.mem_iUnion₂.mp hx
      exact ⟨(hProp A hA).1 hxA.1,hxA.2⟩
  have HH:=actual_components_finite_union T F H (fun A hA=>(hEach A hA).1) (fun A hA=>(hEach A hA).2)
  rw [←hEq] at HH
  refine ⟨HH.1,HH.2.trans ?_⟩
  rw [actualBranchCoefficientPoly_eval]
  calc
    _≤B*H:=Nat.mul_le_mul_right _ hT
    _=_:=by unfold H B M C;ring
end
end R604
