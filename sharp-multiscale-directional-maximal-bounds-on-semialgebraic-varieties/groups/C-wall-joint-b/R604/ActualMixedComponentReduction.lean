module
public import R604.ActualLiftedWallTransfer

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def actualAlgebraicZeroSet {n:ℕ}(P:List (MvPolynomial (Fin n) ℝ)):Set (Ambient n):=
  {x|∀p∈P,saEval p x=0}

theorem cadLiftedCarrier_algebraic {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n) → MvPolynomial (Fin (j.val+1)) ℝ):
    cadLiftedCarrier e eqn=actualAlgebraicZeroSet (cadLiftedCarrierPolynomials e eqn):=by
  ext z
  change (cadLiftedCarrierExpr e eqn).holds z↔_
  rw [cadLiftedCarrierExpr,SAExpr.andList_exact]
  constructor
  · intro H p hp
    exact H _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro H A hA
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hA
    exact H p hp

/-- Precisely the outstanding fixed-dimensional mixed-degree algebraic
component theorem needed by Lemma 3.1. This is a proposition naming
the missing external mathematical proof, not a postulated axiom. -/
def ActualMixedAlgebraicComponentBound (n:ℕ):Prop:=
  ∃c:ℕ,∀(P:List (MvPolynomial (Fin n) ℝ))(b:SAExpr n)(Q:MvPolynomial (Fin n) ℝ)
    (D L a:ℕ),P.length≤D → (∀p∈P,p.totalDegree≤D) → b.size≤D → b.degree≤D → 
      Q.totalDegree≤L → 1≤L → realDimensionLE (actualAlgebraicZeroSet P) a → 
      let S:={x∈actualAlgebraicZeroSet P|b.holds x∧saEval Q x≠0}
      Finite (actualTopologicalComponents S)∧
      Nat.card (actualTopologicalComponents S)≤c*(D+1)^c*L^a

def actualMixedPreparationBudget (n D:ℕ):ℕ:=
  let B:=cadBudget n D
  cadLiftedCarrierBudget n B+B+n+2

/-- Exact formal reduction of the original branch theorem to the
unproved mixed-degree algebraic component theorem. All preparation,
triangular equations, non-nullifying algebraic lift, dimension
and component recombination are derived; the hypothesis hBB is the
remaining named mathematical dependency and no original theorem is
claimed from this conditional receiver alone. -/
theorem actual_branch_count_reduction_to_mixed_component_theorem {n:ℕ}
    (hBB:ActualMixedAlgebraicComponentBound (n+1)):
    ∃c:ℕ,∀{Y:Set (Ambient n)}{D a L:ℕ}
      (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y a)
      (Q:MvPolynomial (Fin n) ℝ)(hL:Q.totalDegree≤L)(hL1:1≤L),
      let Z:={x∈Y|saEval Q x≠0}
      Finite (actualTopologicalComponents Z)∧
      Nat.card (actualTopologicalComponents Z)≤
        cadBudget n D*(c*(actualMixedPreparationBudget n D+1)^c*L^a):=by
  obtain ⟨c,hc⟩:=hBB
  refine ⟨c,?_⟩
  intro Y D a L hY hDim Q hL hL1
  obtain ⟨T,hT,hProp,hCover,hUnique⟩:=actual_cad_triangular_partition_preparation hY hDim
  let Z:={x∈Y|saEval Q x≠0}
  let F:SAExpr n → Set (Ambient n):=fun A=>{x∈A.denotation|saEval Q x≠0}
  let H:=c*(actualMixedPreparationBudget n D+1)^c*L^a
  have hEach:∀A∈T,Finite (actualTopologicalComponents (F A))∧
      Nat.card (actualTopologicalComponents (F A))≤H:=by
    intro A hA
    obtain ⟨hSub,hNon,hConn,hS,hD,X,hM,hDom⟩:=hProp A hA
    let P:=cadLiftedCarrierPolynomials X.chart.e X.eqn
    let b:=cadLiftBaseExpr A
    let Q':=cadCastSuccPolynomial Q
    let M:=actualMixedPreparationBudget n D
    let B:=cadBudget n D
    have hM0:n+1≤M:=by
      change n+1≤cadLiftedCarrierBudget n B+B+n+2
      omega
    have hMB:B≤M:=by
      change B≤cadLiftedCarrierBudget n B+B+n+2
      omega
    have hCount:P.length≤M:=(cadLiftedCarrierPolynomial_count _ _).trans hM0
    have hDeg:∀p∈P,p.totalDegree≤M:=by
      intro p hp
      apply (cadLiftedCarrierPolynomial_degree X.chart.e X.eqn X.degree_bound p hp).trans
      unfold M actualMixedPreparationBudget cadLiftedCarrierBudget
      change 1+n*(2*(B+1))+B≤1+(n+1)*(2+n*(2*(B+1))+B)+B+n+2
      have H:2+n*(2*(B+1))+B≤(n+1)*(2+n*(2*(B+1))+B):=by
        rw [Nat.add_mul,one_mul]
        omega
      omega
    have hbS:b.size≤M:=by
      change (cadLiftBaseExpr A).size≤M
      rw [cadLiftBaseExpr_size]
      exact hS.trans hMB
    have hbD:b.degree≤M:=(cadLiftBaseExpr_degree A).trans (hD.trans hMB)
    have hQ':Q'.totalDegree≤L:=(cadCastSuccPolynomial_degree Q).trans hL
    have hDim':realDimensionLE (actualAlgebraicZeroSet P) a:=by
      rw [←cadLiftedCarrier_algebraic]
      have hh:=actual_cad_lifted_carrier_dimension X.chart.e X.eqn X.degree_bound
      exact fun j hj=>hh j (hM.trans_lt hj)
    have HH:=hc P b Q' M L a hCount hDeg hbS hbD hQ' hL1 hDim'
    have hRep:cadLiftedCellWall X Q={z∈actualAlgebraicZeroSet P|b.holds z∧saEval Q' z≠0}:=by
      rw [←cadLiftedCarrier_algebraic]
      exact actual_lifted_cell_wall_representation X A rfl Q
    have hFin:Finite (actualTopologicalComponents (cadLiftedCellWall X Q)):=hRep.symm ▸ HH.1
    have H1:=cadLiftedCellWall_components_le X Q hFin
    refine ⟨H1.1,H1.2.trans ?_⟩
    rw [hRep]
    exact HH.2
  have hEq:Z=⋃A∈T,F A:=by
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩:=hCover x hx.1
      exact Set.mem_iUnion₂.mpr ⟨A,hA,hxA,hx.2⟩
    · intro hx
      obtain ⟨A,hA,hxA⟩:=Set.mem_iUnion₂.mp hx
      exact ⟨(hProp A hA).1 hxA.1,hxA.2⟩
  have HH:=actual_components_finite_union T F H (fun A hA=>(hEach A hA).1)
    (fun A hA=>(hEach A hA).2)
  rw [←hEq] at HH
  exact ⟨HH.1,HH.2.trans (Nat.mul_le_mul_right _ hT)⟩

end
end R604
