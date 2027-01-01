module
public import R604.ActualTriangularAlgebraicLift

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadLiftedCarrierPolynomials {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):
    List (MvPolynomial (Fin (n+1)) ℝ):=
  cadJacobianInversePolynomial e eqn ::
    (cadNonfreeCoords e).toList.map (fun j=>cadCastSuccPolynomial (cadFullPrefixPolynomial j (eqn j)))

def cadLiftedCarrierExpr {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):SAExpr (n+1):=
  SAExpr.andList ((cadLiftedCarrierPolynomials e eqn).map SAExpr.eqZero)

def cadLiftedCarrier {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):Set (Ambient (n+1)):=
  (cadLiftedCarrierExpr e eqn).denotation

theorem cadLiftedCarrier_exact {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(z:Ambient (n+1)):
    z∈cadLiftedCarrier e eqn↔
      z (Fin.last n)*saEval (cadTriangularJacobian e eqn) (parameterBase z)=1∧
      ∀j,j∉Set.range e→(cadEquationFiber j (eqn j) (parameterBase z)).eval (parameterBase z j)=0:=by
  change (cadLiftedCarrierExpr e eqn).holds z↔_
  simp only [cadLiftedCarrierExpr,SAExpr.andList_exact,List.mem_map,forall_exists_index]
  have hMain:saEval (cadJacobianInversePolynomial e eqn) z=0↔
      z (Fin.last n)*saEval (cadTriangularJacobian e eqn) (parameterBase z)=1:=by
    rw [cadJacobianInversePolynomial_eval,sub_eq_zero]
  have hOthers:∀j,saEval (cadCastSuccPolynomial (cadFullPrefixPolynomial j (eqn j))) z=
      (cadEquationFiber j (eqn j) (parameterBase z)).eval (parameterBase z j):=fun j=>by
    rw [cadCastSuccPolynomial_eval,cadFullPrefixPolynomial_eval]
  constructor
  · intro H
    refine ⟨hMain.mp (H _ _ ⟨List.mem_cons_self ..,rfl⟩),?_⟩
    intro j hj
    rw [←hOthers j]
    change SAExpr.holds z (.eqZero (cadCastSuccPolynomial (cadFullPrefixPolynomial j (eqn j))))
    apply H _ _
    refine ⟨?_,rfl⟩
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨j,by rw [Finset.mem_toList, cadNonfreeCoords,Finset.mem_filter];exact ⟨Finset.mem_univ _,hj⟩,rfl⟩
  · rintro ⟨h1,h2⟩ B p ⟨hp,rfl⟩
    change saEval p z=0
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hMain.mpr h1
    · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hp
      rw [hOthers]
      exact h2 j (by simpa [cadNonfreeCoords] using hj)

theorem cadLiftedCarrierPolynomial_count {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):
    (cadLiftedCarrierPolynomials e eqn).length≤n+1:=by
  simp only [cadLiftedCarrierPolynomials,List.length_cons,List.length_map,Finset.length_toList]
  exact Nat.add_le_add_right ((Finset.card_filter_le _ _).trans_eq (by simp)) 1

def cadLiftedCarrierBudget (n B:ℕ):ℕ:=
  1+(n+1)*(2+n*(2*(B+1))+B)

theorem cadLiftedCarrierPolynomial_degree {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B)
    (p:MvPolynomial (Fin (n+1)) ℝ)(hp:p∈cadLiftedCarrierPolynomials e eqn):
    p.totalDegree≤1+n*(2*(B+1))+B:=by
  rcases List.mem_cons.mp hp with rfl|hp
  · exact (cadJacobianInversePolynomial_degree e eqn hB).trans (Nat.le_add_right _ _)
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hp
    exact ((cadCastSuccPolynomial_degree _).trans ((cadFullPrefixPolynomial_degree _ _).trans (hB j))).trans
      (Nat.le_add_left _ _)

theorem cadLiftedCarrier_semialgebraic {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B):
    SemialgebraicComplexity (cadLiftedCarrierBudget n B) (cadLiftedCarrier e eqn):=by
  let M:=1+n*(2*(B+1))+B
  have hM:∀a∈(cadLiftedCarrierPolynomials e eqn).map SAExpr.eqZero,a.size≤M∧a.degree≤M:=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
    exact ⟨by simp [SAExpr.size];unfold M;omega,cadLiftedCarrierPolynomial_degree e eqn hB p hp⟩
  have H:=SAExpr.andList_bound _ hM
  have hCount: ((cadLiftedCarrierPolynomials e eqn).map SAExpr.eqZero).length≤n+1:=by
    rw [List.length_map]
    exact cadLiftedCarrierPolynomial_count e eqn
  refine ⟨cadLiftedCarrierExpr e eqn,?_,?_,rfl⟩
  · apply H.1.trans
    have hEq:cadLiftedCarrierBudget n B=1+(n+1)*(M+1):=by unfold cadLiftedCarrierBudget M;ring
    rw [hEq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (M+1) hCount) _
  · apply H.2.trans
    have hEq:cadLiftedCarrierBudget n B=1+(n+1)*(M+1):=by unfold cadLiftedCarrierBudget M;ring
    rw [hEq]
    nlinarith

/-- Exact original uJ=1 algebraic lift: all prepared coordinates are
genuine simple roots, the extra coordinate is the inverse of the
actual triangular Jacobian product, and the whole algebraic carrier
(not only the prepared cell) has dimension bounded by the free count. -/
theorem actual_cad_lifted_carrier_dimension {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B):
    realDimensionLE (cadLiftedCarrier e eqn) m:=by
  let E:(j:Fin (n+1))→MvPolynomial (Fin (j.val+1)) ℝ:=
    Fin.lastCases (cadJacobianInversePolynomial e eqn) eqn
  let e':Fin m↪Fin (n+1):=e.trans Fin.castSuccEmb
  apply actual_triangular_semialgebraic_dimension e' E _ (cadLiftedCarrier_semialgebraic e eqn hB)
  intro z hz j hj
  have ⟨hInv,hEq⟩:=(cadLiftedCarrier_exact e eqn z).mp hz
  have hJ:saEval (cadTriangularJacobian e eqn) (parameterBase z)≠0:=by
    intro H
    rw [H,mul_zero] at hInv
    norm_num at hInv
  induction j using Fin.lastCases with
  | cast j=>
    have hj':j∉Set.range e:=by
      rintro ⟨q,hq⟩
      exact hj ⟨q,congrArg Fin.castSucc hq⟩
    simp only [E,Fin.lastCases_castSucc,cadEquationSimpleAt_castSucc]
    exact ⟨hEq j hj',(cadTriangularJacobian_ne_zero_iff e eqn _).mp hJ j hj'⟩
  | last=>
    simp only [E,Fin.lastCases_last,cadEquationSimpleAt,cadEquationFiber,cadPrefixBefore_last]
    rw [cadJacobianInversePolynomial_specialize]
    refine ⟨?_,?_⟩
    · simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one]
      first | exact sub_eq_zero.mpr hInv | exact sub_eq_zero.mpr ((mul_comm _ _).trans hInv)
    · simp [Polynomial.derivative_mul,hJ]

theorem CADTriangularChart.exists_lifted_point {n B:ℕ}{S:Set (Ambient n)}
    (A:CADTriangularChart S B)(x:Ambient n)(hx:x∈S):
    ∃z∈cadLiftedCarrier A.chart.e A.eqn,parameterBase z=x:=by
  let J:=saEval (cadTriangularJacobian A.chart.e A.eqn) x
  have hJ:J≠0:=(cadTriangularJacobian_ne_zero_iff A.chart.e A.eqn x).mpr
    (fun j hj=>(A.simple_owned j hj x hx).2)
  let z:=concatAmbient x (scalarPoint J⁻¹)
  refine ⟨z,?_,parameterBase_concat x _⟩
  apply (cadLiftedCarrier_exact A.chart.e A.eqn z).mpr
  change z (Fin.last n)*saEval (cadTriangularJacobian A.chart.e A.eqn) (parameterBase z)=1∧_
  unfold z
  rw [concatAmbient_last,parameterBase_concat]
  exact ⟨inv_mul_cancel₀ hJ,fun j hj=>(A.simple_owned j hj x hx).1⟩

end
end R604
