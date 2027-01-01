module
public import R604.ActualPreparedGradientPolynomials

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadExtendedEquations {n m:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ):
    (j:Fin (n+1))→MvPolynomial (Fin (j.val+1)) ℝ:=
  Fin.lastCases (cadJacobianInversePolynomial e eqn) eqn

theorem cadExtendedEquations_simple {n m:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (z:Ambient (n+1))(hz:z∈cadLiftedCarrier e eqn)(j:Fin (n+1))(hj:j∉Set.range (e.trans Fin.castSuccEmb)):
    cadEquationSimpleAt j (cadExtendedEquations e eqn j) z:=by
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
    simp only [cadExtendedEquations,Fin.lastCases_castSucc,cadEquationSimpleAt_castSucc]
    exact ⟨hEq j hj',(cadTriangularJacobian_ne_zero_iff e eqn _).mp hJ j hj'⟩
  | last=>
    simp only [cadExtendedEquations,Fin.lastCases_last,cadEquationSimpleAt,cadEquationFiber,cadPrefixBefore_last]
    rw [cadJacobianInversePolynomial_specialize]
    refine ⟨?_,?_⟩
    · simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one]
      first | exact sub_eq_zero.mpr hInv | exact sub_eq_zero.mpr ((mul_comm _ _).trans hInv)
    · simp [Polynomial.derivative_mul,hJ]

def cadMixedCriticalSystem {n m:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient m)(j:Fin (n+1)):MvPolynomial (Fin (n+1)) ℝ:=
  if h:j∈Set.range (e.trans Fin.castSuccEmb) then cadGradientRow e eqn C ell (Classical.choose h)
  else cadFullPrefixPolynomial j (cadExtendedEquations e eqn j)

theorem cadMixedCriticalSystem_free {n m:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient m)(i:Fin m):
    cadMixedCriticalSystem e eqn C ell ((e.trans Fin.castSuccEmb) i)=cadGradientRow e eqn C ell i:=by
  have h:((e.trans Fin.castSuccEmb) i)∈Set.range (e.trans Fin.castSuccEmb):=⟨i,rfl⟩
  unfold cadMixedCriticalSystem
  rw [dif_pos h]
  rw [(e.trans Fin.castSuccEmb).injective (Classical.choose_spec h)]

theorem cadMixedCriticalSystem_dependent {n m:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient m)(j:Fin (n+1))(hj:j∉Set.range (e.trans Fin.castSuccEmb)):
    cadMixedCriticalSystem e eqn C ell j=cadFullPrefixPolynomial j (cadExtendedEquations e eqn j):=by
  unfold cadMixedCriticalSystem
  rw [dif_neg hj]

theorem cadExtendedEquations_degree {n m B:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hB:∀j,(eqn j).totalDegree≤B)(j:Fin (n+1)):
    (cadExtendedEquations e eqn j).totalDegree≤cadFrameDegreeStep n B:=by
  induction j using Fin.lastCases with
  | cast j=>
    simpa [cadExtendedEquations,cadFrameDegreeStep] using le_trans (hB j) (Nat.le_add_left B (1+n*(2*(B+1))))
  | last=>
    simp only [cadExtendedEquations,Fin.lastCases_last,cadFrameDegreeStep]
    exact (cadJacobianInversePolynomial_degree e eqn hB).trans (Nat.le_add_right _ _)

def cadMixedCriticalDegree {n m:ℕ}(e:Fin m↪Fin n)(B D:ℕ)(j:Fin (n+1)):ℕ:=
  if j∈Set.range (e.trans Fin.castSuccEmb) then D+n*cadFrameDegreeStep n B else cadFrameDegreeStep n B

theorem cadMixedCriticalSystem_degree {n m B D:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hB:∀j,(eqn j).totalDegree≤B)(C:MvPolynomial (Fin n) ℝ)(hC:C.totalDegree≤D)(ell:Ambient m)(j:Fin (n+1)):
    (cadMixedCriticalSystem e eqn C ell j).totalDegree≤cadMixedCriticalDegree e B D j:=by
  by_cases hj:j∈Set.range (e.trans Fin.castSuccEmb)
  · obtain ⟨i,rfl⟩:=hj
    rw [cadMixedCriticalSystem_free]
    have h:((e.trans Fin.castSuccEmb) i)∈Set.range (e.trans Fin.castSuccEmb):=⟨i,rfl⟩
    unfold cadMixedCriticalDegree
    rw [if_pos h]
    exact cadGradientRow_degree e eqn hB C hC ell i
  · rw [cadMixedCriticalSystem_dependent e eqn C ell j hj,cadMixedCriticalDegree,if_neg hj]
    exact (cadFullPrefixPolynomial_degree _ _).trans (cadExtendedEquations_degree e eqn hB j)

end
end R604
