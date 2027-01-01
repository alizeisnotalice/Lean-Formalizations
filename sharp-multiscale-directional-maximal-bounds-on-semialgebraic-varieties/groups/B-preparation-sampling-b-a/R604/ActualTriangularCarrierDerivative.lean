module
public import R604.ActualCADTriangularPreparation
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadFullPolynomialPairEval {j:ℕ}(p:MvPolynomial (Fin (j+1)) ℝ)(z:Ambient j×ℝ):ℝ:=
  (parameterPolynomialSpecialize (splitLastPolynomial p) z.1).eval z.2

theorem cadFullPolynomialPairEval_analytic {j:ℕ}(p:MvPolynomial (Fin (j+1)) ℝ)(z:Ambient j×ℝ):
    AnalyticAt ℝ (cadFullPolynomialPairEval p) z:=by
  let D:=p.totalDegree
  let F:Fin 1→MvPolynomial (Fin (j+1)) ℝ:=fun _=>p
  let i:CADDerivativeIndex 1 D:=(0,0)
  have hF:∀i,(F i).totalDegree≤D:=fun _=>le_rfl
  have H:=cadSpecialized_eval_analytic_chart F hF i id z.1 z.2
    (fun l=>ambientCoordinate_analytic l z.1)
  have hh: (fun w:Ambient j×ℝ=>(cadSpecializedRealPolynomial F i (id w.1)).eval w.2)=
      cadFullPolynomialPairEval p:=by
    funext w
    rw [cadSpecializedRealPolynomial_iterated_derivative]
    rfl
  rw [hh] at H
  exact H

theorem cadFullPolynomialPairEval_vertical {j:ℕ}(p:MvPolynomial (Fin (j+1)) ℝ)(z:Ambient j×ℝ):
    fderiv ℝ (cadFullPolynomialPairEval p) z (0,1)=
      (parameterPolynomialSpecialize (splitLastPolynomial p) z.1).derivative.eval z.2:=by
  let D:=p.totalDegree
  let F:Fin 1→MvPolynomial (Fin (j+1)) ℝ:=fun _=>p
  let i:CADDerivativeIndex 1 D:=(0,0)
  have hF:∀i,(F i).totalDegree≤D:=fun _=>le_rfl
  have H:=cadSpecialized_eval_derivative_vertical F hF i id z.1 z.2
    (fun l=>ambientCoordinate_analytic l z.1)
  have hh: (fun w:Ambient j×ℝ=>(cadSpecializedRealPolynomial F i (id w.1)).eval w.2)=
      cadFullPolynomialPairEval p:=by
    funext w
    rw [cadSpecializedRealPolynomial_iterated_derivative]
    rfl
  rw [hh] at H
  rw [cadSpecializedRealPolynomial_iterated_derivative] at H
  exact H

def cadPrefixBeforeCLM {n:ℕ}(j:Fin n):Ambient n→L[ℝ]Ambient j.val:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j.val=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i:Fin j.val=>ambientCoordCLM (⟨i.val,i.isLt.trans j.isLt⟩:Fin n)))

theorem cadPrefixBeforeCLM_eval {n:ℕ}(j:Fin n)(x:Ambient n):
    cadPrefixBeforeCLM j x=cadPrefixBefore j x:=rfl

def cadFreeCoordinateCLM {n m:ℕ}(e:Fin m↪Fin n):Ambient n→L[ℝ]Ambient m:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i:Fin m=>ambientCoordCLM (e i)))

theorem cadFreeCoordinateCLM_eval {n m:ℕ}(e:Fin m↪Fin n)(x:Ambient n):
    cadFreeCoordinateCLM e x=coordinateProjection e x:=rfl

/-- If a tangent satisfies the true triangular equations and vanishes
in the free coordinates, it is zero. No rank or transversality
assumption beyond the actual simple triangular diagonal is used. -/
theorem actual_triangular_tangent_zero {n m:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(x v:Ambient n)
    (hSimple:∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) x)
    (hTangent:∀j,j∉Set.range e→fderiv ℝ (cadFullPolynomialPairEval (eqn j))
      (cadPrefixBefore j x,x j) (cadPrefixBefore j v,v j)=0)
    (hFree:coordinateProjection e v=0):v=0:=by
  have H:∀k:ℕ,∀j:Fin n,j.val=k→v j=0:=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro j hj
      by_cases hJ:j∈Set.range e
      · obtain ⟨i,rfl⟩:=hJ
        exact congrArg (fun z:Ambient m=>z i) hFree
      · have hp:cadPrefixBefore j v=0:=by
          ext i
          exact ih i.val (by omega) ⟨i.val,i.isLt.trans j.isLt⟩ rfl
        have hT:=hTangent j hJ
        rw [hp] at hT
        have hVec:((0,v j):Ambient j.val×ℝ)=(v j) • (0,1):=by ext <;> simp
        rw [hVec,map_smul,cadFullPolynomialPairEval_vertical,smul_eq_mul] at hT
        exact (mul_eq_zero.mp hT).resolve_right (hSimple j hJ).2
  ext j
  exact H j.val j rfl

/-- The differential of a map into a genuine triangular carrier satisfies
the triangular tangent equations, by differentiating its actual vanishing
polynomial equations on a neighborhood of the point. -/
theorem actual_triangular_chart_tangent {n m l:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (U:Set (Ambient l))(hU:IsOpen U)(f:Ambient l→Ambient n)(x:Ambient l)(hx:x∈U)
    (hf:AnalyticAt ℝ f x)
    (hS:∀u∈U,∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) (f u))
    (v:Ambient l)(j:Fin n)(hj:j∉Set.range e):
    fderiv ℝ (cadFullPolynomialPairEval (eqn j))
      (cadPrefixBefore j (f x),f x j)
      (cadPrefixBefore j (fderiv ℝ f x v),fderiv ℝ f x v j)=0:=by
  let L:Ambient n→L[ℝ](Ambient j.val×ℝ):=(cadPrefixBeforeCLM j).prod (ambientCoordCLM j)
  let P:=cadFullPolynomialPairEval (eqn j)
  have hP:=cadFullPolynomialPairEval_analytic (eqn j) (L (f x))
  have hD:=hP.differentiableAt.hasFDerivAt.comp x
    (L.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt)
  have hZero:(fun u=>P (L (f u)))=ᶠ[𝓝 x](fun _=>0):=by
    filter_upwards [hU.mem_nhds hx] with u hu
    exact (hS u hu j hj).1
  have hQ:=hD.congr_of_eventuallyEq hZero.symm
  have H:=hQ.unique (hasFDerivAt_const (c:=0) x)
  exact congrArg (fun A:(Ambient l→L[ℝ]ℝ)=>A v) H

end
end R604
