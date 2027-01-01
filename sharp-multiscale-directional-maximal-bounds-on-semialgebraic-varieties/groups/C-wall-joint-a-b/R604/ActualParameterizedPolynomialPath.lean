module
public import R604.ActualParameterizedSimpleBranch

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadGraphDT {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):MvPolynomial (Fin (n+2)) ℝ:=
  MvPolynomial.pderiv (Fin.natAdd n (0:Fin 2)) p

def cadGraphDZ {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):MvPolynomial (Fin (n+2)) ℝ:=
  MvPolynomial.pderiv (Fin.natAdd n (1:Fin 2)) p

theorem cadGraphDT_degree {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):(cadGraphDT p).totalDegree≤p.totalDegree:=mvPoly_totalDegree_pderiv_le _ _
theorem cadGraphDZ_degree {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ):(cadGraphDZ p).totalDegree≤p.totalDegree:=mvPoly_totalDegree_pderiv_le _ _

theorem cadTuplePoint_affine_two {n:ℕ}(y:Ambient n)(t z:ℝ):
    cadTuplePoint y ![t,z]=cadTuplePoint y ![0,0]+t • ambientCoordinateUnit (Fin.natAdd n (0:Fin 2))+
      z • ambientCoordinateUnit (Fin.natAdd n (1:Fin 2)):=by
  ext i
  induction i using Fin.addCases with
  | left i=>
    have h0:Fin.castAdd 2 i≠Fin.natAdd n (0:Fin 2):=by intro H;have HH:=congrArg Fin.val H;change i.val=n at HH;omega
    have h1:Fin.castAdd 2 i≠Fin.natAdd n (1:Fin 2):=by intro H;have HH:=congrArg Fin.val H;change i.val=n+1 at HH;omega
    simp [cadTuplePoint_base,ambientCoordinateUnit_eval,h0,h1]
  | right i=>
    fin_cases i <;> simp [cadTuplePoint_suffix,ambientCoordinateUnit_eval]

theorem cadGraphPath_hasDerivAt {n:ℕ}(y:Ambient n)(g:ℝ→ℝ)(t h:ℝ)(hg:HasDerivAt g h t):
    HasDerivAt (fun s=>cadTuplePoint y ![s,g s])
      (ambientCoordinateUnit (Fin.natAdd n (0:Fin 2))+h • ambientCoordinateUnit (Fin.natAdd n (1:Fin 2))) t:=by
  have h1:HasDerivAt (fun s:ℝ=>s • ambientCoordinateUnit (Fin.natAdd n (0:Fin 2))) (ambientCoordinateUnit (Fin.natAdd n (0:Fin 2))) t:=by
    simpa using (hasDerivAt_id t).smul_const (ambientCoordinateUnit (Fin.natAdd n (0:Fin 2)))
  have h2:=hg.smul_const (ambientCoordinateUnit (Fin.natAdd n (1:Fin 2)))
  convert (h1.const_add (cadTuplePoint y ![0,0])).add h2 using 1
  funext s
  exact cadTuplePoint_affine_two y s (g s)

theorem cadGraphPolynomial_hasDerivAt {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(g:ℝ→ℝ)(t h:ℝ)(hg:HasDerivAt g h t):
    HasDerivAt (fun s=>saEval p (cadTuplePoint y ![s,g s]))
      (saEval (cadGraphDT p) (cadTuplePoint y ![t,g t])+h*saEval (cadGraphDZ p) (cadTuplePoint y ![t,g t])) t:=by
  have H:=(saEval_analytic p _).differentiableAt.hasFDerivAt.comp_hasDerivAt t (cadGraphPath_hasDerivAt y g t h hg)
  convert H using 1
  · rfl
  · rw [map_add,map_smul,smul_eq_mul,saEval_differential_unit,saEval_differential_unit]
    rfl

theorem cadGraphDZ_last_eval {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(t z:ℝ):
    saEval (cadGraphDZ p) (cadTuplePoint y ![t,z])=
      (parameterPolynomialSpecialize (splitLastPolynomial p) (concatAmbient y (scalarPoint t))).derivative.eval z:=by
  let x:=cadTuplePoint y ![t,z]
  let j:Fin (n+2):=Fin.natAdd n (1:Fin 2)
  let q:=parameterPolynomialSpecialize (splitLastPolynomial p) (concatAmbient y (scalarPoint t))
  have hA:=mvPoly_eval_coordinate_derivative p x j
  have hE:∀s:ℝ,x+s • ambientCoordinateUnit j=cadTuplePoint y ![t,z+s]:=by
    intro s
    ext i
    induction i using Fin.addCases with
    | left i=>
      have h1:Fin.castAdd 2 i≠j:=by intro H;have HH:=congrArg Fin.val H;change i.val=n+1 at HH;omega
      simp [x,cadTuplePoint_base,ambientCoordinateUnit_eval,h1]
    | right i=>
      fin_cases i <;> simp [x,j,cadTuplePoint_suffix,ambientCoordinateUnit_eval]
  have hEval:(fun s:ℝ=>saEval p (x+s • ambientCoordinateUnit j))=fun s=>q.eval (z+s):=by
    funext s
    rw [hE s,←cadFixedBivariate_eval]
    change (bivariateAt (cadFixedBivariate p y) t).eval (z+s)=_
    rw [cadFixedBivariate_at]
  have hD:HasDerivAt (fun s:ℝ=>q.eval (z+s)) (q.derivative.eval z) 0:=by
    have H:HasDerivAt (fun s:ℝ=>z+s) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_add z
    have HH:=((q.hasDerivAt (z+0)).comp (0:ℝ) H)
    simpa [Function.comp_def] using HH
  rw [hEval] at hA
  exact hA.deriv.symm.trans hD.deriv

end
end R604
