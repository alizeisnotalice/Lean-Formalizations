module
public import R604.ActualPreparedMorseRoster
public import R604.ActualMixedRegularBezout

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem ambient_sum_coordinate_units {n:ℕ}(v:Ambient n):
    (∑i:Fin n,v i • ambientCoordinateUnit i)=v:=by
  ext j
  simp [ambientCoordinateUnit_eval,Finset.sum_eq_single j]

theorem saEval_analytic {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient n):
    AnalyticAt ℝ (saEval p) x:=
  analytic_saEval_of_coord id x (fun j=>ambientCoordinate_analytic j x) p

theorem saEval_differential_unit {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient n)(i:Fin n):
    fderiv ℝ (saEval p) x (ambientCoordinateUnit i)=saEval (MvPolynomial.pderiv i p) x:=by
  have hA:HasDerivAt (fun t:ℝ=>x+t • ambientCoordinateUnit i) (ambientCoordinateUnit i) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (ambientCoordinateUnit i)).const_add x
  let f:ℝ→Ambient n:=fun t=>x+t • ambientCoordinateUnit i
  have hf0:f 0=x:=by simp [f]
  have hD:HasFDerivAt (saEval p) (fderiv ℝ (saEval p) x) (f 0):=
    hf0.symm ▸ (saEval_analytic p x).differentiableAt.hasFDerivAt
  have hB:=hD.comp_hasDerivAt (0:ℝ) (show HasDerivAt f (ambientCoordinateUnit i) 0 from hA)
  exact hB.deriv.symm.trans (mvPoly_eval_coordinate_derivative p x i).deriv

theorem saEval_differential {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x v:Ambient n):
    fderiv ℝ (saEval p) x v=∑i:Fin n,saEval (MvPolynomial.pderiv i p) x*v i:=by
  calc
    _=fderiv ℝ (saEval p) x (∑i:Fin n,v i • ambientCoordinateUnit i):=by rw [ambient_sum_coordinate_units]
    _=_:=by simp [map_sum,saEval_differential_unit,mul_comm]

end
end R604
