module
public import R604.ActualPreparedMixedSystem

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPolynomialSystem_differential_coord {n:ℕ}(P:Fin n→MvPolynomial (Fin n) ℝ)(x v:Ambient n)(j:Fin n):
    fderiv ℝ (actualPolynomialSystem P) x v j=fderiv ℝ (saEval (P j)) x v:=by
  have H:= (ambientCoordCLM j).hasFDerivAt.comp x (actualPolynomialSystem_analytic P x).differentiableAt.hasFDerivAt
  exact congrArg (fun L:Ambient n→L[ℝ]ℝ=>L v) H.fderiv.symm

theorem CADTriangularChart.liftPoint_free {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)(y:Ambient A.chart.m)(hy:y∈A.chart.U):
    coordinateProjection (A.chart.e.trans Fin.castSuccEmb) (A.liftPoint y)=y:=by
  conv_rhs => rw [←A.chart.inverse_coordinates y hy]
  ext i
  change A.liftPoint y (Fin.castSucc (A.chart.e i))=A.chart.f y (A.chart.e i)
  rw [CADTriangularChart.liftPoint,concatAmbient_cast]

theorem CADTriangularChart.liftPoint_free_differential {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (y:Ambient A.chart.m)(hy:y∈A.chart.U)(v:Ambient A.chart.m):
    coordinateProjection (A.chart.e.trans Fin.castSuccEmb) (fderiv ℝ A.liftPoint y v)=v:=by
  let e:=A.chart.e.trans Fin.castSuccEmb
  have hD:HasFDerivAt (fun w=>coordinateProjection e (A.liftPoint w))
      ((cadFreeCoordinateCLM e).comp (fderiv ℝ A.liftPoint y)) y:=
    (cadFreeCoordinateCLM e).hasFDerivAt.comp y (A.liftPoint_analytic y hy).differentiableAt.hasFDerivAt
  have hE:(fun w=>coordinateProjection e (A.liftPoint w))=ᶠ[𝓝 y]id:=by
    filter_upwards [A.chart.openU.mem_nhds hy] with w hw
    exact A.liftPoint_free w hw
  have h:= (hD.congr_of_eventuallyEq hE.symm).unique (hasFDerivAt_id y)
  exact congrArg (fun L:Ambient A.chart.m→L[ℝ]Ambient A.chart.m=>L v) h

theorem CADTriangularChart.mixedCritical_dependent_eval {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient A.chart.m)(y:Ambient A.chart.m)(hy:y∈A.chart.U)
    (j:Fin (n+1))(hj:j∉Set.range (A.chart.e.trans Fin.castSuccEmb)):
    saEval (cadMixedCriticalSystem A.chart.e A.eqn C ell j) (A.liftPoint y)=0:=by
  rw [cadMixedCriticalSystem_dependent _ _ _ _ _ hj,cadFullPrefixPolynomial_eval]
  exact (cadExtendedEquations_simple _ _ _ (A.liftPoint_mem y hy) j hj).1

theorem CADTriangularChart.mixedCritical_free_differential {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient A.chart.m)(y:Ambient A.chart.m)(hy:y∈A.chart.U)
    (Q:Ambient A.chart.m≃L[ℝ]Ambient A.chart.m)
    (hQ:HasFDerivAt (actualFreeGradient (fun u=>saEval C (A.chart.f u))) Q.toContinuousLinearMap y)
    (v:Ambient A.chart.m)(i:Fin A.chart.m):
    fderiv ℝ (saEval (cadMixedCriticalSystem A.chart.e A.eqn C ell ((A.chart.e.trans Fin.castSuccEmb) i)))
      (A.liftPoint y) (fderiv ℝ A.liftPoint y v)=Q v i:=by
  let p:=cadMixedCriticalSystem A.chart.e A.eqn C ell ((A.chart.e.trans Fin.castSuccEmb) i)
  have hD:= (saEval_analytic p (A.liftPoint y)).differentiableAt.hasFDerivAt.comp y
    (A.liftPoint_analytic y hy).differentiableAt.hasFDerivAt
  have hE:(fun w=>saEval p (A.liftPoint w))=ᶠ[𝓝 y](fun w=>actualFreeGradient (fun u=>saEval C (A.chart.f u)) w i-ell i):=by
    filter_upwards [A.chart.openU.mem_nhds hy] with w hw
    rw [show p=cadGradientRow A.chart.e A.eqn C ell i from cadMixedCriticalSystem_free _ _ _ _ _]
    exact A.gradientRow_exact C ell w hw i
  have hD2:= ((ambientCoordCLM i).hasFDerivAt.comp y hQ).sub_const (ell i)
  have h:= (hD.congr_of_eventuallyEq hE.symm).unique hD2
  exact congrArg (fun L:Ambient A.chart.m→L[ℝ]ℝ=>L v) h

theorem CADTriangularChart.mixedCritical_dependent_differential {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient A.chart.m)(y:Ambient A.chart.m)(hy:y∈A.chart.U)
    (v:Ambient A.chart.m)(j:Fin (n+1))(hj:j∉Set.range (A.chart.e.trans Fin.castSuccEmb)):
    fderiv ℝ (saEval (cadMixedCriticalSystem A.chart.e A.eqn C ell j)) (A.liftPoint y) (fderiv ℝ A.liftPoint y v)=0:=by
  let p:=cadMixedCriticalSystem A.chart.e A.eqn C ell j
  have hD:= (saEval_analytic p (A.liftPoint y)).differentiableAt.hasFDerivAt.comp y
    (A.liftPoint_analytic y hy).differentiableAt.hasFDerivAt
  have hE:(fun w=>saEval p (A.liftPoint w))=ᶠ[𝓝 y](fun _=>0):=by
    filter_upwards [A.chart.openU.mem_nhds hy] with w hw
    exact A.mixedCritical_dependent_eval C ell w hw j hj
  have h:= (hD.congr_of_eventuallyEq hE.symm).unique (hasFDerivAt_const (c:=0) y)
  exact congrArg (fun L:Ambient A.chart.m→L[ℝ]ℝ=>L v) h

end
end R604
