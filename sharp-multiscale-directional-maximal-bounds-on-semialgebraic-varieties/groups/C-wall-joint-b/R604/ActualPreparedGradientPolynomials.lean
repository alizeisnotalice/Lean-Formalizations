module
public import R604.ActualTriangularFrameTangent

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def CADTriangularChart.liftPoint {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)(y:Ambient A.chart.m):Ambient (n+1):=
  concatAmbient (A.chart.f y) (scalarPoint ((saEval (cadTriangularJacobian A.chart.e A.eqn) (A.chart.f y))⁻¹))

theorem CADTriangularChart.liftPoint_base {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)(y:Ambient A.chart.m):
    parameterBase (A.liftPoint y)=A.chart.f y:=parameterBase_concat _ _

theorem CADTriangularChart.liftPoint_mem {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)(y:Ambient A.chart.m)(hy:y∈A.chart.U):
    A.liftPoint y∈cadLiftedCarrier A.chart.e A.eqn:=by
  have hJ:saEval (cadTriangularJacobian A.chart.e A.eqn) (A.chart.f y)≠0:=
    (cadTriangularJacobian_ne_zero_iff _ _ _).mpr (fun j hj=>(A.simple_owned j hj _ (A.chart.mapsTo hy)).2)
  apply (cadLiftedCarrier_exact _ _ _).mpr
  rw [A.liftPoint_base]
  refine ⟨?_,fun j hj=>(A.simple_owned j hj _ (A.chart.mapsTo hy)).1⟩
  unfold CADTriangularChart.liftPoint
  rw [concatAmbient_last]
  exact inv_mul_cancel₀ hJ

theorem CADTriangularChart.liftPoint_analytic {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)(y:Ambient A.chart.m)(hy:y∈A.chart.U):
    AnalyticAt ℝ A.liftPoint y:=by
  apply analyticAt_ambient_of_coord
  intro j
  induction j using Fin.lastCases with
  | cast j=>
    simpa only [CADTriangularChart.liftPoint,concatAmbient_cast] using A.chart.analytic_coordinates y hy j
  | last=>
    simp only [CADTriangularChart.liftPoint,concatAmbient_last]
    apply (analytic_saEval_of_coord A.chart.f y (A.chart.analytic_coordinates y hy) _).inv
    exact (cadTriangularJacobian_ne_zero_iff _ _ _).mpr (fun j hj=>(A.simple_owned j hj _ (A.chart.mapsTo hy)).2)

theorem CADFreeChart.free_differential {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)(y:Ambient A.m)(hy:y∈A.U)(v:Ambient A.m):
    coordinateProjection A.e (fderiv ℝ A.f y v)=v:=by
  have hD:HasFDerivAt (fun w=>coordinateProjection A.e (A.f w))
      ((cadFreeCoordinateCLM A.e).comp (fderiv ℝ A.f y)) y:=
    (cadFreeCoordinateCLM A.e).hasFDerivAt.comp y (A.analyticOnNhd y hy).differentiableAt.hasFDerivAt
  have hE:(fun w=>coordinateProjection A.e (A.f w))=ᶠ[𝓝 y]id:=by
    filter_upwards [A.openU.mem_nhds hy] with w hw
    exact A.inverse_coordinates w hw
  have h:= (hD.congr_of_eventuallyEq hE.symm).unique (hasFDerivAt_id y)
  exact congrArg (fun L:Ambient A.m→L[ℝ]Ambient A.m=>L v) h

def cadGradientRow {n m:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient m)(i:Fin m):MvPolynomial (Fin (n+1)) ℝ:=
  (∑j:Fin n,cadCastSuccPolynomial (MvPolynomial.pderiv j C)*cadTangentFrame e eqn i j)-MvPolynomial.C (ell i)

theorem cadGradientRow_degree {n m B D:ℕ}(e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hB:∀j,(eqn j).totalDegree≤B)(C:MvPolynomial (Fin n) ℝ)(hC:C.totalDegree≤D)(ell:Ambient m)(i:Fin m):
    (cadGradientRow e eqn C ell i).totalDegree≤D+n*cadFrameDegreeStep n B:=by
  unfold cadGradientRow
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · apply mvTotalDegree_finset_sum_le
    intro j hj
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((cadCastSuccPolynomial_degree _).trans ((mvPoly_totalDegree_pderiv_le _ _).trans hC))
      (cadTangentFrame_degree e eqn hB i j))
  · simp

theorem CADTriangularChart.gradientRow_exact {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient A.chart.m)(y:Ambient A.chart.m)(hy:y∈A.chart.U)(i:Fin A.chart.m):
    saEval (cadGradientRow A.chart.e A.eqn C ell i) (A.liftPoint y)=
      actualFreeGradient (fun w=>saEval C (A.chart.f w)) y i -ell i:=by
  let z:=A.liftPoint y
  let v:=fderiv ℝ A.chart.f y (ambientCoordinateUnit i)
  have hF:=A.chart.free_differential y hy (ambientCoordinateUnit i)
  have hT:∀j,j∉Set.range A.chart.e→fderiv ℝ (saEval (cadFullPrefixPolynomial j (A.eqn j))) (parameterBase z) v=0:=by
    intro j hj
    rw [A.liftPoint_base,cadPrefix_differential_pair]
    exact actual_triangular_chart_tangent A.chart.e A.eqn A.chart.U A.chart.openU A.chart.f y hy
      (A.chart.analyticOnNhd y hy) (fun u hu j hj=>A.simple_owned j hj _ (A.chart.mapsTo hu)) _ j hj
  have hV:=actual_triangular_frame_tangent A.chart.e A.eqn z (A.liftPoint_mem y hy) v i hF hT
  unfold cadGradientRow
  change MvPolynomial.eval _ _ = _
  rw [map_sub,MvPolynomial.eval_C,map_sum]
  congr 1
  have hD:HasFDerivAt (fun w=>saEval C (A.chart.f w))
      ((fderiv ℝ (saEval C) (A.chart.f y)).comp (fderiv ℝ A.chart.f y)) y:=
    (saEval_analytic C _).differentiableAt.hasFDerivAt.comp y (A.chart.analyticOnNhd y hy).differentiableAt.hasFDerivAt
  change (∑j:Fin n,MvPolynomial.eval _ _) = fderiv ℝ (fun w=>saEval C (A.chart.f w)) y (ambientCoordinateUnit i)
  rw [hD.fderiv,ContinuousLinearMap.comp_apply,saEval_differential]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  change saEval (cadCastSuccPolynomial (MvPolynomial.pderiv j C)) z * saEval (cadTangentFrame A.chart.e A.eqn i j) z = _
  rw [cadCastSuccPolynomial_eval,A.liftPoint_base,hV]

end
end R604
