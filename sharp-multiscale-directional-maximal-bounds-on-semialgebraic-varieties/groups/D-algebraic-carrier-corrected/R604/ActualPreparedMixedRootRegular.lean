module
public import R604.ActualPreparedMixedRegular

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem CADTriangularChart.mixedCritical_regular_root {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (C:MvPolynomial (Fin n) ℝ)(ell:Ambient A.chart.m)(y:Ambient A.chart.m)(hy:y∈A.chart.U)
    (hGrad:actualFreeGradient (fun u=>saEval C (A.chart.f u)) y=ell)
    (Q:Ambient A.chart.m≃L[ℝ]Ambient A.chart.m)
    (hQ:HasFDerivAt (actualFreeGradient (fun u=>saEval C (A.chart.f u))) Q.toContinuousLinearMap y):
    A.liftPoint y∈actualRegularPolynomialRoots (cadMixedCriticalSystem A.chart.e A.eqn C ell):=by
  let e:=A.chart.e.trans Fin.castSuccEmb
  let z:=A.liftPoint y
  let P:=cadMixedCriticalSystem A.chart.e A.eqn C ell
  let F:=actualPolynomialSystem P
  let J:=fderiv ℝ F z
  have hRoot:F z=0:=by
    ext j
    change saEval (P j) z=0
    by_cases hj:j∈Set.range e
    · obtain ⟨i,rfl⟩:=hj
      unfold P z e
      rw [cadMixedCriticalSystem_free,A.gradientRow_exact C ell y hy i,hGrad,sub_self]
    · exact A.mixedCritical_dependent_eval C ell y hy j hj
  have hInj0:∀v:Ambient (n+1),J v=0→v=0:=by
    intro v hv
    let w:=coordinateProjection e v
    let v':=v-fderiv ℝ A.liftPoint y w
    have hFree:coordinateProjection e v'=0:=by
      change cadFreeCoordinateCLM e (v-fderiv ℝ A.liftPoint y w)=0
      rw [map_sub,cadFreeCoordinateCLM_eval,cadFreeCoordinateCLM_eval,A.liftPoint_free_differential y hy w]
      exact sub_self _
    have hTan:∀j,j∉Set.range e→fderiv ℝ (cadFullPolynomialPairEval (cadExtendedEquations A.chart.e A.eqn j))
      (cadPrefixBefore j z,z j) (cadPrefixBefore j v',v' j)=0:=by
      intro j hj
      rw [←cadPrefix_differential_pair]
      have hLow:=A.mixedCritical_dependent_differential C ell y hy w j hj
      have hV:=congrArg (fun x:Ambient (n+1)=>x j) hv
      change fderiv ℝ (actualPolynomialSystem P) z v j=0 at hV
      rw [actualPolynomialSystem_differential_coord] at hV
      unfold P z at hV
      rw [cadMixedCriticalSystem_dependent _ _ _ _ _ hj] at hLow hV
      unfold v'
      rw [map_sub,hV,hLow,sub_self]
    have hS:=fun j hj=>cadExtendedEquations_simple A.chart.e A.eqn z (A.liftPoint_mem y hy) j hj
    have hZero:=actual_triangular_tangent_zero e (cadExtendedEquations A.chart.e A.eqn) z v' hS hTan hFree
    have hV:v=fderiv ℝ A.liftPoint y w:=sub_eq_zero.mp hZero
    have hW:Q w=0:=by
      ext i
      have hVj:=congrArg (fun x:Ambient (n+1)=>x (e i)) hv
      change fderiv ℝ (actualPolynomialSystem P) z v (e i)=0 at hVj
      rw [actualPolynomialSystem_differential_coord,hV] at hVj
      exact (A.mixedCritical_free_differential C ell y hy Q hQ w i).symm.trans hVj
    have hw:w=0:=Q.injective (by rw [map_zero,hW])
    rw [hV,hw,map_zero]
  have hInj:Function.Injective J:=by
    intro v w h
    apply sub_eq_zero.mp
    apply hInj0
    rw [map_sub,h,sub_self]
  have hDet:J.det≠0:=by
    intro H
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp H) (LinearMap.ker_eq_bot.mpr hInj)
  let E:=J.toContinuousLinearEquivOfDetNeZero hDet
  refine ⟨hRoot,E,?_⟩
  have hE:E.toContinuousLinearMap=J:=by ext u;rfl
  rw [hE]
  exact (actualPolynomialSystem_analytic P z).differentiableAt.hasFDerivAt

end
end R604
