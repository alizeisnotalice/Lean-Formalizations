module
public import R604.ActualTriangularCarrierDerivative

@[expose] public section
namespace R604
open Set Filter Polynomial MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem CADFreeChart.fderiv_injective {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (x:Ambient A.m)(hx:x∈A.U):
    Function.Injective (fderiv ℝ A.f x):=by
  let L:=cadFreeCoordinateCLM A.e
  have hA:=A.analyticOnNhd x hx
  have hD:=L.hasFDerivAt.comp x hA.differentiableAt.hasFDerivAt
  have heq:(fun u=>L (A.f u))=ᶠ[𝓝 x]id:=by
    filter_upwards [A.openU.mem_nhds hx] with u hu
    exact A.inverse_coordinates u hu
  have H: L.comp (fderiv ℝ A.f x)=ContinuousLinearMap.id ℝ (Ambient A.m):=
    (hD.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
  intro v w hvw
  have H1:=congrArg (fun T:Ambient A.m→L[ℝ]Ambient A.m=>T v) H
  have H2:=congrArg (fun T:Ambient A.m→L[ℝ]Ambient A.m=>T w) H
  change L (fderiv ℝ A.f x v)=v at H1
  change L (fderiv ℝ A.f x w)=w at H2
  exact H1.symm.trans ((congrArg L hvw).trans H2)

theorem CADFreeChart.dimH_le {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    dimH S≤A.m:=by
  have H:=A.analyticOnNhd.differentiableOn.dimH_image_le
  rw [A.range_eq] at H
  have H2:=dimH_mono (show A.U⊆Set.univ from Set.subset_univ _)
  rw [Real.dimH_univ_eq_finrank,ambient_finrank] at H2
  exact H.trans H2

/-- Every genuine analytic free-coordinate chart of a subset of a simple
triangular carrier has dimension no more than the carrier's free count.
The differential is injective after projecting to the carrier free
coordinates, by the actual triangular tangent argument. -/
theorem actual_triangular_chart_dim_bound {n m:ℕ}{S:Set (Ambient n)}
    (e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hS:∀x∈S,∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) x)
    (A:CADFreeChart S):A.m≤m:=by
  obtain ⟨x,hx⟩:=A.nonemptyU
  let D:=fderiv ℝ A.f x
  let L:Ambient A.m→L[ℝ]Ambient m:=(cadFreeCoordinateCLM e).comp D
  have hA:=A.analyticOnNhd x hx
  have hMaps:∀u∈A.U,∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) (A.f u):=
    fun u hu=>hS (A.f u) (A.mapsTo hu)
  have hL:Function.Injective L:=by
    intro v w he
    have hZero:L (v-w)=0:=by rw [map_sub,he,sub_self]
    have hFree:coordinateProjection e (D (v-w))=0:=hZero
    have hT:=actual_triangular_chart_tangent e eqn A.U A.openU A.f x hx hA hMaps (v-w)
    have hv: D (v-w)=0:=actual_triangular_tangent_zero e eqn _ _
      (hMaps x hx) hT hFree
    have hD:=A.fderiv_injective x hx
    have hh:v-w=0:=hD (hv.trans (map_zero D).symm)
    exact sub_eq_zero.mp hh
  have H:=LinearMap.finrank_le_finrank_of_injective (f:=L.toLinearMap) hL
  rw [ambient_finrank,ambient_finrank] at H
  exact H

theorem actual_triangular_semialgebraic_dimH {n m D:ℕ}{S:Set (Ambient n)}
    (e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hS:∀x∈S,∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) x)
    (hSA:SemialgebraicComplexity D S):
    dimH S≤m:=by
  obtain ⟨a,ha,hd,he⟩:=hSA
  obtain ⟨L,hL,hProp,hCover⟩:=actual_cad_analytic_set_cover a ha hd
  let G:L→Set (Ambient n):=fun A=>A.val.denotation
  have hEq:S=⋃A:L,G A:=by
    ext z
    constructor
    · intro hz
      have hz':z∈a.denotation:=he.symm ▸ hz
      obtain ⟨A,hA,hzA⟩:=hCover z hz'
      exact Set.mem_iUnion.mpr ⟨⟨A,hA⟩,hzA⟩
    · intro hz
      obtain ⟨A,hzA⟩:=Set.mem_iUnion.mp hz
      exact he ▸ (hProp A.val A.property).2.2.1 hzA
  rw [hEq,dimH_iUnion]
  apply iSup_le
  intro A
  have H:=hProp A.val A.property
  let X:=Classical.choice H.2.2.2.1
  have hSub:∀x∈G A,∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) x:=
    fun x hx=>hS x (he ▸ H.2.2.1 hx)
  exact X.dimH_le.trans (by exact_mod_cast actual_triangular_chart_dim_bound e eqn hSub X)

theorem actual_triangular_semialgebraic_dimension {n m D:ℕ}{S:Set (Ambient n)}
    (e:Fin m↪Fin n)(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hS:∀x∈S,∀j,j∉Set.range e→cadEquationSimpleAt j (eqn j) x)
    (hSA:SemialgebraicComplexity D S):
    realDimensionLE S m:=by
  have Hd:=actual_triangular_semialgebraic_dimH e eqn hS hSA
  intro j hj
  rintro ⟨e',hInt⟩
  have H:dimH (coordinateProjection e' '' S)≤dimH S:=
    (cadFreeCoordinateCLM e').lipschitz.dimH_image_le S
  rw [Real.dimH_of_nonempty_interior hInt,ambient_finrank] at H
  exact (not_le_of_gt hj) (by exact_mod_cast H.trans Hd)

end
end R604
