module
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem linear_isometry_unitary {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V][CompleteSpace V](U:V→ₗᵢ[ℂ]V):
    U.toContinuousLinearMap ∈ unitary (V→L[ℂ]V):=by
  let T:=U.toContinuousLinearMap
  have hS:Function.Surjective U:=LinearMap.injective_iff_surjective.mp U.injective
  have h₁:star T*T=1:=U.adjoint_comp_self
  have h₂:T*star T=1:=by
    ext x
    obtain ⟨y,rfl⟩:=hS x
    change T (star T (T y))=T y
    have he:=congrArg (fun A:V→L[ℂ]V=>A y) h₁
    change star T (T y)=y at he
    rw[he]
  exact ⟨h₁,h₂⟩

theorem unitary_polynomial_bound {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V][CompleteSpace V](U:V→ₗᵢ[ℂ]V){m:ℕ}(a:Fin m→ℂ)(M:ℝ)(hM:0≤M)
    (hP:∀z:ℂ,‖z‖=1→‖∑i,a i*z^i.val‖≤M):
    ‖∑i,a i • (U.toContinuousLinearMap^i.val)‖≤M:=by
  let T:=U.toContinuousLinearMap
  have hu:=linear_isometry_unitary U
  have hnormal:IsStarNormal T:=isStarNormal_of_mem_unitary hu
  have he:cfc (fun z:ℂ=>∑i,a i*z^i.val) T=∑i,a i • T^i.val:=by
    have H:(fun z:ℂ=>∑i,a i*z^i.val)=∑i:Fin m,fun z:ℂ=>a i*z^i.val:=by
      funext z; simp
    rw[H,cfc_sum_univ (fun (i:Fin m) (z:ℂ)=>a i*z^i.val) T (fun i=>(continuous_const.mul (continuous_id.pow _)).continuousOn)]
    apply Finset.sum_congr rfl
    intro i _
    rw[cfc_const_mul (a i) (fun z:ℂ=>z^i.val) T ((continuous_id.pow _).continuousOn),cfc_pow_id T i.val hnormal]
  change ‖∑i,a i • T^i.val‖≤M
  rw[←he]
  exact norm_cfc_le hM (fun z hz=>hP z (spectrum.norm_eq_one_of_unitary hu hz))

end
end R533.Actual
