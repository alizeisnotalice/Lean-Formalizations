module
public import R604.ActualFarBasisStep
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

def farBasisLinearMap {n p:ℕ}(U:Fin p→Ambient n):(Fin p→ℝ)→ₗ[ℝ] Ambient n where
  toFun a:=∑i:Fin p,a i • U i
  map_add' a b:=by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r a:=by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem farBasisLinearMap_injective {n p:ℕ}{U:Fin p→Ambient n}(hU:FarBasisIndependent U):
    Function.Injective (farBasisLinearMap U):=by
  intro a b h
  have H:farBasisLinearMap U (a-b)=0:=by rw [map_sub,h,sub_self]
  funext i
  exact sub_eq_zero.mp (hU (a-b) H i)

theorem farBasis_coordinates {n p:ℕ}{U:Fin p→Ambient n}(hU:FarBasisIndependent U):
    ∃L:Fin p→Ambient n→ₗ[ℝ] ℝ,∀a:Fin p→ℝ,∀i,L i (∑j:Fin p,a j • U j)=a i:=by
  let F:=farBasisLinearMap U
  obtain ⟨G,hG⟩:=F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (farBasisLinearMap_injective hU))
  refine ⟨fun i=>(LinearMap.proj i).comp G,?_⟩
  intro a i
  have H:=congrArg (fun M: (Fin p→ℝ)→ₗ[ℝ](Fin p→ℝ)=>M a i) hG
  exact H

/-- In particular the integrated coefficients are actual affine
linear functionals of the original normalized column. Thus their
scalar translation is an instance of the fixed-dimensional
semialgebraic translation problem, not a new transcendental
function introduced by the primitive. -/
theorem farBasis_integrated_coordinates {n p:ℕ}{a c l r:ℝ}
    (D:FiberChainData n a c)(j:ℕ){U:Fin p→Ambient n}(hU:FarBasisIndependent U)
    (G:Fin p→ℝ→ℝ)(t₀:ℝ)
    (hEq:∀t∈Ioo l r,D.X j t=D.X j t₀+∑i:Fin p,G i t • U i):
    ∃L:Fin p→Ambient n→ₗ[ℝ] ℝ,∀i,∀t∈Ioo l r,
      G i t=L i (D.X j t)-L i (D.X j t₀):=by
  obtain ⟨L,hL⟩:=farBasis_coordinates hU
  refine ⟨L,?_⟩
  intro i t ht
  rw [hEq t ht,map_add,hL]
  ring

end
end R604
