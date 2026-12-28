module
public import R533.ActualUnitaryPolynomial
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section

theorem equal_gram_combination_norm {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
    {n:ℕ}(v w:Fin n→V)
    (h:∀i j,⟪v i,v j⟫_ℂ=⟪w i,w j⟫_ℂ)(a:Fin n→ℂ):
    ‖∑i,a i • v i‖=‖∑i,a i • w i‖:=by
  have he:⟪∑i,a i • v i,∑i,a i • v i⟫_ℂ=
      ⟪∑i,a i • w i,∑i,a i • w i⟫_ℂ:=by
    simp only[sum_inner,inner_sum,inner_smul_left,inner_smul_right,h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

/-- Two finite families with exactly the same Gram matrix admit a
single linear isometry of the full finite-dimensional Hilbert space. -/
theorem isometry_of_equal_gram {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]{n:ℕ}(v w:Fin n→V)
    (h:∀i j,⟪v i,v j⟫_ℂ=⟪w i,w j⟫_ℂ):
    ∃U:V→ₗᵢ[ℂ]V,∀i,U (v i)=w i:=by
  classical
  let A:=Fintype.linearCombination ℂ v
  let B:=Fintype.linearCombination ℂ w
  have hAB(a:Fin n→ℂ):‖A a‖=‖B a‖:=equal_gram_combination_norm v w h a
  have hs:LinearMap.ker A.rangeRestrict≤LinearMap.ker B:=by
    intro x hx
    rw[LinearMap.mem_ker] at hx ⊢
    have hz:A x=0:=congrArg Subtype.val hx
    exact norm_eq_zero.mp (by rw[←hAB,hz,norm_zero])
  have hr:Function.Surjective A.rangeRestrict:=LinearMap.surjective_rangeRestrict _
  let F:=A.rangeRestrict.liftOfSurjective hr ⟨B,hs⟩
  have hF(a:Fin n→ℂ):F (A.rangeRestrict a)=B a:=LinearMap.equivOfSurjective_apply hr hs
  let I:A.range→ₗᵢ[ℂ]V:=
    { F with
      norm_map' := fun x=>by
        obtain ⟨a,rfl⟩:=hr x
        rw[hF,←hAB]
        rfl }
  refine ⟨I.extend,fun i=>?_⟩
  have heA:A (Pi.single i 1)=v i:=by simp[A,Fintype.linearCombination_apply_single]
  have heB:B (Pi.single i 1)=w i:=by simp[B,Fintype.linearCombination_apply_single]
  let x:=A.rangeRestrict (Pi.single i 1)
  have hx:(x:V)=v i:=heA
  rw[←hx]
  rw[LinearIsometry.extend_apply]
  change F x=_
  rw[hF,heB]

theorem consecutive_gram_polynomial_bound {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V][CompleteSpace V]{n:ℕ}
    (v:Fin (n+1)→V)(hGram:∀i j:Fin n,⟪v i.castSucc,v j.castSucc⟫_ℂ=⟪v i.succ,v j.succ⟫_ℂ)
    (a:Fin (n+1)→ℂ){M:ℝ}(hM:0≤M)
    (hP:∀z:ℂ,‖z‖=1→‖∑i,a i*z^i.val‖≤M):
    ‖∑i,a i • v i‖≤M*‖v 0‖:=by
  obtain ⟨U,hU⟩:=isometry_of_equal_gram (fun i:Fin n=>v i.castSucc) (fun i=>v i.succ) hGram
  let T:=U.toContinuousLinearMap
  have hp(i:Fin (n+1)):(T^i.val) (v 0)=v i:=by
    induction i using Fin.induction with
    | zero=>simp[T]
    | succ i ih =>
      change (T^(i.val+1)) (v 0)=v i.succ
      rw[pow_succ']
      change T ((T^i.val) (v 0))=v i.succ
      have H:(T^i.val) (v 0)=v i.castSucc:=ih
      rw[H]
      exact hU i
  have he:(∑i,a i • T^i.val) (v 0)=∑i,a i • v i:=by
    simp[hp]
  rw[←he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (unitary_polynomial_bound U a M hM hP) (norm_nonneg _))
end
end R533.Actual
