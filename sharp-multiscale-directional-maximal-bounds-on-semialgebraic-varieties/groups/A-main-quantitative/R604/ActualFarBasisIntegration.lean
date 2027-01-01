module
public import R604.ActualHigherDimensionalDescent

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- On a genuine subinterval, the integrated coefficients of any
fixed higher-column expansion solve the preceding derivative
recursion; the primitive remains in the same fixed vector span. -/
theorem far_basis_integrate {n p:ℕ}{a c l r:ℝ}(D:FiberChainData n a c)
    {j:ℕ}(hj:j<D.b)(hSub:Ioo l r⊆Ioo a c)
    (U:Fin p→Ambient n)(A:Fin p→ℝ→ℝ)
    (hA:∀i,ContinuousOn (A i) (Ioo l r))
    (hExp:∀t∈Ioo l r,D.X (j+1) t=∑i:Fin p,A i t • U i)
    {t₀:ℝ}(ht₀:t₀∈Ioo l r):
    ∃ G:Fin p→ℝ→ℝ,(∀i,∀t∈Ioo l r,HasDerivAt (G i) (D.w j t*A i t) t)∧
      ∀t∈Ioo l r,D.X j t=D.X j t₀+∑i:Fin p,G i t • U i:=by
  let G:=fun i t=>∫u in t₀..t,D.w j u*A i u
  have hCont:∀i,ContinuousOn (fun t=>D.w j t*A i t) (Ioo l r):=
    fun i=>((D.weight_cont j hj).mono hSub).mul (hA i)
  have hu:∀t∈Ioo l r,uIcc t₀ t⊆Ioo l r:=by
    intro t ht x hx
    rw [uIcc] at hx
    exact ⟨(lt_min ht₀.1 ht.1).trans_le hx.1,hx.2.trans_lt (max_lt ht₀.2 ht.2)⟩
  have hInt:∀i,∀t∈Ioo l r,IntervalIntegrable (fun u=>D.w j u*A i u) volume t₀ t:=
    fun i t ht=>((hCont i).mono (hu t ht)).intervalIntegrable
  have hDer:∀i,∀t∈Ioo l r,HasDerivAt (G i) (D.w j t*A i t) t:=by
    intro i t ht
    have hC:= (hCont i t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hm:StronglyMeasurableAtFilter (fun u=>D.w j u*A i u) (𝓝 t):=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hCont i) t ht
    exact intervalIntegral.integral_hasDerivAt_right (hInt i t ht) hm hC
  refine ⟨G,hDer,?_⟩
  intro t ht
  let V:=fun u=>D.X j u-(∑i:Fin p,G i u • U i)
  have hDv:∀u∈Ioo l r,HasDerivAt V 0 u:=by
    intro u hu
    have hSum:HasDerivAt (fun u=>∑i:Fin p,G i u • U i)
        (∑i:Fin p,(D.w j u*A i u) • U i) u:=
      HasDerivAt.fun_sum (fun i _=>(hDer i u hu).smul_const _)
    have H:HasDerivAt V (D.w j u • D.X (j+1) u-∑i:Fin p,(D.w j u*A i u) • U i) u:=
      (D.deriv_eq j hj u (hSub hu)).sub hSum
    rw [hExp u hu,Finset.smul_sum] at H
    simp_rw [smul_smul] at H
    simpa using H
  have hV:V t=V t₀:=by
    have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu' =>hDv u (hu t ht hu')) (intervalIntegrable_const (c:=(0:Ambient n)))
    simp only [intervalIntegral.integral_const,smul_zero] at H
    exact sub_eq_zero.mp H.symm
  have hzero:∀i,G i t₀=0:=by intro i;simp [G]
  dsimp [V] at hV
  simp only [hzero,zero_smul,Finset.sum_const_zero,sub_zero] at hV
  exact sub_eq_iff_eq_add.mp hV

end
end R604
