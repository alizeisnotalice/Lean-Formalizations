module
public import R604.ActualFarCanonicalDual
public import R604.ActualFarBasisFiniteStep

@[expose] public section
namespace R604
open Set Filter
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000

def farCanonicalPrimitive {n p:ℕ}{a c:ℝ}(D:FiberChainData n a c)(j:ℕ)
    (V:Fin p→Ambient n)(i:Fin p)(t:ℝ):ℝ:=
  ⟪V i,D.X j t⟫_ℝ-⟪V i,D.X j ((a+c)/2)⟫_ℝ

/-- The exact primitives in the far-marker induction can be recovered
from the UNIQUE canonical duals, and all lower packets have the same
actual affine-linear formula for coefficients on the entire original interval. -/
theorem actual_far_canonical_step {n p:ℕ}{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)
    {j:ℕ}(hj:j<D.b)(P:FarBasisPacket D (j+1) p)
    (V:Fin p→Ambient n)(hV:∀i,FarCanonicalDual P.U i (V i)):
    (∀i,∀t∈Ioo a c,HasDerivAt (farCanonicalPrimitive D j V i) (D.w j t*P.A i t) t)∧
    ∀q:Fin p→ℝ,∃Q:FarBasisPacket D j (p+1),
      Q.U=Fin.cons (D.X j ((a+c)/2)+∑i:Fin p,q i • P.U i) P.U∧
      (∀i:Fin p,∀t∈Ioo a c,Q.A i.succ t=farCanonicalPrimitive D j V i t-q i)∧
      (∀t∈Ioo a c,Q.A 0 t=1)∧
      ∀t∈Ioo a c,∀{K M:ℝ},0≤K→0≤M→∀ξ:Ambient n,
        (∀i,|farCanonicalPrimitive D j V i t-q i|≤K*markerDistance a c t*|D.w j t*P.A i t|)→
        P.good t M ξ→
        markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|→
        Q.good t ((1+((p:ℝ)+1)*K)*M) ξ:=by
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by unfold t₀;linarith,by unfold t₀;linarith⟩
  obtain ⟨G,hG,H⟩:=actual_far_basis_step D hj (l:=a) (r:=c) (subset_rfl)
    P.U P.A P.independent (fun i k hk=>P.earlierZero i k (by omega)) P.continuousA P.expansion ht₀
  have hExp:∀t∈Ioo a c,D.X j t=D.X j t₀+farBasisLinearMap P.U (fun i=>G i t):=by
    intro t ht
    have H':=(H (fun _=>0)).2.2.2.1 t ht
    simpa [Fin.sum_univ_succ,farBasisLinearMap] using H'
  have hEq:∀i,∀t∈Ioo a c,G i t=farCanonicalPrimitive D j V i t:=by
    intro i t ht
    unfold farCanonicalPrimitive
    change G i t=⟪V i,D.X j t⟫_ℝ-⟪V i,D.X j t₀⟫_ℝ
    rw [hExp t ht,inner_add_right,far_canonical_dual_coordinate (hV i)]
    ring
  refine ⟨?_,?_⟩
  · intro i t ht
    apply (hG i t ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (hEq i x hx).symm
  · intro q
    let Q:FarBasisPacket D j (p+1):=
      ⟨Fin.cons (D.X j t₀+∑i:Fin p,q i • P.U i) P.U,
        fun k t=>Fin.cons (α:=fun _=>ℝ) (1:ℝ) (fun i=>G i t-q i) k,
        (H q).1,(H q).2.1,(H q).2.2.1,(H q).2.2.2.1⟩
    refine ⟨Q,rfl,?_,fun t ht=>rfl,?_⟩
    · intro i t ht
      change G i t-q i=_
      rw [hEq i t ht]
    · intro t ht K M hK hM ξ hRel hHigher hScalar
      have hRel':∀i,|G i t-q i|≤K*markerDistance a c t*|D.w j t*P.A i t|:=fun i=>(hEq i t ht).symm ▸ hRel i
      exact (H q).2.2.2.2 (ρ:=0) ht hK hM ξ hRel' hHigher hScalar

end
end R604
