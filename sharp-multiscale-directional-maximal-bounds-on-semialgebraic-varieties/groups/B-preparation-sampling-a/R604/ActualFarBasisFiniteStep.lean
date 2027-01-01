module
public import R604.ActualFarBasisCoordinates

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- This is the precise remaining scalar preparation input, just
the finite translation lemma for affine-linear functionals of the
actual normalized fiber columns. It is not a basis or operator
hypothesis. -/
def FarScalarTranslation {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(L:ℕ)(K:ℝ):Prop:=
  ∀j≤D.b,∀(ℓ:Ambient n→ₗ[ℝ] ℝ)(q:ℝ)(df:ℝ→ℝ),
    (∀t∈Ioo a c,HasDerivAt (fun t=>ℓ (D.X j t)+q) (df t) t)→
    ∃s:Fin L→ℝ,∀t∈Ioo a c,∃i:Fin L,
      |ℓ (D.X j t)+q-s i|≤K*markerDistance a c t*|df t|

structure FarBasisPacket {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(j p:ℕ) where
  U:Fin p→Ambient n
  A:Fin p→ℝ→ℝ
  independent:FarBasisIndependent U
  earlierZero:∀i:Fin p,∀k<j,U i (D.pivot k)=0
  continuousA:∀i,ContinuousOn (A i) (Ioo a c)
  expansion:∀t∈Ioo a c,D.X j t=∑i:Fin p,A i t • U i

def FarBasisPacket.good {n:ℕ}{a c:ℝ}{D:FiberChainData n a c}{j p:ℕ}
    (P:FarBasisPacket D j p)(t M:ℝ)(ξ:Ambient n):Prop:=
  ∀i:Fin p,markerScale D t (markerDistance a c t) j*|P.A i t*⟪ξ,P.U i⟫_ℝ|≤
    M*|⟪ξ,D.X 0 t⟫_ℝ|

/-- For one fixed higher basis, produce all L^p possible lower
bases at once. For a point t the chosen basis is independent of ξ. -/
theorem far_basis_finite_step {n p:ℕ}{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)
    {j:ℕ}(hj:j<D.b)(L:ℕ){K:ℝ}(hK:0≤K)(hTranslate:FarScalarTranslation D L K)
    (P:FarBasisPacket D (j+1) p):
    ∃Q:(Fin p→Fin L)→FarBasisPacket D j (p+1),
      ∀t∈Ioo a c,∃u:Fin p→Fin L,∀M:ℝ,0≤M→∀ξ:Ambient n,
        P.good t M ξ→
        markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|→
        (Q u).good t ((1+((p:ℝ)+1)*K)*M) ξ:=by
  classical
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
  obtain ⟨G,hG,H⟩:=actual_far_basis_step D hj (l:=a) (r:=c) (subset_rfl)
    P.U P.A P.independent (fun i k hk=>P.earlierZero i k (by omega)) P.continuousA P.expansion ht₀
  -- Recover the exact unshifted primitive from the q=0 formula.
  have Hexp:∀t∈Ioo a c,D.X j t=D.X j t₀+∑i:Fin p,G i t • P.U i:=by
    intro t ht
    have h:= (H (fun _=>0)).2.2.2.1 t ht
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,one_smul,zero_smul,
      Finset.sum_const_zero,add_zero,sub_zero] at h
    exact h
  obtain ⟨ell,hell⟩:=farBasis_integrated_coordinates D j P.independent G t₀ Hexp
  have hDer:∀i,∀t∈Ioo a c,HasDerivAt (fun t=>ell i (D.X j t)+(-ell i (D.X j t₀)))
       (D.w j t*P.A i t) t:=by
    intro i t ht
    apply (hG i t ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [hell i x hx,sub_eq_add_neg]
  have hList:∀i,∃s:Fin L→ℝ,∀t∈Ioo a c,∃u:Fin L,
      |G i t-s u|≤K*markerDistance a c t*|D.w j t*P.A i t|:=by
    intro i
    obtain ⟨s,hs⟩:=hTranslate j hj.le (ell i) (-ell i (D.X j t₀)) (fun t=>D.w j t*P.A i t) (hDer i)
    refine ⟨s,fun t ht=>?_⟩
    simpa only [hell i t ht,sub_eq_add_neg] using hs t ht
  choose s hs using hList
  let Q: (Fin p→Fin L)→FarBasisPacket D j (p+1):=fun u=>by
    let U':Fin (p+1)→Ambient n:=Fin.cons (D.X j t₀+∑i:Fin p,s i (u i) • P.U i) P.U
    let A':Fin (p+1)→ℝ→ℝ:=fun i t=>Fin.cons (α:=fun _=>ℝ) (1:ℝ) (fun h=>G h t-s h (u h)) i
    exact ⟨U',A',(H (fun i=>s i (u i))).1,(H (fun i=>s i (u i))).2.1,
      (H (fun i=>s i (u i))).2.2.1,(H (fun i=>s i (u i))).2.2.2.1⟩

  refine ⟨Q,?_⟩
  intro t ht
  choose u hu using fun i=>hs i t ht
  refine ⟨u,fun M hM ξ hHigher hScalar=>?_⟩
  exact (H (fun i=>s i (u i))).2.2.2.2 (ρ:=0) ht hK hM ξ hu hHigher hScalar

end
end R604
