module
public import R604.ActualFarWitnessFinite

@[expose] public section
namespace R604
open Set Filter
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem far_witness_finite {m n b:ℕ}{a c:ℝ}
    (D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
    (A:ℕ→SAExpr ((m+1)+n))(B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)
    (T:Set (FarWitnessSlots n b→ℝ))(hR:∀w∈T,FarWitnessRelation A B y a c w)
    (hMid:∀w∈T,∀k:Fin (b+1),farMidRead w k=D.X (b-k.val) ((a+c)/2))
    (C:ℕ→Ambient n→ℝ→Finset ℝ)
    (hC:∀j≤b,∀v:Ambient n,∀q z:ℝ,
      (B j).holds (cadTuplePoint (cadAffineParameterPoint y v q) ![a,c,a,c,z])↔z∈C j v q):T.Finite:=by
  let F:(FarWitnessSlots n b→ℝ)→((k:Fin (b+1))→Fin (k.val+1)→Ambient n):=fun w k=>farBasisRead w k
  have hFin:∀k:Fin (b+1),((fun w=>farBasisRead w k) '' T).Finite:=
    far_witness_basis_images_finite D hac hb A B y T hR hMid C hC
  have hImg:(F '' T).Finite:=(Set.Finite.pi hFin).subset (by
    rintro f ⟨w,hw,rfl⟩
    intro k hk
    exact ⟨w,hw,rfl⟩)
  apply hImg.of_finite_image
  intro u hu v hv hF
  have hM:∀k,farMidRead u k=farMidRead v k:=fun k=>(hMid u hu k).trans (hMid v hv k).symm
  have hBasis:∀k,farBasisRead u k=farBasisRead v k:=fun k=>congrFun hF k
  have hInd:∀k:Fin (b+1),FarBasisIndependent (farBasisRead u k):=by
    intro k
    obtain ⟨P,hP⟩:=far_witness_real_packets D hac hb A B y u (hR u hu) (hMid u hu) k
    rw [←hP]
    exact P.independent
  have hDual:∀k i,farDualRead u k i=farDualRead v k i:=by
    intro k i
    obtain ⟨z,hz,hU⟩:=far_canonical_dual_existsUnique (hInd k.castSucc) i
    have HU:=((hR u hu).2.2 k).1 i
    have HV:=((hR v hv).2.2 k).1 i
    have hdu:FarCanonicalDual (farBasisRead u k.castSucc) i (farDualRead u k i):=⟨⟨farAlphaRead u k i,HU.1⟩,HU.2.1⟩
    have hdv:FarCanonicalDual (farBasisRead u k.castSucc) i (farDualRead v k i):=by
      rw [hBasis k.castSucc]
      exact ⟨⟨farAlphaRead v k i,HV.1⟩,HV.2.1⟩
    exact (hU _ hdu).trans (hU _ hdv).symm
  have hAlpha:∀k i j,farAlphaRead u k i j=farAlphaRead v k i j:=by
    intro k i j
    have HU:=((hR u hu).2.2 k).1 i |>.1
    have HV:=((hR v hv).2.2 k).1 i |>.1
    have H:farBasisLinearMap (farBasisRead u k.castSucc) (farAlphaRead u k i)=
      farBasisLinearMap (farBasisRead u k.castSucc) (farAlphaRead v k i):=by
      rw [←HU,hDual k i,hBasis k.castSucc,←HV]
    exact congrFun (farBasisLinearMap_injective (hInd k.castSucc) H) j
  have hChoice:∀k i,farChoiceRead u k i=farChoiceRead v k i:=by
    intro k i
    have HU:=((hR u hu).2.2 k).2.1
    have HV:=((hR v hv).2.2 k).2.1
    have H:farBasisLinearMap (farBasisRead u k.castSucc) (farChoiceRead u k)=
      farBasisLinearMap (farBasisRead u k.castSucc) (farChoiceRead v k):=by
      change (∑j,farChoiceRead u k j • farBasisRead u k.castSucc j)=∑j,farChoiceRead v k j • farBasisRead u k.castSucc j
      rw [hBasis k.castSucc,hM k.succ] at HU
      rw [hBasis k.succ] at HU
      rw [hBasis k.castSucc]
      exact add_left_cancel (HU.symm.trans HV)
    exact congrFun (farBasisLinearMap_injective (hInd k.castSucc) H) i
  exact farWitness_ext hM (fun k j=>congrFun (hBasis k) j) hDual hAlpha hChoice

end
end R604
