module
public import R604.ActualFarWitnessPacket

@[expose] public section
namespace R604
open Set Filter
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem far_witness_basis_images_finite {m n b:ℕ}{a c:ℝ}
    (D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
    (A:ℕ→SAExpr ((m+1)+n))(B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)
    (T:Set (FarWitnessSlots n b→ℝ))(hR:∀w∈T,FarWitnessRelation A B y a c w)
    (hMid:∀w∈T,∀k:Fin (b+1),farMidRead w k=D.X (b-k.val) ((a+c)/2))
    (C:ℕ→Ambient n→ℝ→Finset ℝ)
    (hC:∀j≤b,∀v:Ambient n,∀q z:ℝ,
      (B j).holds (cadTuplePoint (cadAffineParameterPoint y v q) ![a,c,a,c,z])↔z∈C j v q):
    ∀k:Fin (b+1),( (fun w=>farBasisRead w k) '' T).Finite:=by
  intro k
  induction k using Fin.induction with
  | zero=>
    apply (Set.finite_singleton (fun _:(Fin ((0:Fin (b+1)).val+1))=>D.X b ((a+c)/2))).subset
    rintro U ⟨w,hw,rfl⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    have hi:i=0:=Fin.ext (by have hi:=i.isLt;change i.val<1 at hi;change i.val=0;omega)
    subst i
    change farBasisRead w 0 0=D.X b ((a+c)/2)
    rw [(hR w hw).2.1,hMid w hw 0]
    simp
  | succ k ih=>
    let J:ℕ:=b-(k.val+1)
    have hJ:J≤b:=Nat.sub_le .. 
    let Uset: Set (Fin (k.val+1)→Ambient n):=(fun w=>farBasisRead w k.castSucc) '' T
    have hU:Uset.Finite:=ih
    -- Every possible preceding basis determines a unique dual for
    -- each of its vectors; choose a representative of its image.
    have hRost:∀U:Uset,∃V:Fin (k.val+1)→Ambient n,
      FarBasisIndependent U.val∧∀i,FarCanonicalDual U.val i (V i):=by
      intro U
      obtain ⟨w,hw,hEq⟩:=U.property
      change farBasisRead w k.castSucc=U.val at hEq
      obtain ⟨P,hP⟩:=far_witness_real_packets D hac hb A B y w (hR w hw) (hMid w hw) k.castSucc
      refine ⟨farDualRead w k,?_,?_⟩
      · rw [←hEq,←hP];exact P.independent
      · intro i
        rw [←hEq]
        have H:=(hR w hw).2.2 k
        exact ⟨⟨farAlphaRead w k i,(H.1 i).1⟩,(H.1 i).2.1⟩
    choose V hV using hRost
    let F:Uset→Set (Fin (k.val+1+1)→Ambient n):=fun U=>
      (fun q:Fin (k.val+1)→ℝ=>Fin.cons (D.X J ((a+c)/2)+∑i,q i • U.val i) U.val) ''
      (Set.pi Set.univ (fun i=>(C J (V U i) (-⟪V U i,D.X J ((a+c)/2)⟫_ℝ):Set ℝ)))
    have hF:∀U:Uset,(F U).Finite:=by
      intro U
      exact (Set.Finite.pi (fun i=>(C J (V U i) (-⟪V U i,D.X J ((a+c)/2)⟫_ℝ)).finite_toSet)).image _
    letI : Finite Uset := hU
    apply (Set.finite_iUnion hF).subset
    rintro W ⟨w,hw,rfl⟩
    let U:Uset:=⟨farBasisRead w k.castSucc,⟨w,hw,rfl⟩⟩
    have hDual:∀i,farDualRead w k i=V U i:=by
      intro i
      obtain ⟨v,hv,hUnique⟩:=far_canonical_dual_existsUnique (hV U).1 i
      have H:=(hR w hw).2.2 k
      have h1:FarCanonicalDual U.val i (farDualRead w k i):=⟨⟨farAlphaRead w k i,(H.1 i).1⟩,(H.1 i).2.1⟩
      exact (hUnique _ h1).trans (hUnique _ ((hV U).2 i)).symm
    apply Set.mem_iUnion.mpr
    refine ⟨U,farChoiceRead w k,?_,?_⟩
    · intro i hi
      apply (hC J hJ (V U i) (-⟪V U i,D.X J ((a+c)/2)⟫_ℝ) _).mp
      have H:=((hR w hw).2.2 k).1 i |>.2.2
      rw [hDual i,hMid w hw k.succ] at H
      exact H
    · have H:=(hR w hw).2.2 k
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp only [Fin.cons_zero]
        have HM:=hMid w hw k.succ
        change farMidRead w k.succ=D.X J ((a+c)/2) at HM
        rw [←HM]
        exact H.2.1.symm
      · exact (H.2.2 j).symm

end
end R604
