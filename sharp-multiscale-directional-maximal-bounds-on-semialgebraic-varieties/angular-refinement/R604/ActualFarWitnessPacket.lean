module
public import R604.ActualFarWitnessBudget

@[expose] public section
namespace R604
open Set Filter
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem farPacket_reindex {n p j k:ℕ}{a c:ℝ}{D:FiberChainData n a c}
    (P:FarBasisPacket D j p)(h:j=k):∃Q:FarBasisPacket D k p,Q.U=P.U:=by
  subst k
  exact ⟨P,rfl⟩

/-- Decode every valid witness into the actual analytic packets.
The extra coordinates are witnesses to fixed polynomial equations,
not independently supplied analytic estimates. -/
theorem far_witness_real_packets {m n b:ℕ}{a c:ℝ}
    (D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
    (A:ℕ→SAExpr ((m+1)+n))(B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)(w:FarWitnessSlots n b→ℝ)(hR:FarWitnessRelation A B y a c w)
    (hMid:∀k:Fin (b+1),farMidRead w k=D.X (b-k.val) ((a+c)/2)):
    ∀s:Fin (b+1),∃P:FarBasisPacket D (b-s.val) (s.val+1),P.U=farBasisRead w s:=by
  intro s
  induction s using Fin.induction with
  | zero=>
    have hidx:D.b=b-(0:Fin (b+1)).val:=by simpa using hb
    obtain ⟨P,hP⟩:=farPacket_reindex (farTerminalPacket D hac) hidx
    refine ⟨P,?_⟩
    rw [hP]
    funext i
    have hi:i=0:=Fin.ext (by have hi:=i.isLt;change i.val<1 at hi;omega)
    subst i
    change D.X D.b ((a+c)/2)=farBasisRead w 0 0
    rw [hR.2.1,hMid 0]
    simp [hb]
  | succ k ih=>
    obtain ⟨P,hP⟩:=ih
    have hj:b-(k.val+1)<D.b:=by rw [hb];omega
    have hj':b-(k.val+1)+1=b-k.castSucc.val:=by simp only [Fin.val_castSucc];omega
    obtain ⟨P',hP'₀⟩:=farPacket_reindex P hj'.symm
    have hP':P'.U=farBasisRead w k.castSucc:=hP'₀.trans hP
    have hV:∀i,FarCanonicalDual P'.U i (farDualRead w k i):=by
      intro i
      rw [hP']
      have H:=(hR.2.2 k).1 i
      exact ⟨⟨farAlphaRead w k i,H.1⟩,H.2.1⟩
    obtain ⟨_,H⟩:=actual_far_canonical_step D hac hj P' (farDualRead w k) hV
    obtain ⟨Q,hQU,hQA,hQ0,hQgood⟩:=H (farChoiceRead w k)
    refine ⟨Q,?_⟩
    rw [hQU,hP']
    have hM:=hMid k.succ
    simp only [Fin.val_succ] at hM
    rw [←hM]
    funext i
    exact Fin.cases (hR.2.2 k).2.1.symm (fun j=>(hR.2.2 k).2.2 j |>.symm) i

end
end R604
