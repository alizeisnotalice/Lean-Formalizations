module
public import R604.ActualFarWitnessUpdate

@[expose] public section
namespace R604
open Set Filter
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 3000000

def FarWitnessStep {m n b:ℕ}(B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ)(k:Fin b):Prop:=
  (∀i:Fin (k.val+1),
    farDualRead w k i=farBasisLinearMap (farBasisRead w k.castSucc) (farAlphaRead w k i)∧
    (∀j:Fin (k.val+1),⟪farBasisRead w k.castSucc j,farDualRead w k i⟫_ℝ=if i=j then 1 else 0)∧
    (B (b-(k.val+1))).holds (cadTuplePoint (cadAffineParameterPoint y (farDualRead w k i)
      (-⟪farDualRead w k i,farMidRead w k.succ⟫_ℝ)) ![a,c,a,c,farChoiceRead w k i]))∧
  farBasisRead w k.succ 0=farMidRead w k.succ+∑i:Fin (k.val+1),farChoiceRead w k i • farBasisRead w k.castSucc i∧
  ∀i:Fin (k.val+1),farBasisRead w k.succ i.succ=farBasisRead w k.castSucc i

theorem farWitnessRelation_steps {m n b:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    FarWitnessRelation A B y a c w↔
      (∀k:Fin (b+1),(A (b-k.val)).holds (concatAmbient (cadTuplePoint y ![(a+c)/2]) (farMidRead w k)))∧
      farBasisRead w 0 0=farMidRead w 0∧∀k:Fin b,FarWitnessStep B y a c w k:=Iff.rfl

theorem farWitnessUpdate_step_old {m n b:ℕ}(B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ)(k s:Fin b)(hs:s.val<k.val)
    (V:Fin (k.val+1)→Ambient n)(α:Fin (k.val+1)→Fin (k.val+1)→ℝ)(q:Fin (k.val+1)→ℝ)
    (W:Fin (k.val+1+1)→Ambient n):
    FarWitnessStep B y a c (farWitnessUpdate w k V α q W) s↔FarWitnessStep B y a c w s:=by
  have hs1:s≠k:=fun h=>by rw [h] at hs;exact (lt_irrefl _ hs)
  have hs2:s.castSucc≠k.succ:=fun h=>by have H:=congrArg Fin.val h;simp at H;omega
  have hs3:s.succ≠k.succ:=fun h=>by have H:=congrArg Fin.val h;simp at H;omega
  unfold FarWitnessStep
  simp only [farWitnessUpdate_mid,farWitnessUpdate_basis_old _ _ _ _ _ _ _ hs2,
    farWitnessUpdate_basis_old _ _ _ _ _ _ _ hs3,farWitnessUpdate_dual_old _ _ _ _ _ _ _ hs1,
    farWitnessUpdate_alpha_old _ _ _ _ _ _ _ hs1,farWitnessUpdate_choice_old _ _ _ _ _ _ _ hs1]

theorem farPacket_reindex_full {n p j k:ℕ}{a c:ℝ}{D:FiberChainData n a c}
    (P:FarBasisPacket D j p)(h:j=k):∃Q:FarBasisPacket D k p,
      Q.U=P.U∧Q.A=P.A∧∀t M ξ,Q.good t M ξ↔P.good t M ξ:=by
  subst k
  exact ⟨P,rfl,rfl,fun _ _ _=>Iff.rfl⟩

/-- The complete finite witness can be selected before seeing ANY
tested frequency, preserving all coordinate bounds in the true
backward induction. The candidate relation itself is already proved
by Lemma 5.2 on the joint graph. -/
theorem far_witness_select_good {m n b:ℕ}{a c:ℝ}
    (D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
    (A:ℕ→SAExpr ((m+1)+n))(B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)
    (hA:∀j≤b,(A j).holds (concatAmbient (cadTuplePoint y ![(a+c)/2]) (D.X j ((a+c)/2))))
    (C:ℕ→Ambient n→ℝ→Finset ℝ)
    (hC:∀j≤b,∀v:Ambient n,∀q z:ℝ,
      (B j).holds (cadTuplePoint (cadAffineParameterPoint y v q) ![a,c,a,c,z])↔z∈C j v q)
    {H:ℝ}(hH:0≤H)
    (hTrans:∀j≤b,∀v:Ambient n,∀q:ℝ,∀df:ℝ→ℝ,
      (∀t∈Ioo a c,HasDerivAt (fun t=>q+⟪v,D.X j t⟫_ℝ) (df t) t)→
      ∀t∈Ioo a c,∃z∈C j v q,|q+⟪v,D.X j t⟫_ℝ-z|≤H*markerDistance a c t*|df t|):
    ∀t∈Ioo a c,∃w:FarWitnessSlots n b→ℝ,FarWitnessRelation A B y a c w∧
      ∃P:FarBasisPacket D 0 (b+1),P.U=farBasisRead w (Fin.last b)∧
      ∀M:ℝ,0≤M→∀ξ:Ambient n,
        (∀j≤D.b,markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|)→
        P.good t ((1+((b:ℝ)+1)*H)^b*M) ξ:=by
  intro t ht
  let R:ℝ:=1+((b:ℝ)+1)*H
  have hR:1≤R:=by unfold R;nlinarith [Nat.cast_nonneg (α:=ℝ) b]
  let mid:Fin (b+1)→Ambient n:=fun k=>D.X (b-k.val) ((a+c)/2)
  have hInd:∀s:Fin (b+1),∃w:FarWitnessSlots n b→ℝ,
      (∀k,farMidRead w k=mid k)∧farBasisRead w 0 0=farMidRead w 0∧
      (∀k:Fin b,k.val<s.val→FarWitnessStep B y a c w k)∧
      ∃P:FarBasisPacket D (b-s.val) (s.val+1),P.U=farBasisRead w s∧
      ∀M:ℝ,0≤M→∀ξ:Ambient n,
        (∀j≤D.b,markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|)→
        P.good t (R^s.val*M) ξ:=by
    intro s
    induction s using Fin.induction with
    | zero=>
      let w:=farWitnessInitial mid
      have hidx:D.b=b-(0:Fin (b+1)).val:=by simpa using hb
      obtain ⟨P,hPU,hPA,hPG⟩:=farPacket_reindex_full (farTerminalPacket D hac) hidx
      refine ⟨w,farWitnessInitial_mid mid,?_,fun k hk=>False.elim (by omega),P,?_,?_⟩
      · rw [show farBasisRead w 0 0=mid 0 from farWitnessInitial_basis _ _ _,show farMidRead w 0=mid 0 from farWitnessInitial_mid _ _]
      · rw [hPU]
        funext i
        have hi:i=0:=Subsingleton.elim _ _
        subst i
        change D.X D.b ((a+c)/2)=farBasisRead (farWitnessInitial mid) 0 0
        rw [farWitnessInitial_basis]
        simp [mid,hb]
      · intro M hM ξ hS
        have hP: (farTerminalPacket D hac).good t (R^(0:Fin (b+1)).val*M) ξ:=by
          intro i
          have hEq:((farTerminalPacket D hac).U i)=D.X D.b t:=by
            obtain ⟨u,hu⟩:=D.last_constant
            exact (hu _ ⟨by linarith,by linarith⟩).trans (hu _ ht).symm
          change markerScale D t (markerDistance a c t) D.b*|1*⟪ξ,(farTerminalPacket D hac).U i⟫_ℝ|≤_
          rw [hEq,one_mul]
          simpa using hS D.b le_rfl
        exact (hPG t _ ξ).mpr hP
    | succ k ih=>
      obtain ⟨w,hMid,hBase,hOld,P,hPU,hGood⟩:=ih
      let j:=b-(k.val+1)
      have hj:j<D.b:=by unfold j;rw [hb];omega
      have hj':j+1=b-k.castSucc.val:=by unfold j;simp only [Fin.val_castSucc];omega
      obtain ⟨P',hP'₀,hP'₁,hP'G⟩:=farPacket_reindex_full P hj'.symm
      have hP':P'.U=farBasisRead w k.castSucc:=hP'₀.trans hPU
      have hD:∀i:Fin (k.val+1),∃v:Ambient n,FarCanonicalDual P'.U i v:=fun i=>ExistsUnique.exists (far_canonical_dual_existsUnique P'.independent i)
      choose V hV using hD
      have hAlpha:∀i:Fin (k.val+1),∃α:Fin (k.val+1)→ℝ,V i=farBasisLinearMap P'.U α:=fun i=>(hV i).1
      choose α hα using hAlpha
      obtain ⟨hDer,Hstep⟩:=actual_far_canonical_step D hac hj P' V hV
      have hQ:∀i:Fin (k.val+1),∃q∈C j (V i) (-⟪V i,D.X j ((a+c)/2)⟫_ℝ),
          |farCanonicalPrimitive D j V i t-q|≤H*markerDistance a c t*|D.w j t*P'.A i t|:=by
        intro i
        have he:(fun s=> -⟪V i,D.X j ((a+c)/2)⟫_ℝ+⟪V i,D.X j s⟫_ℝ)=farCanonicalPrimitive D j V i:=by
          funext s;unfold farCanonicalPrimitive;ring
        have hD':∀s∈Ioo a c,HasDerivAt (fun s=> -⟪V i,D.X j ((a+c)/2)⟫_ℝ+⟪V i,D.X j s⟫_ℝ) (D.w j s*P'.A i s) s:=by
          rw [he];exact hDer i
        obtain ⟨q,hq,hqB⟩:=hTrans j (by rw [←hb];exact hj.le) (V i) _ _ hD' t ht
        refine ⟨q,hq,?_⟩
        rw [←he]
        exact hqB
      choose q hq hqB using hQ
      obtain ⟨Q,hQU,hQA,hQ0,hQG⟩:=Hstep q
      let w':=farWitnessUpdate w k V α q Q.U
      have hPrev:farBasisRead w' k.castSucc=farBasisRead w k.castSucc:=farWitnessUpdate_basis_old _ _ _ _ _ _ _ (by intro h;have H:=congrArg Fin.val h;simp at H)
      have hMid':∀s,farMidRead w' s=mid s:=fun s=>(farWitnessUpdate_mid _ _ _ _ _ _ s).trans (hMid s)
      have hNew:farBasisRead w' k.succ=Q.U:=farWitnessUpdate_basis_new _ _ _ _ _ _
      have hDnew:farDualRead w' k=V:=farWitnessUpdate_dual_new _ _ _ _ _ _
      have hAnew:farAlphaRead w' k=α:=farWitnessUpdate_alpha_new _ _ _ _ _ _
      have hQnew:farChoiceRead w' k=q:=farWitnessUpdate_choice_new _ _ _ _ _ _
      have hMidJ:farMidRead w' k.succ=D.X j ((a+c)/2):=hMid' k.succ
      refine ⟨w',hMid',?_,?_,Q,hNew.symm,?_⟩
      · have he:farBasisRead w' (0:Fin (b+1))=farBasisRead w 0:=farWitnessUpdate_basis_old _ _ _ _ _ _ _ (by intro h;have H:=congrArg Fin.val h;simp at H)
        rw [he,hBase,hMid' 0,hMid 0]
      · intro s hs
        by_cases he:s=k
        · subst s
          unfold FarWitnessStep
          rw [hDnew,hAnew,hQnew,hNew,hPrev,←hP',hMidJ,hQU]
          refine ⟨?_,by simp,fun i=>by simp⟩
          intro i
          exact ⟨hα i,(hV i).2,(hC j (by rw [←hb];exact hj.le) _ _ _).mpr (hq i)⟩
        · have hs':s.val<k.val:=by have hne:s.val≠k.val:=fun h=>he (Fin.ext h);simp only [Fin.val_succ] at hs;omega
          exact (farWitnessUpdate_step_old B y a c w k s hs' V α q Q.U).mpr (hOld s hs')
      · intro M hM ξ hS
        have hM':0≤R^k.val*M:=mul_nonneg (pow_nonneg (by linarith) _) hM
        have hMle:M≤R^k.val*M:=by nth_rw 1 [←one_mul M];exact mul_le_mul_of_nonneg_right (one_le_pow₀ hR) hM
        have hStep:=hQG t ht hH hM' ξ hqB ((hP'G _ _ _).mpr (hGood M hM ξ hS))
          ((hS j hj.le).trans (mul_le_mul_of_nonneg_right hMle (abs_nonneg _)))
        have hK:1+(((k.val+1:ℕ):ℝ)+1)*H≤R:=by
          unfold R
          have hh:((k.val+1:ℕ):ℝ)≤(b:ℝ):=by exact_mod_cast (show k.val+1≤b by omega)
          simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_right hh 1) hH) 1
        intro i
        apply (hStep i).trans
        have h1:=mul_le_mul_of_nonneg_right hK hM'
        have he:R*(R^k.val*M)=R^k.succ.val*M:=by simp [pow_succ];ring
        rw [he] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  obtain ⟨w,hMid,hBase,hSteps,P,hPU,hGood⟩:=hInd (Fin.last b)
  have hidx:b-(Fin.last b).val=0:=by simp
  obtain ⟨Q,hQU,hQA,hQG⟩:=farPacket_reindex_full P hidx
  refine ⟨w,?_,Q,hQU.trans hPU,?_⟩
  · rw [farWitnessRelation_steps]
    refine ⟨fun k=>?_,hBase,fun k=>hSteps k (by simp)⟩
    rw [hMid k]
    exact hA _ (Nat.sub_le ..)
  · intro M hM ξ hS
    apply (hQG _ _ _).mpr
    exact hGood M hM ξ hS

end
end R604
