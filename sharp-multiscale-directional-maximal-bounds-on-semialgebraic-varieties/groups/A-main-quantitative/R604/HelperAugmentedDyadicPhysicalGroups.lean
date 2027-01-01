module
public import R604.ActualDyadicPhysicalGroups
public import R604.HelperAugmentedCanonicalNamedGeometry
public import R604.HelperAugmentedDyadicCount
public import R604.ActualDyadicGroupCount

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 5000000

abbrev AugmentedDyadicPhysicalGroup (n s q L r:ℕ):=
  DyadicGroupName (MarkSegmentName (Fin r) L ((s+q)*(n+1)^2))
    (AdjacentSegment (MarkName (Fin r⊕Fin r) ((s+q)*(n+1)^2)))
    (AugmentedSamplingLabel 1 n s q) (AugmentedSamplingLabel 1 n s q)

def augmentedDyadicPhysicalGroupCountPoly (n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  (Polynomial.C 2*augmentedNamedCountPoly 1 n s q b)^2

/-- The literal old and fresh comparison group geometry for one dyadic
step, using the canonical comparison at each of its two levels. All
original labels and both independent-radius families are retained.
The maximal number of occupied groups over one old segment is exactly
the bounded recipe count times its true fresh string count. -/
theorem actual_augmented_dyadic_physical_groups {n s q E L r:ℕ}{α:Type*}[Fintype α]
    (P:SamplingPreparedCell 1 n (s+q) E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (col:ℕ→α)(idx:α→ℕ)(hIdx:∀z,idx z≤L∧P.y z=P.y (col (idx z)))
    (x y:Fin r→Ambient n×ℝ)
    (hRoots₀:∀j:ℕ,∀i:Fin r,actualFiberMarkers (P.D (col j)) (x i).1=
      {u|∃m:Fin ((s+q)*(n+1)^2),orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)=u})
    (hRoots₁:∀j:ℕ,∀i:Fin r,actualFiberMarkers (P.D (col j)) (y i).1=
      {u|∃m:Fin ((s+q)*(n+1)^2),orderedMarkerHeight (P.D (col j)) (y i).1 (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) (y i).1 (m.val+1)=u})
    (hAv₀:∀z,P.t z∉actualIndexedMarkerSet (P.D z) x)
    (hAv₁:∀z,P.t z∉actualIndexedMarkerSet (P.D z) (fullMarkSample x y)):
    let C:=P.reindex col
    let R:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
    let F₀:=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicOldSpectral x)
    let F₁:=canonicalAugmentedTotalFamily src Ψ hΨ (dyadicFullSpectral x y)
    ∃g:α→AugmentedDyadicPhysicalGroup n s q L r,
      (∀z,(g z).1∈R.segmentFamily Finset.univ (fun i=>x i.val))∧
      (∀c:MarkSegmentName (Fin r) L ((s+q)*(n+1)^2),
        ((Finset.univ.image g).filter (fun a=>a.1=c)).card≤
          (augmentedDyadicPhysicalGroupCountPoly n s q P.b).eval E*R.newSegmentCount x y c)∧
      (∀a∈Finset.univ.image g,∃S₀:Set (Ambient 1),∃W₀:Ambient 1→Fin (s*n+q)→Ambient n,
        ∃S₁:Set (Ambient 1),∃W₁:Ambient 1→Fin (s*n+q)→Ambient n,
        GroupCarrier ((augmentedNamedCarrierPoly 1 n s q P.b).eval E) 1 S₀ W₀∧
        GroupCarrier ((augmentedNamedCarrierPoly 1 n s q P.b).eval E) 1 S₁ W₁∧
        ∀z,g z=a→P.y z∈S₀∧P.y z∈S₁∧W₀ (P.y z)=Fin.addCases (F₀.w z) (F₀.signAt z)∧W₁ (P.y z)=Fin.addCases (F₁.w z) (F₁.signAt z))∧
      (∀z,(g z).1.1.val≤ idx z∧ idx z≤(g z).1.2.1.val∧
        physicalLabelGap P x z (g z).1.2.2.1 (g z).1.2.2.2):=by
  dsimp only
  let C:=P.reindex col
  let R:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
  let R₀:=dyadicOldSpectral x
  let R₁:=dyadicFullSpectral x y
  have H:∀z:α,∃old:MarkSegmentName (Fin r) L ((s+q)*(n+1)^2),old∈R.segmentFamily Finset.univ (fun i=>x i.val)∧
      old.1.val≤ idx z∧ idx z≤old.2.1.val∧physicalLabelGap P x z old.2.2.1 old.2.2.2∧
      ∃fresh∈R.newSegmentRoster x y old,fresh.l≤ idx z-old.1.val∧ idx z-old.1.val≤fresh.u∧
        physicalLabelGap P (fullMarkSample x y) z fresh.edge.1 fresh.edge.2:=
    fun z=>actual_label_gap_old_new P col x y z (idx z) (hIdx z).1 (hIdx z).2 (hRoots₀ (idx z)) (hRoots₁ (idx z)) (hAv₀ z) (hAv₁ z)
  choose old hOld hL hU hGap₀ fresh hFresh hFL hFU hGap₁ using H
  let name₀:=fun z=>physicalGapNearestName P x z (old z).2.2.1 (old z).2.2.2
  let name₁:=fun z=>physicalGapNearestName P (fullMarkSample x y) z (fresh z).edge.1 (fresh z).edge.2
  have H₀:∀z,physicalNameHeight P x z (name₀ z)=canonicalSampleHeight P R₀ z∧
      0< |canonicalSampleHeight P R₀ z-P.t z|∧ |canonicalSampleHeight P R₀ z-P.t z|=actualSampleRadius (P.D z) (P.t z) R₀∧
      |canonicalSampleHeight P R₀ z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z):=
    fun z=>actual_physical_gap_canonical_name P x (Equiv.refl _) z _ _ (hGap₀ z) (hAv₀ z)
  have H₁:∀z,physicalNameHeight P (fullMarkSample x y) z (name₁ z)=canonicalSampleHeight P R₁ z∧
      0< |canonicalSampleHeight P R₁ z-P.t z|∧ |canonicalSampleHeight P R₁ z-P.t z|=actualSampleRadius (P.D z) (P.t z) R₁∧
      |canonicalSampleHeight P R₁ z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z):=
    fun z=>actual_physical_gap_canonical_name P (fullMarkSample x y) finSumFinEquiv.symm z _ _ (hGap₁ z) (hAv₁ z)
  have hV₀:canonicalSampleValid P R₀:=⟨fun z=>(H₀ z).2.1,fun z=>(H₀ z).2.2.1,fun z=>(H₀ z).2.2.2⟩
  have hV₁:canonicalSampleValid P R₁:=⟨fun z=>(H₁ z).2.1,fun z=>(H₁ z).2.2.1,fun z=>(H₁ z).2.2.2⟩
  choose G₀ hG₀ hGS₀ hGD₀ hGE₀ using (fun a:MarkName (Fin r) ((s+q)*(n+1)^2)=>actual_physical_name_height_graph P x a)
  choose G₁ hG₁ hGS₁ hGD₁ hGE₁ using (fun a:MarkName (Fin r⊕Fin r) ((s+q)*(n+1)^2)=>actual_physical_name_height_graph P (fullMarkSample x y) a)
  obtain ⟨g₀,L₀,hLC₀,hg₀,hGeo₀⟩:=actual_augmented_named_geometry_canonical P Q src R₀ G₀ hG₀ hGS₀ hGD₀ name₀ (canonicalSampleHeight P R₀)
    (fun z=>(hGE₀ (name₀ z) z _).mpr (H₀ z).1.symm) hV₀.1 hV₀.2.1 hV₀.2.2
  obtain ⟨g₁,L₁,hLC₁,hg₁,hGeo₁⟩:=actual_augmented_named_geometry_canonical P Q src R₁ G₁ hG₁ hGS₁ hGD₁ name₁ (canonicalSampleHeight P R₁)
    (fun z=>(hGE₁ (name₁ z) z _).mpr (H₁ z).1.symm) hV₁.1 hV₁.2.1 hV₁.2.2
  let g:α→AugmentedDyadicPhysicalGroup n s q L r:=fun z=>(old z,fresh z,g₀ z,g₁ z)
  refine ⟨g,hOld,?_,?_,fun z=>⟨hL z,hU z,hGap₀ z⟩⟩
  · intro c
    let K:ℕ:=(augmentedNamedCountPoly 1 n s q P.b).eval E
    let A₀:=fun c:MarkSegmentName (Fin r) L ((s+q)*(n+1)^2)=>L₀ c.2.2.1∪L₀ c.2.2.2
    let A₁:=fun s:AdjacentSegment (MarkName (Fin r⊕Fin r) ((s+q)*(n+1)^2))=>L₁ s.edge.1∪L₁ s.edge.2
    have hA₀:∀c,(A₀ c).card≤2*K:=fun c=>(Finset.card_union_le _ _).trans ((Nat.add_le_add (hLC₀ _) (hLC₀ _)).trans_eq (by omega))
    have hA₁:∀s,(A₁ s).card≤2*K:=fun s=>(Finset.card_union_le _ _).trans ((Nat.add_le_add (hLC₁ _) (hLC₁ _)).trans_eq (by omega))
    have H:=actual_augmented_dyadic_group_count Finset.univ old fresh g₀ g₁ (R.newSegmentRoster x y)
      A₀ A₁ (2*K) (2*K) hA₀ hA₁ (fun z _=>hFresh z) (fun z _=>?_) (fun z _=>?_) c
    · have H' : ((Finset.univ.image g).filter (fun a=>a.1=c)).card≤
          (2*K)*(2*K)*(R.newSegmentRoster x y c).card:=by
        convert H using 1
        congr 1
        ext a
        simp only [Finset.mem_filter,Finset.mem_image]
        rfl
      change _≤(augmentedDyadicPhysicalGroupCountPoly n s q P.b).eval E*(R.newSegmentRoster x y c).card
      simpa [augmentedDyadicPhysicalGroupCountPoly,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C,pow_two,K] using H'
    · rcases physical_gap_nearest_name_choice P x z (old z).2.2.1 (old z).2.2.2 with hN|hN
      · exact Finset.mem_union_left _ (hN ▸ hg₀ z)
      · exact Finset.mem_union_right _ (hN ▸ hg₀ z)
    · rcases physical_gap_nearest_name_choice P (fullMarkSample x y) z (fresh z).edge.1 (fresh z).edge.2 with hN|hN
      · exact Finset.mem_union_left _ (hN ▸ hg₁ z)
      · exact Finset.mem_union_right _ (hN ▸ hg₁ z)
  · intro a ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
    have hB₀:∃k,g₀ z∈L₀ k:=⟨name₀ z,hg₀ z⟩
    have hB₁:∃k,g₁ z∈L₁ k:=⟨name₁ z,hg₁ z⟩
    obtain ⟨S₀,W₀,hC₀,hW₀⟩:=hGeo₀ (g₀ z) hB₀
    obtain ⟨S₁,W₁,hC₁,hW₁⟩:=hGeo₁ (g₁ z) hB₁
    refine ⟨S₀,W₀,S₁,W₁,hC₀,hC₁,?_⟩
    intro u hu
    have hu₀:g₀ u=g₀ z:=congrArg (fun a:AugmentedDyadicPhysicalGroup n s q L r=>a.2.2.1) hu
    have hu₁:g₁ u=g₁ z:=congrArg (fun a:AugmentedDyadicPhysicalGroup n s q L r=>a.2.2.2) hu
    have h0:=hW₀ u hu₀
    have h1:=hW₁ u hu₁
    refine ⟨h0.1,h1.1,?_,?_⟩
    · change W₀ (P.y u)=Fin.addCases ((canonicalAugmentedTotalFamily src Ψ hΨ R₀).w u) ((canonicalAugmentedTotalFamily src Ψ hΨ R₀).signAt u)
      unfold canonicalAugmentedTotalFamily
      rw [dif_pos hV₀]
      exact h0.2
    · change W₁ (P.y u)=Fin.addCases ((canonicalAugmentedTotalFamily src Ψ hΨ R₁).w u) ((canonicalAugmentedTotalFamily src Ψ hΨ R₁).signAt u)
      unfold canonicalAugmentedTotalFamily
      rw [dif_pos hV₁]
      exact h1.2

end
end R604
