module
public import R604.ActualCanonicalMarkerSource

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

/-- The group construction for canonical comparisons uses identical
operators at common dyadic levels, independently of the local near
endpoint labels and the choice of semialgebraic formula rosters. -/
theorem actual_sampling_named_geometry_canonical {m n s E r:ℕ}{α β:Type*}
    (P:SamplingPreparedCell m n s E α)(Q:ℕ[X])(src:PreparedCanonicalMarkerSource P Q)
    (R:Fin r→Ambient n)(G:β→SAExpr (m+1))
    (hG:∀k,lastCoordinateGraph (G k).denotation)
    (hGS:∀k,(G k).size≤(physicalMarkHeightBudgetPoly m n s).eval E)
    (hGD:∀k,(G k).degree≤(physicalMarkHeightBudgetPoly m n s).eval E)
    (name:α→β)(e:α→ℝ)
    (he:∀z,(G (name z)).holds (concatAmbient (P.y z) (scalarPoint (e z))))
    (hρ:∀z,0< |e z-P.t z|)
    (hEq:∀z,|e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ∃Near:β→SamplingGroupLabel m n s,∃Far:Finset (SamplingGroupLabel m n s),
      let F:=src.family R e hρ hEq hDist
      ∃g:α→SamplingGroupLabel m n s,
        F.B=samplingAnalyticBudget m n s P.b Q E∧
        (∀z,F.bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        Far.card≤((namedSamplingCommonPoly m n s P.b).eval E)^s∧
        (∀z,g z=Near (name z)∨g z∈Far)∧
        ∀B:SamplingGroupLabel m n s,(∃k,Near k=B)∨B∈Far→∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n)→Ambient n,
          GroupCarrier ((namedSamplingCarrierPoly m n s P.b).eval E) m S W∧
          ∀z,g z=B→P.y z∈S∧W (P.y z)=F.w z:=by
  let Lfar:=src.Lfar
  have hFar:=src.hFar
  let Dheight:ℕ:=(physicalMarkHeightBudgetPoly m n s).eval E
  let Dcommon:ℕ:=(namedSamplingCommonPoly m n s P.b).eval E
  let Drecipe:ℕ:=(namedSamplingRecipePoly m n s P.b).eval E
  have hDc:Dcommon=Dheight+E+1+∑i:Fin s,(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E:=by
    simp [Dcommon,Dheight,namedSamplingCommonPoly,Polynomial.eval_finsetSum]
  have hDrec:Drecipe=(cadNearVectorBudgetPoly m n).eval Dcommon+
    (∑i:Fin s,(cadFarVectorBudgetPoly m n (P.b i)).eval Dcommon)+(2+4*n):=by
    simp [Drecipe,Dcommon,namedSamplingRecipePoly,Polynomial.eval_comp,Polynomial.eval_finsetSum]
  have hCommonHeight:Dheight≤Dcommon:=by rw [hDc];omega
  have hCommonE:E≤Dcommon:=by rw [hDc];omega
  have hCommonFar:∀i:Fin s,(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E≤Dcommon:=by
    intro i
    have H:=Finset.single_le_sum (f:=fun i:Fin s=>(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [hDc];omega
  have hNearRec:nearGroupRecipeBudget m n Dcommon≤Drecipe:=by unfold nearGroupRecipeBudget;rw [hDrec];omega
  have hFarRec:farGroupRecipeBudget m n s Dcommon P.b≤Drecipe:=by unfold farGroupRecipeBudget;rw [hDrec];omega
  have hNearR:∀k:β,∃B:SamplingGroupLabel m n s,
      (∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤nearGroupRecipeBudget m n Dcommon∧(B j).degree≤nearGroupRecipeBudget m n Dcommon)∧
      ∀y:Ambient m,∀e:ℝ,(∀i,y∈P.V i∧e∈P.S i y)→(G k).holds (concatAmbient y (scalarPoint e))→
        ∀j:Fin (s*n),(B j).holds (concatAmbient y
          (markerPaddedVector (fun k:Fin (P.b (finProdFinEquiv.symm j).1+1)=>P.X (finProdFinEquiv.symm j).1 k.val y e)
            (finProdFinEquiv.symm j).2)):=by
    intro k
    exact actual_near_group_recipe P.b P.V P.S P.X P.A
      (fun i j=>(P.hAS i j).trans hCommonE) (fun i j=>(P.hAD i j).trans hCommonE)
      P.hA (G k) (hG k) ((hGS k).trans hCommonHeight) ((hGD k).trans hCommonHeight)
  choose BN hBN hBNexact using hNearR
  have hFarR:∀G:((i:Fin s)→↥(Lfar i)),∃B:SamplingGroupLabel m n s,
      (∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤farGroupRecipeBudget m n s Dcommon P.b∧
        (B j).degree≤farGroupRecipeBudget m n s Dcommon P.b)∧
      ∀y:Ambient m,∀a c:ℝ,P.Aleft.holds (concatAmbient y (scalarPoint a))→P.Aright.holds (concatAmbient y (scalarPoint c))→
      ∀w:∀i:Fin s,FarWitnessSlots n (P.b i)→ℝ,
        (∀i,(G i).val.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint (w i))))→
        ∀j:Fin (s*n),(B j).holds (concatAmbient y
          (markerPaddedVector (farBasisRead (w (finProdFinEquiv.symm j).1) (Fin.last (P.b (finProdFinEquiv.symm j).1))) (finProdFinEquiv.symm j).2)):=by
    intro G
    exact actual_far_group_recipe P.b P.Aleft P.Aright P.hLeft P.hRight
      (P.hLS.trans hCommonE) (P.hLD.trans hCommonE) (P.hRS.trans hCommonE) (P.hRD.trans hCommonE) (fun i=>(G i).val)
      (fun i=>(hFar i).2 _ (G i).property |>.1)
      (fun i=>((hFar i).2 _ (G i).property).2.1.trans (hCommonFar i))
      (fun i=>((hFar i).2 _ (G i).property).2.2.trans (hCommonFar i))
  choose BF hBF hBFexact using hFarR
  let Fars:Finset (SamplingGroupLabel m n s):=Finset.univ.image BF
  have hF:Fars.card≤Dcommon^s:=by
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
    calc
      _≤∏i:Fin s,Dcommon:=Finset.prod_le_prod' (fun i _=>(hFar i).1.trans (hCommonFar i))
      _=_:=by simp
  have hJProp:∀B,(∃k,BN k=B)∨B∈Fars→∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤Drecipe∧(B j).degree≤Drecipe:=by
    intro B hB j
    rcases hB with ⟨k,rfl⟩|hB
    · exact ⟨(hBN k j).1,(hBN k j).2.1.trans hNearRec,(hBN k j).2.2.trans hNearRec⟩
    · obtain ⟨G,hG,rfl⟩:=Finset.mem_image.mp hB
      exact ⟨(hBF G j).1,(hBF G j).2.1.trans hFarRec,(hBF G j).2.2.trans hFarRec⟩
  let F:=src.family R e hρ hEq hDist
  have hChoose:∀z:α,∃B:SamplingGroupLabel m n s,(B=BN (name z)∨B∈Fars)∧
      ∀j:Fin (s*n),(B j).holds (concatAmbient (P.y z)
        ((src.expand z (e z) (hρ z) (hDist z)).U (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)):=by
    intro z
    by_cases hNear:|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)
    · refine ⟨BN (name z),Or.inl rfl,?_⟩
      have heJ:e z∈Ioo (P.a z) (P.c z):=(marker_near_interval (P.ht z) P.hK (hρ z) hNear (e z) ⟨by linarith [neg_abs_le (e z-P.t z)],by linarith [le_abs_self (e z-P.t z)]⟩).1
      have H:=hBNexact (name z) (P.y z) (e z) (fun i=>⟨P.hy z i,by rw [P.hDom z i];exact heJ⟩) (he z)
      intro j
      unfold PreparedCanonicalMarkerSource.expand
      rw [dif_pos hNear,(src.Near z (e z) (hρ z) hNear).property]
      exact H j
    · let W:=src.Far z (e z) (lt_of_not_ge hNear) (hρ z) (hDist z)
      refine ⟨BF W.1,Or.inr (Finset.mem_image.mpr ⟨W.1,Finset.mem_univ _,rfl⟩),?_⟩
      have H:=hBFexact W.1 (P.y z) (P.a z) (P.c z) (P.hLa z) (P.hRc z) W.2.1 W.2.2.property.1
      intro j
      unfold PreparedCanonicalMarkerSource.expand
      rw [dif_neg hNear]
      change (BF W.1 j).holds (concatAmbient (P.y z) (W.2.2.val.U (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
      rw [W.2.2.property.2]
      exact H j
  choose g hg hEx using hChoose
  refine ⟨BN,Fars,g,rfl,fun z=>rfl,hF,hg,?_⟩
  intro B hB
  obtain ⟨S,W,hCarrier,hExact⟩:=actual_marker_group_carrier B
    (fun j=>(hJProp B hB j).1) (fun j=>(hJProp B hB j).2.1) (fun j=>(hJProp B hB j).2.2)
  refine ⟨S,W,?_,?_⟩
  · simpa [namedSamplingCarrierPoly,Polynomial.eval_comp,Drecipe] using hCarrier
  · intro z hz
    apply (hExact (P.y z) (F.w z)).mp
    intro j
    rw [←hz]
    exact hEx z j

end
end R604
