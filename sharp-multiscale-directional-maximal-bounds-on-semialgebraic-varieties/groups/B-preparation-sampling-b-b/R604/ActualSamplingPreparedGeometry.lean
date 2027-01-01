module
public import R604.PublicPaperVocabulary
public import R604.ActualSamplingPreparedBranches

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: SamplingGroupLabel

/-- Actual shared-marker lower-dimensional geometry of Section 7.
Each group has a genuine semialgebraic carrier over y alone and
the exact actual comparison vectors. The group count is linear
in r+1, not a product over the sample or over independent markers.
Near recipes share one selected root graph; far recipes use a
fixed tuple of parameter-only graphs. -/
theorem actual_sampling_prepared_geometry {m n s E r:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (R:Fin r→Ambient n)
    (hFin:∀z i,(actualFiberMarkers (P.D z) (R i)).Finite)
    (hNearest:∀z,∃e∈actualSampleMarkerSet (P.D z) R,
      0< |e-P.t z|∧ |e-P.t z|=actualSampleRadius (P.D z) (P.t z) R∧
      |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ∃J:Finset (SamplingGroupLabel m n s),
      ∃F:ActualComparisonFamily n s (s*n) 1 α P.original,
      ∃g:α→SamplingGroupLabel m n s,
        F.B=samplingAnalyticBudget m n s P.b Q E∧
        (∀z,F.bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        J.card≤(samplingGroupCountPoly m n s P.b).eval E*(r+1)∧
        (∀z,g z∈J)∧
        ∀B∈J,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n)→Ambient n,
          GroupCarrier ((samplingGroupComplexityPoly m n s P.b).eval E) m S W∧
          ∀z,g z=B→P.y z∈S∧W (P.y z)=F.w z:=by
  obtain ⟨Lroot,hRoot,hRootP,hRootCov⟩:=actual_sampling_marker_roster P.V P.S P.X P.A P.hAS P.hAD P.hA
    P.y P.hy P.a P.c P.D P.hac P.hDom P.hX P.Aleft P.Aright P.hLeft P.hRight P.hLS P.hLD P.hRS P.hRD P.hLa P.hRc R hFin
  obtain ⟨Lfar,hFar,hFarCov⟩:=actual_prepared_far_branches P Q hQ
  let Droot:ℕ:=(samplingRootPoly m n).eval E
  let Dcommon:ℕ:=(samplingCommonPoly m n s P.b).eval E
  let Drecipe:ℕ:=(samplingRecipePoly m n s P.b).eval E
  have hDr:Droot=(markerRootBudgetPoly m n).eval E+E+1:=by simp [Droot,samplingRootPoly]
  have hDc:Dcommon=Droot+E+1+∑i:Fin s,(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E:=by
    simp [Dcommon,Droot,samplingCommonPoly,Polynomial.eval_finsetSum]
  have hDrec:Drecipe=(cadNearVectorBudgetPoly m n).eval Dcommon+
    (∑i:Fin s,(cadFarVectorBudgetPoly m n (P.b i)).eval Dcommon)+(2+4*n):=by
    simp [Drecipe,Dcommon,samplingRecipePoly,Polynomial.eval_comp,Polynomial.eval_finsetSum]
  have hCommonRoot:Droot≤Dcommon:=by rw [hDc];omega
  have hCommonE:E≤Dcommon:=by rw [hDc];omega
  have hCommonFar:∀i:Fin s,(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E≤Dcommon:=by
    intro i
    have H:=Finset.single_le_sum (f:=fun i:Fin s=>(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [hDc];omega
  have hNearRec:nearGroupRecipeBudget m n Dcommon≤Drecipe:=by unfold nearGroupRecipeBudget;rw [hDrec];omega
  have hFarRec:farGroupRecipeBudget m n s Dcommon P.b≤Drecipe:=by unfold farGroupRecipeBudget;rw [hDrec];omega
  have hNearR:∀G:↥Lroot,∃B:SamplingGroupLabel m n s,
      (∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤nearGroupRecipeBudget m n Dcommon∧(B j).degree≤nearGroupRecipeBudget m n Dcommon)∧
      ∀y:Ambient m,∀e:ℝ,(∀i,y∈P.V i∧e∈P.S i y)→G.val.holds (concatAmbient y (scalarPoint e))→
        ∀j:Fin (s*n),(B j).holds (concatAmbient y
          (markerPaddedVector (fun k:Fin (P.b (finProdFinEquiv.symm j).1+1)=>P.X (finProdFinEquiv.symm j).1 k.val y e)
            (finProdFinEquiv.symm j).2)):=by
    intro G
    have H:=hRootP G.val G.property
    exact actual_near_group_recipe P.b P.V P.S P.X P.A
      (fun i j=>(P.hAS i j).trans hCommonE) (fun i j=>(P.hAD i j).trans hCommonE)
      P.hA G.val H.1 (H.2.1.trans (hDr.symm ▸ hCommonRoot)) (H.2.2.trans (hDr.symm ▸ hCommonRoot))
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
  let N:Finset (SamplingGroupLabel m n s):=Finset.univ.image BN
  let Fars:Finset (SamplingGroupLabel m n s):=Finset.univ.image BF
  let J:=N∪Fars
  have hN:N.card≤(2*s*r+2)*Droot:=Finset.card_image_le.trans (by simpa [hDr] using hRoot)
  have hF:Fars.card≤Dcommon^s:=by
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
    calc
      _≤∏i:Fin s,Dcommon:=Finset.prod_le_prod' (fun i _=>(hFar i).1.trans (hCommonFar i))
      _=_:=by simp
  have hJ:J.card≤(samplingGroupCountPoly m n s P.b).eval E*(r+1):=by
    have hcard: J.card≤(2*s*r+2)*Droot+Dcommon^s:=(Finset.card_union_le _ _).trans (Nat.add_le_add hN hF)
    simp only [samplingGroupCountPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
    change J.card≤((2*s+2)*Droot+Dcommon^s)*(r+1)
    apply hcard.trans
    calc
      _≤((2*s+2)*(r+1))*Droot+Dcommon^s*(r+1):=Nat.add_le_add
        (Nat.mul_le_mul_right _ (by nlinarith)) (by nth_rw 1 [←mul_one (Dcommon^s)];gcongr;omega)
      _=_:=by ring
  have hJProp:∀B∈J,∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤Drecipe∧(B j).degree≤Drecipe:=by
    intro B hB j
    rcases Finset.mem_union.mp hB with hB|hB
    · obtain ⟨G,hG,rfl⟩:=Finset.mem_image.mp hB
      exact ⟨(hBN G j).1,(hBN G j).2.1.trans hNearRec,(hBN G j).2.2.trans hNearRec⟩
    · obtain ⟨G,hG,rfl⟩:=Finset.mem_image.mp hB
      exact ⟨(hBF G j).1,(hBF G j).2.1.trans hFarRec,(hBF G j).2.2.trans hFarRec⟩
  let K:ℝ:=samplingAnalyticBudget m n s P.b Q E
  have hK:1≤K:=samplingAnalyticBudget_ge_one m n s E P.b Q
  let bad:=fun z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)
  have hChoose:∀z:α,∃B∈J,∃Ex:MarkerComparisonExpansion n s n (P.original z) K (bad z),
      ∀j:Fin (s*n),(B j).holds (concatAmbient (P.y z) (Ex.U (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)):=by
    intro z
    obtain ⟨e,he,hρ,hEq,hDist⟩:=hNearest z
    by_cases hNear:|e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)
    · obtain ⟨G,hG,hGe⟩:=hRootCov z e he
      let M:↥Lroot:=⟨G,hG⟩
      obtain ⟨q,hSum,hGood⟩:=actual_prepared_near_branch P Q z e hρ hNear
      let Ex:MarkerComparisonExpansion n s n (P.original z) K (bad z):=
        ⟨fun i=>markerPaddedVector (fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e),q,hSum,fun ξ hξ i j=>hGood ξ (by rw [hEq];exact hξ) i j⟩
      refine ⟨BN M,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨M,Finset.mem_univ _,rfl⟩),Ex,?_⟩
      have heJ:e∈Ioo (P.a z) (P.c z):=(marker_near_interval (P.ht z) P.hK hρ hNear e ⟨by linarith [neg_abs_le (e-P.t z)],by linarith [le_abs_self (e-P.t z)]⟩).1
      exact hBNexact M (P.y z) e (fun i=>⟨P.hy z i,by rw [P.hDom z i];exact heJ⟩) hGe
    · obtain ⟨G,w,q,hw,hSum,hGood⟩:=hFarCov z e (lt_of_not_ge hNear) hρ hDist
      let Ex:MarkerComparisonExpansion n s n (P.original z) K (bad z):=
        ⟨fun i=>markerPaddedVector (farBasisRead (w i) (Fin.last (P.b i))),q,hSum,fun ξ hξ i j=>hGood ξ (by rw [hEq];exact hξ) i j⟩
      refine ⟨BF G,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨G,Finset.mem_univ _,rfl⟩),Ex,?_⟩
      exact hBFexact G (P.y z) (P.a z) (P.c z) (P.hLa z) (P.hRc z) w hw
  choose g hg Ex hEx using hChoose
  let F:=actualMarkerComparisonFamily hK bad (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _) Ex
  refine ⟨J,F,g,rfl,fun z=>rfl,hJ,hg,?_⟩
  intro B hB
  obtain ⟨S,W,hCarrier,hExact⟩:=actual_marker_group_carrier B
    (fun j=>(hJProp B hB j).1) (fun j=>(hJProp B hB j).2.1) (fun j=>(hJProp B hB j).2.2)
  refine ⟨S,W,?_,?_⟩
  · simpa [samplingGroupComplexityPoly,Polynomial.eval_comp,Drecipe] using hCarrier
  · intro z hz
    apply (hExact (P.y z) (F.w z)).mp
    intro j
    rw [←hz]
    exact hEx z j

end
end R604
