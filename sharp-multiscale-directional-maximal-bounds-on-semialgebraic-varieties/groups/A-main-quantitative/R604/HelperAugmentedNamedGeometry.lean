module
public import R604.HelperSignNamedExpansionFormulas
public import R604.HelperClosedSignMarkerGraph
public import R604.HelperSignMarkerTransport
public import R604.ActualGroupPreparationInterface

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def augmentedSmoothOriginal {m n s q E:ℕ}{α:Type*}(P:SamplingPreparedCell m n (s+q) E α)(z:α)(i:Fin s):Ambient n:=
  P.original z (Fin.castAdd q i)

def augmentedSignOriginal {m n s q E:ℕ}{α:Type*}(P:SamplingPreparedCell m n (s+q) E α)(z:α)(j:Fin q):Ambient n:=
  P.original z (Fin.natAdd s j)

def augmentedSignAtMarker {m n s q E:ℕ}{α:Type*}(P:SamplingPreparedCell m n (s+q) E α)(z:α)(e:ℝ)(j:Fin q):Ambient n:=
  chainExtended (P.D z (Fin.natAdd s j)) 0 e

def augmentedSmoothBlock (s q n:ℕ)(j:Fin (s*n)):Fin ((s+q)*n):=
  finProdFinEquiv (Fin.castAdd q (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)

abbrev AugmentedSamplingLabel (m n s q:ℕ):=Fin (s*n+q)→SAExpr (m+n)

def augmentedRecipe {m n s q:ℕ}(B:SamplingGroupLabel m n (s+q))(G:Fin q→SAExpr (m+n)):AugmentedSamplingLabel m n s q:=
  Fin.addCases (fun j=>B (augmentedSmoothBlock s q n j)) G

def augmentedGroupVectors {n s q:ℕ}{v:Fin s→Ambient n}{B:ℝ}{bad:Set (Ambient n)}
    (Ex:MarkerComparisonExpansion n s n v B bad)(u:Fin q→Ambient n):Fin (s*n+q)→Ambient n:=
  Fin.addCases (fun j=>Ex.U (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) u

def augmentedSignBudgetPoly (m n s q:ℕ):ℕ[X]:=
  (closedSignMarkerBudgetPoly m n).comp (Polynomial.X+physicalMarkHeightBudgetPoly m n (s+q))

def augmentedNamedRecipePoly (m n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  namedSamplingRecipePoly m n (s+q) b+augmentedSignBudgetPoly m n s q

def augmentedNamedCountPoly (m n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  (((namedSamplingCommonPoly m n (s+q) b)^(s+q))+1)*(augmentedSignBudgetPoly m n s q)^q

def augmentedNamedCarrierPoly (m n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  (cadMarkerGroupBudgetPoly m n (s*n+q)).comp (augmentedNamedRecipePoly m n s q b)

/-- Genuine joint comparison geometry, retaining the same actual
sample marker for every sign vector also in the far-marker branch.
The number of possible joint formulas for ONE named marker is
polynomial, independently of the number of sample marks. -/
theorem actual_augmented_named_geometry {m n s q E r:ℕ}{α β:Type*}
    (P:SamplingPreparedCell m n (s+q) E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (R:Fin r→Ambient n)(G:β→SAExpr (m+1))
    (hG:∀k,lastCoordinateGraph (G k).denotation)
    (hGS:∀k,(G k).size≤(physicalMarkHeightBudgetPoly m n (s+q)).eval E)
    (hGD:∀k,(G k).degree≤(physicalMarkHeightBudgetPoly m n (s+q)).eval E)
    (name:α→β)(e:α→ℝ)
    (he:∀z,(G (name z)).holds (concatAmbient (P.y z) (scalarPoint (e z))))
    (hρ:∀z,0< |e z-P.t z|)
    (hEq:∀z, |e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z, |e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ∃Ex:∀z,MarkerComparisonExpansion n s n (augmentedSmoothOriginal P z)
      (samplingAnalyticBudget m n (s+q) P.b Q E) (actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)),
    ∃g:α→AugmentedSamplingLabel m n s q,∃L:β→Finset (AugmentedSamplingLabel m n s q),
      (∀k,(L k).card≤(augmentedNamedCountPoly m n s q P.b).eval E)∧
      (∀z,g z∈L (name z))∧
      (∀B,(∃k,B∈L k)→∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n+q)→Ambient n,
        GroupCarrier ((augmentedNamedCarrierPoly m n s q P.b).eval E) m S W∧
        ∀z,g z=B→P.y z∈S∧W (P.y z)=augmentedGroupVectors (Ex z) (augmentedSignAtMarker P z (e z))) :=by
  obtain ⟨Near,Far,F,h,hFar,hNearFar,hProp,hF⟩:=actual_sampling_named_expansion_formulas P Q hQ R G hG hGS hGD name e he hρ hEq hDist
  let Ex (z:α):MarkerComparisonExpansion n s n (augmentedSmoothOriginal P z)
      (samplingAnalyticBudget m n (s+q) P.b Q E) (actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R)):=
    ⟨fun i=>(F z).U (Fin.castAdd q i),fun i=>(F z).A (Fin.castAdd q i),
      fun i=>(F z).expansion (Fin.castAdd q i),fun ξ hξ i j=>(F z).good ξ hξ (Fin.castAdd q i) j⟩
  let D₀:=E+(physicalMarkHeightBudgetPoly m n (s+q)).eval E
  have hE:E≤D₀:=by unfold D₀;omega
  let P':=P.rebudget hE
  have hM:(augmentedSignBudgetPoly m n s q).eval E=(closedSignMarkerBudgetPoly m n).eval D₀:=by
    simp [augmentedSignBudgetPoly,Polynomial.eval_comp,D₀]
  have hRoster:∀k:β,∀i:Fin q,∃L:Finset (SAExpr (m+n)),L.card≤(augmentedSignBudgetPoly m n s q).eval E∧
      (∀B∈L,cadVectorFiberGraph (n:=m) (m:=n) B∧B.size≤(augmentedSignBudgetPoly m n s q).eval E∧
        B.degree≤(augmentedSignBudgetPoly m n s q).eval E)∧
      ∀z, name z=k→∃B∈L,B.holds (concatAmbient (P.y z) (augmentedSignAtMarker P z (e z) i)):=by
    intro k i
    obtain ⟨L,hL,hLProp,hLCov⟩:=actual_closed_sign_marker_graphs P' (Fin.natAdd s i) (G k) (hG k)
      ((hGS k).trans (by unfold D₀;omega)) ((hGD k).trans (by unfold D₀;omega))
    refine ⟨L,by rwa [hM],fun B hB=>by rw [hM];exact hLProp B hB,?_⟩
    intro z hz
    have hEcc:e z∈Icc (P.a z) (P.c z):=by
      have ht:=P.ht z
      have hB1:|e z-P.t z|≤P.t z-P.a z:=(hDist z).trans (min_le_left _ _)
      have hB2:|e z-P.t z|≤P.c z-P.t z:=(hDist z).trans (min_le_right _ _)
      exact ⟨by linarith [neg_abs_le (e z-P.t z)],by linarith [le_abs_self (e z-P.t z)]⟩
    exact hLCov z (e z) hEcc (by rw [←hz];exact he z)
  choose A hA hAP hAC using hRoster
  let L (k:β):Finset (AugmentedSamplingLabel m n s q):=
    (Finset.univ:Finset (↥(insert (Near k) Far)×((i:Fin q)→↥(A k i)))).image
      (fun p=>augmentedRecipe (s:=s) (q:=q) p.1.val (fun i=>(p.2 i).val))
  have hLC:∀k,(L k).card≤(augmentedNamedCountPoly m n s q P.b).eval E:=by
    intro k
    have hC:(insert (Near k) Far).card≤((namedSamplingCommonPoly m n (s+q) P.b).eval E)^(s+q)+1:=by
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hFar _)
    have hS:Fintype.card ((i:Fin q)→↥(A k i))≤((augmentedSignBudgetPoly m n s q).eval E)^q:=by
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe]
      calc _≤∏_:Fin q,(augmentedSignBudgetPoly m n s q).eval E:=Finset.prod_le_prod' fun i _=>hA k i
           _=_:=by simp
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_coe]
    apply (Nat.mul_le_mul hC hS).trans_eq
    simp [augmentedNamedCountPoly]
  have hPick:∀z:α,∃g∈L (name z),∀j,(g j).holds (concatAmbient (P.y z) (augmentedGroupVectors (Ex z) (augmentedSignAtMarker P z (e z)) j)):=by
    intro z
    have hMem:h z∈insert (Near (name z)) Far:=Finset.mem_insert.mpr (hNearFar z)
    choose B hB hBC using fun i=>hAC (name z) i z rfl
    let p:↥(insert (Near (name z)) Far)×((i:Fin q)→↥(A (name z) i)):=⟨⟨h z,hMem⟩,fun i=>⟨B i,hB i⟩⟩
    refine ⟨augmentedRecipe (s:=s) (q:=q) (h z) B,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,?_⟩
    intro j
    induction j using Fin.addCases with
    | left j=>
      simp only [augmentedRecipe,augmentedGroupVectors,Fin.addCases_left] 
      change (h z (augmentedSmoothBlock s q n j)).holds (concatAmbient (P.y z)
        ((F z).U (Fin.castAdd q (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2))
      have H:=hF z (augmentedSmoothBlock s q n j)
      simpa [augmentedSmoothBlock] using H
    | right j=>simpa only [augmentedRecipe,augmentedGroupVectors,Fin.addCases_right] using hBC j
  choose g hg hgExact using hPick
  refine ⟨Ex,g,L,hLC,hg,?_⟩
  intro B hB
  obtain ⟨k,hk⟩:=hB
  obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hk
  let C:=augmentedRecipe (s:=s) (q:=q) p.1.val (fun i=>(p.2 i).val)
  have hC:∀j,cadVectorFiberGraph (n:=m) (m:=n) (C j)∧
      (C j).size≤(augmentedNamedRecipePoly m n s q P.b).eval E∧
      (C j).degree≤(augmentedNamedRecipePoly m n s q P.b).eval E:=by
    intro j
    induction j using Fin.addCases with
    | left j=>
      simp only [C,augmentedRecipe,Fin.addCases_left]
      have H:=hProp p.1.val (by rcases Finset.mem_insert.mp p.1.property with h|h;exact Or.inl ⟨k,h.symm⟩;exact Or.inr h) (augmentedSmoothBlock s q n j)
      exact ⟨H.1,H.2.1.trans (by simp [augmentedNamedRecipePoly]),H.2.2.trans (by simp [augmentedNamedRecipePoly])⟩
    | right j=>
      simp only [C,augmentedRecipe,Fin.addCases_right]
      have H:=hAP k j _ (p.2 j).property
      exact ⟨H.1,H.2.1.trans (by simp [augmentedNamedRecipePoly]),H.2.2.trans (by simp [augmentedNamedRecipePoly])⟩
  obtain ⟨S,W,hS,hW⟩:=actual_marker_group_carrier C (fun j=>(hC j).1) (fun j=>(hC j).2.1) (fun j=>(hC j).2.2)
  refine ⟨S,W,?_,?_⟩
  · simpa only [augmentedNamedCarrierPoly,Polynomial.eval_comp] using hS
  · intro z hz
    apply (hW (P.y z) (augmentedGroupVectors (Ex z) (augmentedSignAtMarker P z (e z)))).mp
    intro j
    unfold C
    rw [←hz]
    exact hgExact z j

end
end R604
