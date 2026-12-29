module
public import R532.ActualCFJLZProjectionFrost

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

/-- Physical incidence on an arbitrary actual tile.  The only
incidence step is the exact separately formalized Lemma2.3 callback,
and both interval count exponents remain separate. -/
theorem actual_incidence_tile {α:Type}(μ:Measure Plane)[IsFiniteMeasure μ]
    (o:Plane){W d η V δ cInc C u B F:ℝ}(hW:0<W)(hδ:0<δ)(hC:0<C)(hu:0<u)(hB:0<B)(hF:1 ≤ F)
    (P:Set Plane)(hP:MeasurableSet P)(hPsub:P⊆halfOpenSquare o W)
    (hGrowth:∀y r,δ ≤ r → r ≤ 1 → normalizedSquareMeasure μ o W P (physicalEuclideanBall y r) ≤ ENNReal.ofReal (C*r^d))
    (hInc:CFJLZIncidenceAt d η V δ cInc)
    (v intercept:α → ℝ)(L:Plane → Finset α)(Bank:Finset α)
    (hList:∀z∈P,L z⊆Bank ∧ u ≤ (L z).card)
    (hLine:∀z∈P,∀t∈L z,|v t| ≤ V ∧ |z.1-z.2*v t-intercept t| ≤ F*δ*W)
    (hSep:∀z∈P,∀t∈L z,∀s∈L z,t≠s → 10*δ ≤ |v t-v s|)
    (hCount:∀z∈P,∀x y:ℝ,δ ≤ y-x → y-x ≤ 1 → 
       (((L z).filter (fun t=>v t∈Icc x y)).card:ℝ) ≤ B*((y-x)/δ)^(min d (2-d)))
    (hEnds:∀z∈P,∀x y:ℝ,δ ≤ y-x → y-x ≤ 1 → 
       (((L z).filter (fun t=>v t∈Icc x y)).card:ℝ) ≤ ((L z).card:ℝ)*δ^(-η^3)*(y-x)^η):
    cInc*δ^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P)/C ≤ F*(Bank.card:ℝ) :=by
  let N:=normalizedSquareMeasure μ o W P
  let Q:=normalizedSquareSet o W P
  let b:=fun t=>(intercept t-o.1+o.2*v t)/W
  let L':Plane → Finset α:=fun z=>L (denormalizeSquare o W z)
  have hLineN:∀z∈Q,∀t∈L' z,|v t| ≤ V ∧ |z.1-z.2*v t-b t| ≤ F*δ:=by
    intro z hz t ht
    have H:=hLine (denormalizeSquare o W z) hz t ht
    refine ⟨H.1,?_⟩
    have he:z.1-z.2*v t-b t=
      ((denormalizeSquare o W z).1-(denormalizeSquare o W z).2*v t-intercept t)/W:=by
      unfold b denormalizeSquare
      dsimp;field_simp [hW.ne'];ring
    rw [he,abs_div,abs_of_pos hW,div_le_iff₀ hW]
    exact H.2
  have H:=hInc N Q (normalizedSquareSet_measurable o W hP) (normalizedSquareSet_sub o hW hPsub)
    C u B F hC hu hB hF hGrowth v b L' Bank (fun z hz=>hList _ hz) hLineN
    (fun z hz=>hSep _ hz) (fun z hz=>hCount _ hz) (fun z hz=>hEnds _ hz)
  have he:N.real Q=μ.real P:=by
    unfold Measure.real
    rw [normalizedSquareMeasure_total μ o hW hP]
  rwa [he] at H

/-- Actual full bank over all occupied projection tiles, together
with the exact one-label-per-violating-pair realization at each point.
The geometric data of §2.6 feed the same Borel measure and pointwise
label sets into Lemma2.3; no independent frequency choice. -/
theorem projection_violation_incidence {α:Type}(μ:Measure Plane)[IsFiniteMeasure μ]
    (Pairs:Finset α)(E:α → Set Plane)(v:α → ℝ){B S r R V:ℝ}
    (hS:1 ≤ S)(hr:0<r)(hR:0 ≤ R)(hB:0 ≤ B)(hV:∀i∈Pairs,|v i| ≤ V)
    (m:ℕ)(hm:1+V ≤ m)(hBound:∀i,∀z∈E i,|z.1| ≤ R∧|z.2| ≤ R)
    (P:Set Plane)(hP:MeasurableSet P){d η δ cInc C u Bcount F:ℝ}
    (hδ:0<δ)(hcInc:0<cInc)(hC:0<C)(hu:0<u)(hBcount:0<Bcount)(hF:1 ≤ F)
    (hFδ:1/S ≤ F*δ)(hInc:CFJLZIncidenceAt d η V δ cInc)
    (hGrowth:∀Q:GridIndex,∀y r',δ ≤ r' → r' ≤ 1 → 
      normalizedSquareMeasure μ (gridOrigin (0,0) (S^2*r) Q) (S^2*r)
        (P∩gridSquare (0,0) (S^2*r) Q) (physicalEuclideanBall y r') ≤ ENNReal.ofReal (C*r'^d))
    (hCountLow:∀z∈P,u ≤ ((projectionBadPairs Pairs μ E v S r B z).card:ℝ))
    (hSep:∀z∈P,∀i∈projectionBadPairs Pairs μ E v S r B z,
      ∀j∈projectionBadPairs Pairs μ E v S r B z,i≠j → 10*δ ≤ |v i-v j|)
    (hCount:∀z∈P,∀x y:ℝ,δ ≤ y-x → y-x ≤ 1 → 
      (((projectionBadPairs Pairs μ E v S r B z).filter (fun i=>-v i∈Icc x y)).card:ℝ) ≤ 
        Bcount*((y-x)/δ)^(min d (2-d)))
    (hEnds:∀z∈P,∀x y:ℝ,δ ≤ y-x → y-x ≤ 1 → 
      (((projectionBadPairs Pairs μ E v S r B z).filter (fun i=>-v i∈Icc x y)).card:ℝ) ≤ 
        ((projectionBadPairs Pairs μ E v S r B z).card:ℝ)*δ^(-η^3)*(y-x)^η):
    (B*cInc*δ^(2*η-d/2)*Bcount^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P)/C)  ≤ 
      F*(((2*(m:ℝ)+1)^2*5)*(∑i∈Pairs,μ.real (E i))) :=by
  let hS0:0<S:=by linarith
  let W:=S^2*r
  have hW:0<W:=mul_pos (sq_pos_of_pos hS0) hr
  let Bank:=projectionBadBank Pairs μ E v (B:=B) hS0 hr hR hBound
  let L:=projectionPointLabels Pairs μ E v S r B
  let Qs:=Bank.image (fun l=>l.2.1)
  let BankQ:=fun Q=>Bank.filter (fun l=>l.2.1=Q)
  let PQ:=fun Q=>P∩gridSquare (0,0) W Q
  let slope:=fun l:α×ProjectionLabel=>-v l.1
  let intercept:=fun l:α×ProjectionLabel=>(l.2.2:ℝ)*(S*r)
  have hListQ:∀Q,∀z∈PQ Q,L z⊆BankQ Q ∧ u ≤ ((L z).card:ℝ):=by
    intro Q z hz
    have hT:gridKey (0,0) W z=Q:=(gridKey_eq_iff _ hW _ _).mpr hz.2
    refine ⟨?_,by rw [projectionPointLabels_card];exact hCountLow z hz.1⟩
    intro l hl
    have H:=(projectionPointLabels_properties Pairs μ E v S r B z).2 l hl
    apply Finset.mem_filter.mpr
    refine ⟨projectionPointLabels_subset Pairs μ E v hS0 hr hR hBound z hl,?_⟩
    rw [H.2]
    exact hT
  have hLineQ:∀Q,∀z∈PQ Q,∀l∈L z,|slope l| ≤ V ∧ |z.1-z.2*slope l-intercept l| ≤ F*δ*W:=by
    intro Q z hz l hl
    have H:=(projectionPointLabels_properties Pairs μ E v S r B z).2 l hl
    refine ⟨by simp [slope,hV l.1 (Finset.mem_filter.mp H.1).1],?_⟩
    have hKey:(l.2.2)=axisKey 0 (S*r) (z.1+v l.1*z.2):=congrArg Prod.snd H.2
    have hW':0<S*r:=mul_pos hS0 hr
    have H':z.1+v l.1*z.2∈Ico ((l.2.2:ℝ)*(S*r)) ((l.2.2:ℝ)*(S*r)+S*r):=by
      rw [hKey]
      simpa using (axisKey_eq_iff hW' 0 _ _).mp rfl
    have hL:|z.1-z.2*slope l-intercept l| ≤ S*r:=by
      unfold slope intercept
      apply abs_le.mpr
      constructor <;> nlinarith only [H'.1,H'.2,hW']
    apply hL.trans
    have HH:=mul_le_mul_of_nonneg_right hFδ hW.le
    unfold W at HH ⊢
    convert HH using 1
    field_simp [hS0.ne']
  have hLabelSep:∀z∈P,∀a∈L z,∀b∈L z,a≠b → 10*δ ≤ |slope a-slope b|:=by
    intro z hz a ha b hb hne
    have H:=projectionPointLabels_properties Pairs μ E v S r B z
    have hneq:a.1≠b.1:=fun hh=>hne (H.1 ha hb hh)
    have H':=hSep z hz a.1 (H.2 a ha).1 b.1 (H.2 b hb).1 hneq
    change 10*δ ≤ |-v a.1-(-v b.1)|
    rw [neg_sub_neg,abs_sub_comm]
    exact H'
  have hFilter (z:Plane)(x y:ℝ):
      ((L z).filter (fun l=>slope l∈Icc x y)).card=
        ((projectionBadPairs Pairs μ E v S r B z).filter (fun i=>-v i∈Icc x y)).card:=by
    have H:(L z).filter (fun l=>slope l∈Icc x y)=
      ((projectionBadPairs Pairs μ E v S r B z).filter (fun i=>-v i∈Icc x y)).image (fun i=>(i,projectionLabel (v i) S r z)):=by
      ext l
      simp only [L,projectionPointLabels,Finset.mem_filter,Finset.mem_image,slope]
      aesop
    rw [H,Finset.card_image_of_injective _ (fun i j H=>congrArg Prod.fst H)]
  have hPer:∀Q,cInc*δ^(2*η-d/2)*Bcount^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real (PQ Q))/C ≤ F*((BankQ Q).card:ℝ):=by
    intro Q
    exact actual_incidence_tile μ (gridOrigin (0,0) W Q) hW hδ hC hu hBcount hF (PQ Q)
      (hP.inter (gridSquare_measurable _ _ _)) inter_subset_right (hGrowth Q) hInc slope intercept L (BankQ Q)
      (hListQ Q) (hLineQ Q) (fun z hz=>hLabelSep z hz.1)
      (fun z hz x y hx hy=>by rw [hFilter];exact hCount z hz.1 x y hx hy)
      (fun z hz x y hx hy=>by rw [hFilter,projectionPointLabels_card];exact hEnds z hz.1 x y hx hy)
  have hPCover:P=⋃Q∈Qs,PQ Q:=by
    ext z
    constructor
    · intro hz
      let Q:=gridKey (0,0) W z
      have hq:z∈gridSquare (0,0) W Q:=mem_gridSquareAt _ hW _
      have hLne:(L z).Nonempty:=by
        apply Finset.card_pos.mp
        have H:=hCountLow z hz
        rw [←projectionPointLabels_card] at H
        exact_mod_cast hu.trans_le H
      obtain ⟨l,hl⟩:=hLne
      have hh:=hListQ Q z ⟨hz,hq⟩
      have hlB:=Finset.mem_filter.mp (hh.1 hl)
      have hQB:Q∈Qs:=Finset.mem_image.mpr ⟨l,hlB.1,hlB.2⟩
      exact Set.mem_iUnion₂.mpr ⟨Q,hQB,hz,hq⟩
    · intro hz
      obtain ⟨Q,hQ,hz'⟩:=Set.mem_iUnion₂.mp hz
      exact hz'.1
  have hDisj:(↑Qs:Set GridIndex).PairwiseDisjoint PQ:=by
    intro Q hQ R' hR' hne
    exact (gridSquare_disjoint (0,0) hW hne).mono inter_subset_right inter_subset_right
  have hMass:∑Q∈Qs,μ.real (PQ Q)=μ.real P:=by
    rw [←measureReal_biUnion_finset hDisj (fun Q _=>hP.inter (gridSquare_measurable _ _ _)),←hPCover]
  have hCards:∑Q∈Qs,((BankQ Q).card:ℝ)=(Bank.card:ℝ):=by
    norm_cast
    have H:∑Q∈Qs,(BankQ Q).card=Bank.card:=(Finset.card_eq_sum_card_fiberwise (s:=Bank) (t:=Qs) (f:=fun l:α×ProjectionLabel=>l.2.1) (fun l hl=>Finset.mem_image_of_mem _ hl)).symm
    exact H
  -- Move the common positive factors outside the two actual sums.
  have he:cInc*δ^(2*η-d/2)*Bcount^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P)/C ≤ F*(Bank.card:ℝ):=by
    calc
      _=∑Q∈Qs,cInc*δ^(2*η-d/2)*Bcount^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real (PQ Q))/C:=by
        rw [←hMass,Finset.mul_sum,Finset.sum_div]
      _ ≤ ∑Q∈Qs,F*((BankQ Q).card:ℝ):=Finset.sum_le_sum (fun Q _=>hPer Q)
      _=_:=by rw [←Finset.mul_sum,hCards]
  have hBudget:=projectionBadBank_mass_budget Pairs μ E v hS hr hR hB hV m hm hBound
  have hStep: B*(cInc*δ^(2*η-d/2)*Bcount^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P)/C) ≤ 
      F*(B*(Bank.card:ℝ)):=by
    simpa [mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_left he hB
  have hFinal:=hStep.trans (mul_le_mul_of_nonneg_left hBudget (by linarith))
  convert hFinal using 1 <;> ring

end R532.CFJLZSelection
