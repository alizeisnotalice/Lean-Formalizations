module
public import R604.HelperParamJointPiece
public import R604.ActualGroupPreparationInterface

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem paramGroupCarrier_widen {a n s D D' k:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient n}
    (h:GroupCarrier D k S V)(hD:D≤D'):GroupCarrier D' k S V:=by
  obtain ⟨A,hAS,hAD,hA⟩:=h.1
  obtain ⟨B,hBS,hBD,hB⟩:=h.2.1
  exact ⟨⟨A,hAS.trans hD,hAD.trans hD,hA⟩,⟨B,hBS.trans hD,hBD.trans hD,hB⟩,h.2.2⟩

theorem paramSamplingPreparedCell_rebudget_K {m n s D D':ℕ}{α:Type*}(P:SamplingPreparedCell m n s D α)
    (h:D≤D'):(P.rebudget h).K=P.K:=rfl

def ParamPreparedPiece (m n s E:ℕ)(K:ℝ)(J:Finset (Ambient (m+1)))(V:Ambient (m+1)→Fin s→Ambient n):Prop:=
  (∃S:Set (Ambient (m+1)),GroupCarrier E m S V∧∀z∈J,z∈S)∨
  (∃P:SamplingPreparedCell m n s E (↥J),P.K≤K∧
    ∃b:(↥J)→Fin s→ℝ,∀z i,V z.val i=b z i • P.original z i)

theorem actual_param_prepared_group_from_joint {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (hn:0<n)(h:GroupCarrier D (m+1) S V)(T:ParamJointTree m n s D S V R)(L:ParamJointRoster T)
    (E:Finset (Ambient (m+1)))(hES:∀z∈E,z∈S)(hER:∀z∈E,paramLabelLast z∈Ioo (-R) R):
    ∃F:Finset (Finset (Ambient (m+1))),F.card≤paramFinalPieceCount m n s D∧
      F.biUnion id=E∧∀J∈F,ParamPreparedPiece m n s (paramFinalPieceDegree m n s D)
        (paramJointTreeWeight m n s D) J V:=by
  let J₀:=E.filter (fun z=>z∈T.cut.expr.denotation)
  let F₁:Finset (Finset (Ambient (m+1))):=Finset.univ.image (paramJointPieceLabels E (T:=T) (L:=L))
  let F:=insert J₀ F₁
  refine ⟨F,?_,?_,?_⟩
  · have H:F₁.card≤Fintype.card (ParamJointPieceIndex T L):=Finset.card_image_le.trans_eq (Finset.card_univ)
    have HH:=H.trans (paramJointPieceIndex_card T L)
    exact (Finset.card_insert_le _ _).trans (by unfold paramFinalPieceCount;omega)
  · ext z
    constructor
    · intro hz
      obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
      rcases Finset.mem_insert.mp hJ with rfl|hJ
      · exact (Finset.mem_filter.mp hzJ).1
      · obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hJ
        exact (Finset.mem_filter.mp hzJ).1
    · intro hz
      by_cases hcut:z∈T.cut.expr.denotation
      · exact Finset.mem_biUnion.mpr ⟨J₀,Finset.mem_insert_self _ _,Finset.mem_filter.mpr ⟨hz,hcut⟩⟩
      · obtain ⟨q,hq⟩:=paramJointPieceLabels_cover T L E hES hER z hz hcut
        exact Finset.mem_biUnion.mpr ⟨paramJointPieceLabels E q,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩),hq⟩
  · intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl|hJ
    · left
      have h0:=actual_param_cut_carrier h T.cut
      have hBd:D+paramJointTreeWidth m n s D+1≤paramFinalPieceDegree m n s D:=by unfold paramFinalPieceDegree;omega
      refine ⟨S∩T.cut.expr.denotation,paramGroupCarrier_widen h0 hBd,?_⟩
      intro z hz
      exact ⟨hES z (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩
    · obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hJ
      right
      obtain ⟨P,hPK,b,hb⟩:=actual_param_joint_piece_prepared hn T L E q
      have hPd:paramFinalPreparedDegree m n s D≤paramFinalPieceDegree m n s D:=by unfold paramFinalPieceDegree;omega
      refine ⟨P.rebudget hPd,?_,b,?_⟩
      · rw [paramSamplingPreparedCell_rebudget_K]
        exact hPK.le
      · intro z i
        rw [SamplingPreparedCell.rebudget_original]
        exact hb z i

theorem actual_param_prepared_group {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}
    (hn:0<n)(h:GroupCarrier D (m+1) S V)(E:Finset (Ambient (m+1)))(hES:∀z∈E,z∈S):
    ∃F:Finset (Finset (Ambient (m+1))),F.card≤paramFinalPieceCount m n s D∧
      F.biUnion id=E∧∀J∈F,ParamPreparedPiece m n s (paramFinalPieceDegree m n s D)
        (paramJointTreeWeight m n s D) J V:=by
  let R:=paramLabelRadius E
  obtain ⟨T⟩:=actual_param_joint_tree hn h R
  obtain ⟨L⟩:=actual_param_joint_roster T
  exact actual_param_prepared_group_from_joint hn h T L E hES (paramLabelRadius_bound E)

theorem param_prepared_piece_rebudget {m n s E E':ℕ}{K K':ℝ}
    {J:Finset (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}
    (h:ParamPreparedPiece m n s E K J V)(hE:E≤E')(hK:K≤K'):
    ParamPreparedPiece m n s E' K' J V:=by
  rcases h with ⟨S,hS,hJ⟩|⟨P,hP,b,hb⟩
  · exact Or.inl ⟨S,paramGroupCarrier_widen hS hE,hJ⟩
  · right
    refine ⟨P.rebudget hE,?_,b,?_⟩
    · rw [paramSamplingPreparedCell_rebudget_K]
      exact hP.trans hK
    · intro z i
      rw [SamplingPreparedCell.rebudget_original]
      exact hb z i

theorem actual_group_preparation_from_poly_majorants (m n s:ℕ)(Q pCount pDegree:ℕ[X])
    (hCount:∀D,paramFinalPieceCount m (n+1) s D≤pCount.eval D)
    (hDegree:∀D,paramFinalPieceDegree m (n+1) s D≤pDegree.eval D)
    (hWeight:∀D,paramJointTreeWeight m (n+1) s D≤((Q.eval (pDegree.eval D):ℕ):ℝ)):
    GroupPreparationAvailable m n s Q pCount pDegree:=by
  intro D S V h E hES
  obtain ⟨F,hFC,hFE,hF⟩:=actual_param_prepared_group (n:=n+1) (by omega) h E hES
  exact ⟨F,hFC.trans (hCount D),hFE,fun J hJ=>param_prepared_piece_rebudget (hF J hJ) (hDegree D) (hWeight D)⟩

end
end R604
