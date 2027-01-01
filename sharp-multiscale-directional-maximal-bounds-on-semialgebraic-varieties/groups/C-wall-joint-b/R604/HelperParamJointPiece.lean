module
public import R604.HelperParamJointRoster

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

abbrev ParamJointPieceIndex {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (T:ParamJointTree m n s D S V R)(L:ParamJointRoster T):Type:=
  (↥L.roots × ↥L.roots) × ((i:Fin s)→Fin (T.leaves i).length)

def paramPieceLeaf {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    {T:ParamJointTree m n s D S V R}{L:ParamJointRoster T}(q:ParamJointPieceIndex T L)(i:Fin s):
    ParamChainTerminal m n (paramJointTreeDegree m n s D):=(T.leaves i).get (q.2 i)

def paramJointPieceLabels {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    {T:ParamJointTree m n s D S V R}{L:ParamJointRoster T}(E:Finset (Ambient (m+1)))(q:ParamJointPieceIndex T L):Finset (Ambient (m+1)):=
  E.filter (fun z=>z∉T.cut.expr.denotation∧∃a c,
    q.1.1.val.holds (cadTuplePoint (paramLabelBase z) ![a])∧
    q.1.2.val.holds (cadTuplePoint (paramLabelBase z) ![c])∧paramLabelLast z∈Ioo a c∧
    ∀i,Ioo a c⊆paramFiber (paramPieceLeaf q i).P.S (paramLabelBase z))

def paramFinalPieceCount (m n s D:ℕ):ℕ:=1+paramJointRootBudget m n s D*paramJointRootBudget m n s D*(paramInitialTreeLeafCount n)^s

def paramFinalPreparedDegree (m n s D:ℕ):ℕ:=paramPreparedBudget m n (paramJointTreeDegree m n s D) (paramJointRootBudget m n s D)

def paramFinalPieceDegree (m n s D:ℕ):ℕ:=D+paramJointTreeWidth m n s D+1+paramFinalPreparedDegree m n s D

theorem paramJointPieceIndex_card {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (T:ParamJointTree m n s D S V R)(L:ParamJointRoster T):
    Fintype.card (ParamJointPieceIndex T L)≤paramJointRootBudget m n s D*paramJointRootBudget m n s D*(paramInitialTreeLeafCount n)^s:=by
  have hI:Fintype.card ((i:Fin s)→Fin (T.leaves i).length)≤(paramInitialTreeLeafCount n)^s:=by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc
      _≤∏_:Fin s,paramInitialTreeLeafCount n:=Finset.prod_le_prod' fun i _=>T.length_le i
      _=_:=by simp
  simp only [ParamJointPieceIndex,Fintype.card_prod,Fintype.card_coe]
  exact Nat.mul_le_mul (Nat.mul_le_mul L.count_le L.count_le) hI

theorem paramJointPieceLabels_cover {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (T:ParamJointTree m n s D S V R)(L:ParamJointRoster T)(E:Finset (Ambient (m+1)))
    (hES:∀z∈E,z∈S)(hER:∀z∈E,paramLabelLast z∈Ioo (-R) R)(z:Ambient (m+1))(hz:z∈E)
    (hNo:z∉T.cut.expr.denotation):
    ∃q:ParamJointPieceIndex T L,z∈paramJointPieceLabels E q:=by
  obtain ⟨A,hA,B,hB,a,c,ha,hc,ht,hLeaf⟩:=paramJointRoster_interval T L z (hES z hz) (hER z hz) hNo
  have H:∀i:Fin s,∃j:Fin (T.leaves i).length,Ioo a c⊆paramFiber ((T.leaves i).get j).P.S (paramLabelBase z):=by
    intro i
    obtain ⟨U,hU,hI⟩:=hLeaf i
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hU
    exact ⟨j,hj ▸ hI⟩
  choose j hj using H
  let q:ParamJointPieceIndex T L:=((⟨A,hA⟩,⟨B,hB⟩),j)
  exact ⟨q,Finset.mem_filter.mpr ⟨hz,hNo,a,c,ha,hc,ht,hj⟩⟩

theorem paramJointTreeWeight_ge_one (m n s D:ℕ):1≤paramJointTreeWeight m n s D:=by
  unfold paramJointTreeWeight paramInitialTreeWeight
  exact le_max_left _ _

theorem actual_param_joint_piece_prepared {m n s D:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}{R:ℝ}
    (hn:0<n)(T:ParamJointTree m n s D S V R)(L:ParamJointRoster T)
    (E:Finset (Ambient (m+1)))(q:ParamJointPieceIndex T L):
    ∃P:SamplingPreparedCell m n s (paramFinalPreparedDegree m n s D) (↥(paramJointPieceLabels E q)),
      P.K=paramJointTreeWeight m n s D∧
      ∃b:(↥(paramJointPieceLabels E q))→Fin s→ℝ,∀z i,V z.val i=b z i • P.original z i:=by
  let J:=paramJointPieceLabels E q
  have H:∀z:↥J,∃a c,
      q.1.1.val.holds (cadTuplePoint (paramLabelBase z.val) ![a])∧
      q.1.2.val.holds (cadTuplePoint (paramLabelBase z.val) ![c])∧paramLabelLast z.val∈Ioo a c∧
      ∀i,Ioo a c⊆paramFiber (paramPieceLeaf q i).P.S (paramLabelBase z.val):=
    fun z=>(Finset.mem_filter.mp z.property).2.2
  choose a c ha hc ht hI using H
  have hac:∀z,a z<c z:=fun z=>(ht z).1.trans (ht z).2
  have hmem:∀i,paramPieceLeaf q i∈T.leaves i:=fun i=>List.get_mem _ _
  have hK:∀i,(paramPieceLeaf q i).P.K≤paramJointTreeWeight m n s D:=fun i=>T.weight_le i _ (hmem i)
  obtain ⟨P,hPK,hP⟩:=actual_param_prepared_cell hn (paramPieceLeaf q) q.1.1.val q.1.2.val
    (L.graph _ q.1.1.property) (L.graph _ q.1.2.property) (L.size_le _ q.1.1.property) (L.degree_le _ q.1.1.property)
    (L.size_le _ q.1.2.property) (L.degree_le _ q.1.2.property) (fun z:↥J=>paramLabelBase z.val)
    a c (fun z:↥J=>paramLabelLast z.val) hac ht ha hc hI _ (paramJointTreeWeight_ge_one m n s D) hK
  refine ⟨P,hPK,?_⟩
  have hScale:∀z:↥J,∀i:Fin s,∃b:ℝ,V z.val i=b • P.original z i:=by
    intro z i
    obtain ⟨b,hb⟩:=T.scale i (paramPieceLeaf q i) (hmem i) (paramLabelBase z.val) (paramLabelLast z.val) (hI z i (ht z))
    rw [paramLabelTuple,←hP z i] at hb
    exact ⟨b,hb⟩
  choose b hb using hScale
  exact ⟨b,hb⟩

end
end R604
