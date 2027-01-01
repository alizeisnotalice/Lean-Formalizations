module
public import R604.ActualCurveChainStep
public import R604.ActualCurveFiniteCutCover

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def curveChainCoverBudget (n:ℕ):ℕ→ℕ→ℕ
  | 0,_=>1
  | k+1,D=>2*(curvePivotCutBudget n (curveDerivativeBudget D)+1)*(curveChainCoverBudget n k (curveChainStepBudget D)+1)

def CurveChainFinishedPiece {n:ℕ}{α:Type*}(E:Finset α)(t:α→ℝ)(X:ℝ→Ambient n)
    (a c:ℝ):Prop:=
  (∃u:ℝ,∀z∈E,t z=u)∨
  ∃a' c':ℝ,a'<c'∧Ioo a' c'⊆Ioo a c∧
    ∃Q:FiberChainData n a' c',Q.X 0=X∧∀z∈E,t z∈Ioo a' c'

theorem curve_chain_piece_widen {n:ℕ}{α:Type*}{E:Finset α}{t:α→ℝ}{X:ℝ→Ambient n}
    {a c a' c':ℝ}(hI:Ioo a' c'⊆Ioo a c)
    (H:CurveChainFinishedPiece E t X a' c'):CurveChainFinishedPiece E t X a c:=by
  rcases H with H|⟨l,r,hlr,hSub,Q,hX,hT⟩
  · exact Or.inl H
  · exact Or.inr ⟨l,r,hlr,hSub.trans hI,Q,hX,hT⟩

/-- A true finite-depth chain preparation for arbitrary observed
labels in an actual prefix. Its depth bound is proved by injecting
the distinguished unit pivots into the ambient coordinates. -/
theorem actual_curve_chain_finite_cover {n:ℕ}(hn:0<n)(k:ℕ):
    ∀{D:ℕ}{a c:ℝ}(P:CurveChainPrefix n a c)(G:CurvePrefixGraph P D)
      (hac:a<c)(hk:n≤P.b+k){α:Type*}(E:Finset α)(t:α→ℝ)(ht:∀z∈E,t z∈Ioo a c),
      ∃F:Finset (Finset α),F.card≤curveChainCoverBudget n k D∧
        F.biUnion id=E∧∀J∈F,CurveChainFinishedPiece J t (P.X 0) a c:=by
  induction k with
  | zero=>
    intro D a c P G hac hk α E t ht
    have H:=P.length_lt_dim hac
    omega
  | succ k ih=>
    intro D a c P G hac hk α E t ht
    obtain ⟨T,hTC,hT⟩:=actual_curve_chain_step hn P G
    let g:=fun z=>cutLabel T (t z)
    obtain ⟨hCount,hCover⟩:=actual_curve_finite_cut_cover E t T (Ioo a c) isOpen_Ioo ht
      (fun u v hu hv huv _ z hz=>⟨hu.1.trans_le hz.1,hz.2.trans_lt hv.2⟩)
    change (E.image g).card≤2*(T.card+1) at hCount
    have hEach:∀B∈E.image g,∃F:Finset (Finset α),
        F.card≤curveChainCoverBudget n k (curveChainStepBudget D)+1∧
        F.biUnion id=comparisonGroup g E B∧
        ∀J∈F,CurveChainFinishedPiece J t (P.X 0) a c:=by
      intro B hB
      let J:=comparisonGroup g E B
      rcases hCover B hB with hSame|⟨a',c',hac',hSub,hNo,hT'⟩
      · refine ⟨{J},by simp,by simp [J],?_⟩
        intro J' hJ'
        have hEq:J'=J:=Finset.mem_singleton.mp hJ'
        rw [hEq]
        exact Or.inl hSame
      · rcases hT a' c' hac' hSub hNo with hConst|⟨Q,hQb,hQOld,⟨QG⟩⟩
        · let P':=P.restrict hSub
          let Q:=P'.finish hConst
          refine ⟨{J},by simp,by simp [J],?_⟩
          intro J' hJ'
          have hEq:J'=J:=Finset.mem_singleton.mp hJ'
          rw [hEq]
          exact Or.inr ⟨a',c',hac',hSub,Q,rfl,hT'⟩
        · obtain ⟨F,hF,hFcov,hFJ⟩:=ih Q QG hac' (by omega) J t hT'
          refine ⟨F,hF.trans (Nat.le_succ _),hFcov,?_⟩
          intro K hK
          rw [←hQOld 0 (Nat.zero_le _)]
          exact curve_chain_piece_widen hSub (hFJ K hK)
    classical
    choose F hFCount hFcov hFJ using hEach
    let H:Finset (Finset α):=(E.image g).attach.biUnion (fun B=>F B.val B.property)
    refine ⟨H,?_,?_,?_⟩
    · calc
        _≤∑B:↥(E.image g), (F B.val B.property).card:=Finset.card_biUnion_le
        _≤∑_:↥(E.image g),(curveChainCoverBudget n k (curveChainStepBudget D)+1):=
          Finset.sum_le_sum fun B _=>hFCount B.val B.property
        _=(E.image g).card*(curveChainCoverBudget n k (curveChainStepBudget D)+1):=by simp
        _≤2*(curvePivotCutBudget n (curveDerivativeBudget D)+1)*(curveChainCoverBudget n k (curveChainStepBudget D)+1):=
          Nat.mul_le_mul_right _ (hCount.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hTC _)))
        _=_:=rfl
    · ext z
      constructor
      · intro hz
        obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
        obtain ⟨B,hB,hJF⟩:=Finset.mem_biUnion.mp hJ
        have hZ:z∈(F B.val B.property).biUnion id:=Finset.mem_biUnion.mpr ⟨J,hJF,hzJ⟩
        rw [hFcov B.val B.property] at hZ
        exact (Finset.mem_filter.mp hZ).1
      · intro hz
        have hB:g z∈E.image g:=Finset.mem_image.mpr ⟨z,hz,rfl⟩
        let B:(E.image g):=⟨g z,hB⟩
        have hZ:z∈(F B.val B.property).biUnion id:=by
          rw [hFcov B.val B.property]
          exact Finset.mem_filter.mpr ⟨hz,rfl⟩
        obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hZ
        exact Finset.mem_biUnion.mpr ⟨J,Finset.mem_biUnion.mpr ⟨B,Finset.mem_attach _ _,hJ⟩,hzJ⟩
    · intro J hJ
      obtain ⟨B,hB,hJF⟩:=Finset.mem_biUnion.mp hJ
      exact hFJ B.val B.property J hJF

end
end R604
