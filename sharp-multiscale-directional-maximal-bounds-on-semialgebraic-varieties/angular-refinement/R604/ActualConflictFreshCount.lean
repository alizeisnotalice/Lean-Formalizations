module
public import R604.ActualConflictFreshGeometry

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem conflict_filter_shift_le {L l u:ℕ}(hu:u≤L)(hlu:l≤u)(Q:ℕ→Prop):
    ((Finset.range (u-l)).filter (fun j=>Q (l+j))).card≤((Finset.range L).filter Q).card:=by
  apply Finset.card_le_card_of_injOn (fun j=>l+j)
  · intro j hj
    obtain ⟨hJ,hQ⟩:=Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change l+j<L;have h:=Finset.mem_range.mp hJ;omega),hQ⟩
  · intro i _ j _ h
    change l+i=l+j at h
    omega

def FiniteMarkFamily.newSegmentRoster {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{r B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(c:MarkSegmentName β L B):Finset (AdjacentSegment (MarkName (β⊕Fin r) B)):=
  let A:=fun j=>D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) (c.1.val+j)
  let q:=fun j=>markRank (D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) (c.1.val+j))
  adjacentSegmentRoster (c.2.1.val-c.1.val) Finset.univ
    (fun j=>clippedMarks (A j) (q j) (allFreshMarks β r B) (oldMarkLift c.2.2.1) (oldMarkLift c.2.2.2)) q

def FiniteMarkFamily.newSegmentCount {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{r B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(c:MarkSegmentName β L B):ℕ:=
  (D.newSegmentRoster x y c).card

/-- Actual number of newly adjacent strings inside one old segment,
after adding new independent objects. All fresh marks are included
in its definition; the bound uses the genuinely conflicting subset
of objects, via the actual clipped-set equality. -/
theorem FiniteMarkFamily.newSegmentCount_bound {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    {r B L P:ℕ}(D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(c:MarkSegmentName β L B)
    (hc:c∈D.segmentFamily Finset.univ (fun i=>x i))
    (hBud:D.ChangeBudget (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) L P)
    (hNoTie:∀j∈Finset.Icc c.1.val c.2.1.val,∀i:Fin r,∀m:Fin B,
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.1∧
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.2):
    D.newSegmentCount x y c≤conflictSegmentCountBound B (3*P)
      (conflictCount (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c) y):=by
  let l:=c.1.val
  let u:=c.2.1.val
  let A₀:=fun j=>D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j
  let q₀:=fun j=>markRank (D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j)
  let A:=fun j=>A₀ (l+j)
  let q:=fun j=>q₀ (l+j)
  let a:=oldMarkLift (r:=r) c.2.2.1
  let b:=oldMarkLift (r:=r) c.2.2.2
  let S:=D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c
  let F:=conflictFreshMarks (β:=β) B S y
  let U:=markRoster B (Finset.univ:Finset (β⊕Fin r))
  have hU:U=Finset.univ:=by ext p;cases p <;> simp [U,markRoster]
  have hS:IsAdjacentSegment L (D.samplePresent Finset.univ (fun i=>x i))
    (fun j=>markRank (D.sampleKey Finset.univ (fun i=>x i) j)) (markSegmentDecode c):=(Finset.mem_filter.mp hc).2
  have hlu:l≤u:=hS.1
  have hu:u≤L:=hS.2.1
  have hj:∀j≤u-l,l+j∈Finset.Icc l u:=fun j h=>Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hEnds:∀j≤u-l,a∈A j∧b∈A j:=by
    intro j hJ
    have H:=hS.2.2.1 (l+j) (hj j hJ)
    rcases he:c.2.2 with ⟨v,w⟩
    have he':(markSegmentDecode c).edge=(v,w):=he
    rw [he'] at H
    exact ⟨by simpa [a,A,A₀,he] using (D.old_lift_present x y (l+j) v).mpr (adjacentPairs_mem.mp H).1,
      by simpa [b,A,A₀,he] using (D.old_lift_present x y (l+j) w).mpr (adjacentPairs_mem.mp H).2.1⟩
  have hD:∀p∈U,((Finset.range (u-l)).filter (fun j=>p∈A j\A (j+1))).card≤P:=by
    intro p hp
    have H:=conflict_filter_shift_le hu hlu (fun j=>p∈A₀ j\A₀ (j+1))
    exact (by simpa [A,Nat.add_assoc] using H : ((Finset.range (u-l)).filter (fun j=>p∈A j\A (j+1))).card≤((Finset.range L).filter (fun j=>p∈A₀ j\A₀ (j+1))).card).trans (hBud.1 p hp)
  have hI:∀p∈U,((Finset.range (u-l)).filter (fun j=>p∈A (j+1)\A j)).card≤P:=by
    intro p hp
    have H:=conflict_filter_shift_le hu hlu (fun j=>p∈A₀ (j+1)\A₀ j)
    exact (by simpa [A,Nat.add_assoc] using H : ((Finset.range (u-l)).filter (fun j=>p∈A (j+1)\A j)).card≤((Finset.range L).filter (fun j=>p∈A₀ (j+1)\A₀ j)).card).trans (hBud.2.1 p hp)
  have hV:∀p∈U.product U,((Finset.range (u-l)).filter (fun j=>p∈invertedPairs (A j) (A (j+1)) (q j) (q (j+1)))).card≤P:=by
    intro p hp
    have H:=conflict_filter_shift_le hu hlu (fun j=>p∈invertedPairs (A₀ j) (A₀ (j+1)) (q₀ j) (q₀ (j+1)))
    have hB:((Finset.range L).filter (fun j=>p∈invertedPairs (A₀ j) (A₀ (j+1)) (q₀ j) (q₀ (j+1)))).card≤P:=by
      convert hBud.2.2 p hp using 1 <;> try rfl
      congr 1
      ext j
      simp [A₀,q₀]
    apply (le_trans ?_ hB)
    simpa [A,q,Nat.add_assoc] using H
  have hEq:∀j≤u-l,clippedMarks (A j) (q j) (allFreshMarks β r B) a b=clippedMarks (A j) (q j) F a b:=by
    intro j hj'
    exact D.fresh_clipped_eq x y c hNoTie (l+j) (hj j hj')
  let C:=D.newSegmentRoster x y c
  have hC:∀Z∈C,IsAdjacentSegment (u-l) (fun j=>clippedMarks (A j) (q j) F a b) q Z:=by
    intro Z hZ
    have HO:IsAdjacentSegment (u-l) (fun j=>clippedMarks (A j) (q j) (allFreshMarks β r B) a b) q Z:=
      (adjacentSegmentRoster_mem (fun j _=>Finset.subset_univ _) Z).mp hZ
    refine ⟨HO.1,HO.2.1,?_ ,?_ ,?_⟩
    · intro j hj'
      dsimp only
      rw [←hEq j ((Finset.mem_Icc.mp hj').2.trans HO.2.1)]
      exact HO.2.2.1 j hj'
    · intro h
      dsimp only
      rw [←hEq (Z.l-1) ((Nat.sub_le _ _).trans (HO.1.trans HO.2.1))]
      exact HO.2.2.2.1 h
    · intro h
      dsimp only
      rw [←hEq (Z.u+1) (Nat.succ_le_of_lt h)]
      exact HO.2.2.2.2 h
  have HR:=actual_conflict_clipped_count (A:=A) (r:=q) U F a b P (by rw [hU];exact Finset.subset_univ _)
    (fun j hj=>(hEnds j hj).1) (fun j hj=>(hEnds j hj).2) (by rw [hU];exact fun _ _=>Finset.subset_univ _)
    (fun j _=>(markRank_injective _).injOn) hD hI (by
      intro p hp
      convert hV p hp using 1
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter]) C hC
  simpa [C,FiniteMarkFamily.newSegmentCount,conflictSegmentCountBound,F,conflictFreshMarks_card] using HR

end
end R604
