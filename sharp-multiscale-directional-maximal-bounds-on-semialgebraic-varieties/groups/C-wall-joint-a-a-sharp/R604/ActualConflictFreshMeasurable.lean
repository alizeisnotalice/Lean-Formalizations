module
public import R604.ActualConflictFreshCount

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem conflictAdjacent_measurable {X α:Type*}[MeasurableSpace X][Fintype α][DecidableEq α]
    (A:X→Finset α)(r:X→α→ℕ)(hA:∀a,Measurable (fun x=>a∈A x))
    (hr:∀a b,Measurable (fun x=>r x a<r x b))(p:α×α):
    Measurable (fun x=>p∈adjacentPairs (A x) (r x)):=by
  rcases p with ⟨a,b⟩
  have H:(fun x=>(a,b)∈adjacentPairs (A x) (r x))=
      (fun x=>a∈A x∧b∈A x∧r x a<r x b∧∀c:α,c∈A x→¬(r x a<r x c∧r x c<r x b)):=by
    funext x;exact propext adjacentPairs_mem
  rw [H]
  exact (hA a).and ((hA b).and ((hr a b).and (Measurable.forall (fun c=>(hA c).imp (((hr a c).and (hr c b)).not)))))

theorem conflictSegment_measurable {X α:Type*}[MeasurableSpace X][Fintype α][DecidableEq α]
    (L:ℕ)(A:X→ℕ→Finset α)(r:X→ℕ→α→ℕ)
    (hA:∀j a,Measurable (fun x=>a∈A x j))
    (hr:∀j a b,Measurable (fun x=>r x j a<r x j b))
    (S:AdjacentSegment α):
    Measurable (fun x=>IsAdjacentSegment L (A x) (r x) S):=by
  let Pr:=fun j x=>S.edge∈adjacentPairs (A x j) (r x j)
  have hPr:∀j,Measurable (Pr j):=fun j=>conflictAdjacent_measurable _ _ (hA j) (hr j) S.edge
  change Measurable (fun x=>S.l≤S.u∧S.u≤L∧(∀j∈Finset.Icc S.l S.u,Pr j x)∧
        (S.l>0→¬Pr (S.l-1) x)∧(S.u<L→¬Pr (S.u+1) x))
  exact measurable_const.and (measurable_const.and
    ((Measurable.forall (fun j:ℕ=>measurable_const.imp (hPr j))).and
      ((measurable_const.imp (hPr (S.l-1)).not).and (measurable_const.imp (hPr (S.u+1)).not))))

theorem conflictSegmentRoster_card_measurable {X α:Type*}[MeasurableSpace X][Fintype α][DecidableEq α]
    (L:ℕ)(U:Finset α)(A:X→ℕ→Finset α)(r:X→ℕ→α→ℕ)
    (hA:∀j a,Measurable (fun x=>a∈A x j))
    (hr:∀j a b,Measurable (fun x=>r x j a<r x j b)):
    Measurable (fun x=>(adjacentSegmentRoster L U (A x) (r x)).card: X→ℕ):=by
  let R:=(((Finset.range (L+1)).product (Finset.range (L+1))).product (U.product U)).image
    (fun p=>AdjacentSegment.mk p.1.1 p.1.2 p.2)
  have hEq:∀x:X,(adjacentSegmentRoster L U (A x) (r x)).card=
      ∑S∈R,if IsAdjacentSegment L (A x) (r x) S then 1 else 0:=by
    intro x
    unfold adjacentSegmentRoster
    rw [←Finset.sum_filter,Finset.sum_const]
    simp only [nsmul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext S
    simp only [Finset.mem_filter,R]
  simp_rw [hEq]
  apply Finset.measurable_sum
  intro S hS
  exact measurable_const.piecewise (conflictSegment_measurable L A r hA hr S).setOf measurable_const

theorem clippedMarks_measurable {X α:Type*}[MeasurableSpace X][Fintype α][DecidableEq α]
    (A:X→Finset α)(r:X→α→ℕ)(F:Finset α)(a b:α)
    (hA:∀c,Measurable (fun x=>c∈A x))(hr:∀c d,Measurable (fun x=>r x c<r x d))(c:α):
    Measurable (fun x=>c∈clippedMarks (A x) (r x) F a b):=by
  have H:(fun x=>c∈clippedMarks (A x) (r x) F a b)=
    (fun x=>c=a∨c=b∨(c∈A x∧c∈F∧r x a<r x c∧r x c<r x b)):=by
      funext x;simp [clippedMarks,and_assoc]
  rw [H]
  exact measurable_const.or (measurable_const.or ((hA c).and (measurable_const.and ((hr a c).and (hr c b)))))

theorem fullMarkSample_measurable {β Ω:Type*}[MeasurableSpace Ω]{r:ℕ}:
    Measurable (fun p:(β→Ω)×(Fin r→Ω)=>fullMarkSample p.1 p.2):=by
  apply Measurable.of_eval
  rintro (i|j)
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem FiniteMarkFamily.newSegmentCount_measurable {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{r B L:ℕ}(D:FiniteMarkFamily Ω κ B)
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
    (c:MarkSegmentName β L B):Measurable (fun p:(β→Ω)×(Fin r→Ω)=>D.newSegmentCount p.1 p.2 c):=by
  let A:=fun p:(β→Ω)×(Fin r→Ω)=>fun j=>D.samplePresent (Finset.univ:Finset (β⊕Fin r))
      (fun i=>fullMarkSample p.1 p.2 i.val) (c.1.val+j)
  let q:=fun p:(β→Ω)×(Fin r→Ω)=>fun j=>markRank (D.sampleKey (Finset.univ:Finset (β⊕Fin r))
      (fun i=>fullMarkSample p.1 p.2 i.val) (c.1.val+j))
  have hf:Measurable (fun p:(β→Ω)×(Fin r→Ω)=>fun i:(Finset.univ:Finset (β⊕Fin r))=>fullMarkSample p.1 p.2 i.val):=
    Measurable.of_eval (fun i=>(measurable_pi_apply i.val).comp fullMarkSample_measurable)
  have hA:∀j a,Measurable (fun p:(β→Ω)×(Fin r→Ω)=>a∈A p j):=
    fun j a=>(D.samplePresent_measurable hEx Finset.univ (c.1.val+j) a).comp hf
  have hq:∀j a b,Measurable (fun p:(β→Ω)×(Fin r→Ω)=>q p j a<q p j b):=
    fun j a b=>(markRank_comparison_measurable _ (D.sampleKey_measurable hKey Finset.univ (c.1.val+j)) hLt hEq a b).comp hf
  exact conflictSegmentRoster_card_measurable _ Finset.univ
    (fun p j=>clippedMarks (A p j) (q p j) (allFreshMarks β r B) (oldMarkLift c.2.2.1) (oldMarkLift c.2.2.2)) q
    (fun j a=>clippedMarks_measurable _ _ _ _ _ (hA j) (hq j) a) hq

end
end R604
