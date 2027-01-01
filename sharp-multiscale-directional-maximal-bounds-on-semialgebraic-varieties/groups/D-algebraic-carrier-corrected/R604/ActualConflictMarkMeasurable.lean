module
public import R604.ActualConflictMarkModel

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem markInput_measurable {β Ω:Type*}[DecidableEq β][MeasurableSpace Ω] (d:Ω)(H:Finset β)(i:β):
    Measurable (fun x:H→Ω=>markInput d H x i):=by
  unfold markInput
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem FiniteMarkFamily.sampleKey_measurable {β Ω κ:Type*}[DecidableEq β][MeasurableSpace Ω][MeasurableSpace κ]
    {B:ℕ}(D:FiniteMarkFamily Ω κ B)(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (H:Finset β)(j:ℕ)(a:MarkName β B):Measurable (fun x:H→Ω=>D.sampleKey H x j a):=by
  cases a with
  | inl s=>exact measurable_const
  | inr p=>exact (hKey j p.2).comp (markInput_measurable D.default H p.1)

theorem FiniteMarkFamily.samplePresent_measurable {β Ω κ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    {B:ℕ}(D:FiniteMarkFamily Ω κ B)(hEx:∀j m,Measurable (fun z=>D.existsAt z j m))
    (H:Finset β)(j:ℕ)(a:MarkName β B):Measurable (fun x:H→Ω=>a∈D.samplePresent H x j):=by
  cases a with
  | inl s=>
    have H':(fun x:H→Ω=>(Sum.inl s:MarkName β B)∈D.samplePresent H x j)=(fun _=>True):=by funext x;simp [FiniteMarkFamily.samplePresent]
    rw [H']; exact measurable_const
  | inr p=>
    rcases p with ⟨i,m⟩
    have H':(fun x:H→Ω=>(Sum.inr (i,m):MarkName β B)∈D.samplePresent H x j)=(fun x=>i∈H∧D.existsAt (markInput D.default H x i) j m):=by funext x;simp [FiniteMarkFamily.samplePresent]
    rw [H']
    exact measurable_const.and ((hEx j m).comp (markInput_measurable D.default H i))

theorem markRank_comparison_measurable {X α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    [MeasurableSpace X][MeasurableSpace κ](key:X→α→κ)(hKey:∀a,Measurable (fun x=>key x a))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})(a b:α):
    Measurable (fun x=>markRank (key x) a<markRank (key x) b):=by
  have H:(fun x=>markRank (key x) a<markRank (key x) b)=
      (fun x=>key x a<key x b∨(key x a=key x b∧Fintype.equivFin α a<Fintype.equivFin α b)):=by
    funext x
    apply propext
    rw [markRank_lt_iff,markOrderKey,markOrderKey,Prod.Lex.toLex_lt_toLex]
  rw [H]
  exact (hLt.preimage ((hKey a).prodMk (hKey b))).mem.or
    ((hEq.preimage ((hKey a).prodMk (hKey b))).mem.and measurable_const)

theorem FiniteMarkFamily.adjacent_measurable {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{B:ℕ}(D:FiniteMarkFamily Ω κ B)
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
    (H:Finset β)(j:ℕ)(p:MarkName β B×MarkName β B):
    Measurable (fun x:H→Ω=>p∈adjacentPairs (D.samplePresent H x j) (markRank (D.sampleKey H x j))):=by
  rcases p with ⟨a,b⟩
  let A:=fun x:H→Ω=>D.samplePresent H x j
  let r:=fun x:H→Ω=>markRank (D.sampleKey H x j)
  have hA:∀a,Measurable (fun x:H→Ω=>a∈A x):=D.samplePresent_measurable hEx H j
  have hr:∀a b,Measurable (fun x:H→Ω=>r x a<r x b):=
    markRank_comparison_measurable _ (D.sampleKey_measurable hKey H j) hLt hEq
  have H':(fun x:H→Ω=>(a,b)∈adjacentPairs (A x) (r x))=
    (fun x:H→Ω=>a∈A x∧b∈A x∧r x a<r x b∧∀c:MarkName β B,c∈A x→¬(r x a<r x c∧r x c<r x b)):=by
      funext x
      exact propext adjacentPairs_mem
  change Measurable (fun x:H→Ω=>(a,b)∈adjacentPairs (A x) (r x))
  rw [H']
  exact (hA a).and ((hA b).and ((hr a b).and (Measurable.forall (fun c=>(hA c).imp (((hr a c).and (hr c b)).not)))))

theorem FiniteMarkFamily.segmentFamily_measurable {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{B L:ℕ}(D:FiniteMarkFamily Ω κ B)
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
    (H:Finset β)(c:MarkSegmentName β L B):
    MeasurableSet {x:H→Ω|c∈D.segmentFamily H x}:=by
  let S:=markSegmentDecode c
  let Pr:=fun j (x:H→Ω)=>S.edge∈adjacentPairs (D.samplePresent H x j) (markRank (D.sampleKey H x j))
  have hPr:∀j,Measurable (Pr j):=fun j=>D.adjacent_measurable hEx hKey hLt hEq H j S.edge
  have hEq':(fun x:H→Ω=>c∈D.segmentFamily H x)=
    (fun x:H→Ω=>S.l≤S.u∧S.u≤L∧(∀j∈Finset.Icc S.l S.u,Pr j x)∧
        (S.l>0→¬Pr (S.l-1) x)∧(S.u<L→¬Pr (S.u+1) x)):=by funext x;simp [FiniteMarkFamily.segmentFamily,IsAdjacentSegment,S,Pr]
  apply Measurable.setOf
  rw [hEq']
  exact measurable_const.and (measurable_const.and
    ((Measurable.forall (fun j:ℕ=>measurable_const.imp (hPr j))).and
      ((measurable_const.imp (hPr (S.l-1)).not).and (measurable_const.imp (hPr (S.u+1)).not))))

theorem FiniteMarkFamily.conflictSet_measurable {β Ω κ:Type*}[DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{B L:ℕ}(D:FiniteMarkFamily Ω κ B)
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(H:Finset β)(c:MarkSegmentName β L B):
    MeasurableSet {p:(H→Ω)×Ω|p.2∈D.conflictSet H p.1 c}:=by
  apply Measurable.setOf
  apply Measurable.exists
  intro j
  apply measurable_const.and
  apply Measurable.exists
  intro m
  exact ((hEx j m).comp measurable_snd).and
    ((hLt.preimage (((D.sampleKey_measurable hKey H j c.2.2.1).comp measurable_fst).prodMk
        ((hKey j m).comp measurable_snd))).mem.and
      (hLt.preimage (((hKey j m).comp measurable_snd).prodMk
        ((D.sampleKey_measurable hKey H j c.2.2.2).comp measurable_fst))).mem)

end
end R604
