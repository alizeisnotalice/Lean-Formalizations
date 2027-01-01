module
public import R604.HelperParamPivotQueries

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def paramPivotCutWidth (m n D:ℕ):ℕ:=
  let B:=cadUniformLogCutFormulaBudget m D
  paramPivotQueryWidth m n D+(1+Fintype.card (Fin n)*(B+1)+B)+1

def paramPivotCutCount (m n D:ℕ):ℕ:=
  paramPivotQueryCount m n D+Fintype.card (Fin n)*cadUniformLogCutCardBudget m D

structure ParamPivotData (m n D:ℕ)(S:Set (Ambient (m+1)))(f:Fin n→Ambient (m+1)→ℝ) where
  A:Fin n→SAExpr (m+2)
  hAS:∀i,(A i).size≤D
  hAD:∀i,(A i).degree≤D
  hA:∀i,ParamScalarFormula S (f i) (A i)
  Q:ParamPivotQueries m n D S f

def ParamPivotData.cut {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f):ParamCut m (paramPivotCutWidth m n D) (paramPivotCutCount m n D):=by
  have C:=ParamCut.family (fun i=>ParamCut.log (P.A i) (P.hAS i) (P.hAD i))
  exact P.Q.cut.union C

-- Every chosen formula's actual sign/order cut is included.
theorem ParamPivotData.query_contains {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:ParamPivotIndex n)(y:Ambient m):
    cadUniformBooleanCut (P.Q.expr i) y⊆P.cut.cuts y:=by
  intro t ht
  unfold ParamPivotData.cut
  dsimp only [ParamCut.union]
  exact Finset.mem_union_left _ (P.Q.cut_contains i y ht)

theorem ParamPivotData.log_contains {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(y:Ambient m):
    cadUniformLogCut (P.A i) (P.hAS i) (P.hAD i) y⊆P.cut.cuts y:=by
  intro t ht
  unfold ParamPivotData.cut
  dsimp only [ParamCut.union,ParamCut.family,ParamCut.log]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩)

theorem ParamPivotData.query_const {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:ParamPivotIndex n)(y:Ambient m){I:Set ℝ}(hI:OrdConnected I)
    (hNo:∀t∈I,t∉P.cut.cuts y){u v:ℝ}(hu:u∈I)(hv:v∈I):
    (P.Q.expr i).holds (cadTuplePoint y ![u])↔(P.Q.expr i).holds (cadTuplePoint y ![v]):=by
  simp_rw [paramTuple_one]
  exact cadUniformBooleanCut_constancy _ _ hI (fun t ht h=>hNo t ht (P.query_contains i y h)) hu hv

theorem ParamPivotData.domain_const {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m){I:Set ℝ}(hI:OrdConnected I)
    (hNo:∀t∈I,t∉P.cut.cuts y){u v:ℝ}(hu:u∈I)(hv:v∈I):
    u∈paramFiber S y↔v∈paramFiber S y:=by
  have H:=P.query_const (.inl ()) y hI hNo hu hv
  simpa only [P.Q.domain,paramFiber,mem_setOf_eq] using H

theorem ParamPivotData.prepared {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m){a c:ℝ}(hac:a<c)(hS:Ioo a c⊆paramFiber S y)
    (hNo:∀t∈Ioo a c,t∉P.cut.cuts y)(i:Fin n):
    ScalarLogderPrepared (paramFiberFun (f i) y) (Ioo a c) (markerDistance a c) (D+1):=
  ParamCut.log_prepared (P.A i) (P.hAS i) (P.hAD i) (P.hA i) y hac hS
    (fun t ht h=>hNo t ht (P.log_contains i y h))

theorem ParamPivotData.pivot_on_interval {m n D:ℕ}(hn:0<n){S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(y:Ambient m){a c:ℝ}(hac:a<c)
    (hS:Ioo a c⊆paramFiber S y)(hNo:∀t∈Ioo a c,t∉P.cut.cuts y):
    (∀t∈Ioo a c,∀i,f i (cadTuplePoint y ![t])=0)∨
      ∃i:Fin n,∃b:Bool,∀t∈Ioo a c,0<paramPivotSign b*f i (cadTuplePoint y ![t])∧
        ∀j,|f j (cadTuplePoint y ![t])|≤|f i (cadTuplePoint y ![t])|:=by
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
  by_cases hZero:∀i,f i (cadTuplePoint y ![t₀])=0
  · left
    intro t ht i
    rcases (P.prepared y hac hS hNo i).2 with H|⟨H,_⟩
    · exact H t ht
    · exact (H t₀ ht₀ (hZero i)).elim
  · right
    have hFin:(Finset.univ:Finset (Fin n)).Nonempty:=⟨⟨0,hn⟩,Finset.mem_univ _⟩
    obtain ⟨i,hi,hMax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n))
      (fun i=>|f i (cadTuplePoint y ![t₀])|) hFin
    have hNZ:f i (cadTuplePoint y ![t₀])≠0:=by
      intro hz
      apply hZero
      intro j
      have H:=hMax j (Finset.mem_univ j)
      rw [hz,abs_zero] at H
      exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
    let b:=decide (0<f i (cadTuplePoint y ![t₀]))
    have hPos:0<paramPivotSign b*f i (cadTuplePoint y ![t₀]):=by
      by_cases h:0<f i (cadTuplePoint y ![t₀])
      · simp [b,h,paramPivotSign]
      · have h':f i (cadTuplePoint y ![t₀])<0:=lt_of_le_of_ne (le_of_not_gt h) hNZ
        simp [b,h,paramPivotSign,h']
    refine ⟨i,b,fun t ht=>⟨?_,?_⟩⟩
    · have H:=P.query_const (.inr (.inl (i,b))) y ordConnected_Ioo hNo ht₀ ht
      rw [P.Q.signed,P.Q.signed] at H
      exact (H.mp ⟨hS ht₀,hPos⟩).2
    · intro j
      have H:=P.query_const (.inr (.inr (j,i))) y ordConnected_Ioo hNo ht₀ ht
      rw [P.Q.compare,P.Q.compare] at H
      exact (H.mp ⟨hS ht₀,hMax j (Finset.mem_univ j)⟩).2

end
end R604
