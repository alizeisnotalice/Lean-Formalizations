module
public import R604.HelperParamLeafVector
public import R604.ActualSamplingPreparedCell

@[expose] public section
namespace R604
open Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem paramEndpoint_unique {m:ℕ}(A:SAExpr (m+1))(h:lastCoordinateGraph A.denotation)(y:Ambient m)(a a':ℝ)
    (ha:A.holds (cadTuplePoint y ![a]))(ha':A.holds (cadTuplePoint y ![a'])):a=a':=by
  have H:=h _ ha _ ha' (fun i=>by
    change cadTuplePoint y ![a] (Fin.castAdd 1 i)=cadTuplePoint y ![a'] (Fin.castAdd 1 i)
    rw [cadTuplePoint_base,cadTuplePoint_base])
  have H':=congrArg (fun v:Ambient (m+1)=>v (Fin.natAdd m (0:Fin 1))) H
  rw [cadTuplePoint_suffix,cadTuplePoint_suffix] at H'; exact H'

def paramPreparedBudget (m n D E:ℕ):ℕ:=E+paramLeafVectorBudget n D (paramEndpointIntervalBudget m E)

theorem actual_param_prepared_cell {m n s D E:ℕ}{α:Type*}(hn:0<n)
    (T:Fin s→ParamChainTerminal m n D)(Aleft Aright:SAExpr (m+1))
    (hLeft:lastCoordinateGraph Aleft.denotation)(hRight:lastCoordinateGraph Aright.denotation)
    (hLS:Aleft.size≤E)(hLD:Aleft.degree≤E)(hRS:Aright.size≤E)(hRD:Aright.degree≤E)
    (y:α→Ambient m)(a c t:α→ℝ)
    (hac:∀z,a z<c z)(ht:∀z,t z∈Ioo (a z) (c z))
    (hLa:∀z,Aleft.holds (cadTuplePoint (y z) ![a z]))(hRc:∀z,Aright.holds (cadTuplePoint (y z) ![c z]))
    (hI:∀z i,Ioo (a z) (c z)⊆paramFiber (T i).P.S (y z))
    (K:ℝ)(hK:1≤K)(hTK:∀i,(T i).P.K≤K):
    ∃P:SamplingPreparedCell m n s (paramPreparedBudget m n D E) α,
      P.K=K∧∀z i,P.original z i=(T i).P.vector 0 (y z) (t z):=by
  obtain ⟨C,hCS,hCD,hCE⟩:=actual_param_endpoint_interval Aleft Aright hLS hLD hRS hRD
  let F:Fin s→Ambient m→Set ℝ:=fun i y=>paramFiber ((T i).P.S∩C.denotation) y
  have hF:∀z i,F i (y z)=Ioo (a z) (c z):=by
    intro z i
    ext u
    constructor
    · intro hu
      have hC: C.holds (cadTuplePoint (y z) ![u]):=hu.2
      obtain ⟨a',c',ha',hc',huA,huC⟩:=(hCE (y z) u).mp hC
      rw [paramEndpoint_unique Aleft hLeft (y z) a' (a z) ha' (hLa z)] at huA
      rw [paramEndpoint_unique Aright hRight (y z) c' (c z) hc' (hRc z)] at huC
      exact ⟨huA,huC⟩
    · intro hu
      exact ⟨hI z i hu,(hCE (y z) u).mpr ⟨a z,c z,hLa z,hRc z,hu.1,hu.2⟩⟩
  let L (z:α)(i:Fin s):= (T i).chain (y z) (hI z i)
  let P:SamplingPreparedCell m n s (paramPreparedBudget m n D E) α:={
    b:=fun i=>(T i).b
    V:=fun _=>univ
    S:=F
    X:=fun i j=>paramLeafVector (T i) j
    A:=fun i j=>paramLeafVectorExpr (T i) C j
    hAS:=fun i j=>(paramLeafVectorExpr_bound (T i) C hCS hCD j).1.trans (by unfold paramPreparedBudget;omega)
    hAD:=fun i j=>(paramLeafVectorExpr_bound (T i) C hCS hCD j).2.trans (by unfold paramPreparedBudget;omega)
    hA:=fun i j y t v=>by rw [paramLeafVectorExpr_exact hn];simp [F]
    y:=y
    hy:=fun _ _=>mem_univ _
    a:=a
    c:=c
    t:=t
    D:=L
    hac:=hac
    ht:=ht
    hb:=fun _ _=>rfl
    hDom:=hF
    hX:=by
      intro z i j hj u hu
      change j≤(T i).b at hj
      change (T i).P.vector (min j (T i).b) (y z) u=(T i).P.vector j (y z) u
      rw [min_eq_left hj]
    Aleft:=Aleft
    Aright:=Aright
    hLeft:=hLeft
    hRight:=hRight
    hLS:=hLS.trans (by unfold paramPreparedBudget;omega)
    hLD:=hLD.trans (by unfold paramPreparedBudget;omega)
    hRS:=hRS.trans (by unfold paramPreparedBudget;omega)
    hRD:=hRD.trans (by unfold paramPreparedBudget;omega)
    hLa:=fun z=>by rw [←paramTuple_one];exact hLa z
    hRc:=fun z=>by rw [←paramTuple_one];exact hRc z
    K:=K
    hK:=hK
    dw:=fun z i j u=>deriv (paramFiberFun ((T i).P.w j) (y z)) u
    hwDer:=by
      intro z i j hj u hu
      exact ((T i).P.hWeightAnalytic j hj (y z) u (hI z i hu)).differentiableAt.hasDerivAt
    hRel:=by
      intro z i j hj u hu
      have H:|deriv (paramFiberFun ((T i).P.w j) (y z)) u/(T i).P.w j (cadTuplePoint (y z) ![u])|
        ≤(T i).P.K/markerDistance (a z) (c z) u:=(T i).P.hRel j hj (y z) (a z) (c z) (hac z) (hI z i) u hu
      exact H.trans (div_le_div_of_nonneg_right (hTK i) (markerDistance_pos hu).le) }
  refine ⟨P,rfl,fun z i=>?_⟩
  unfold SamplingPreparedCell.original
  change chainExtended (L z i) 0 (t z)=(T i).P.vector 0 (y z) (t z)
  rw [chainExtended_agrees _ (hac z) 0 (Nat.zero_le _) (ht z)]
  rfl

end
end R604
