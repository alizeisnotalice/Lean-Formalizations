module
public import R604.ActualWallOrthogonality
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology
noncomputable section

/-- The maximal open wall-free interval of an arbitrary bounded real
open fiber, including disconnected fibers. Both endpoints are in
the closure of the original fiber and outside the wall-free set. -/
theorem actual_bounded_open_component_interval (S:Set ℝ)(hS:IsOpen S)
    {u v t:ℝ}(hBound:S⊆Ioo u v)(ht:t∈S):
    ∃a c:ℝ,u≤a∧c≤v∧a<t∧t<c∧
      connectedComponentIn S t=Ioo a c∧
      a∉S∧c∉S∧a∈closure S∧c∈closure S:=by
  let K:=connectedComponentIn S t
  have hK:K⊆S:=connectedComponentIn_subset _ _
  have hKt:t∈K:=mem_connectedComponentIn ht
  have hKC:IsConnected K:=isConnected_connectedComponentIn_iff.mpr ht
  have hKo:IsOpen K:=hS.connectedComponentIn
  have hKl:BddBelow K:=⟨u,fun x hx=>(hBound (hK hx)).1.le⟩
  have hKr:BddAbove K:=⟨v,fun x hx=>(hBound (hK hx)).2.le⟩
  let a:=sInf K
  let c:=sSup K
  have hSub:K⊆Icc a c:=subset_Icc_csInf_csSup hKl hKr
  have hEq:K=Ioo a c:=by
    apply Subset.antisymm
    · rw [←interior_Icc];exact interior_maximal hSub hKo
    · exact hKC.Ioo_csInf_csSup_subset hKl hKr
  have hT:t∈Ioo a c:=hEq▸hKt
  have hA:a∈closure K:=csInf_mem_closure hKC.1 hKl
  have hC:c∈closure K:=csSup_mem_closure hKC.1 hKr
  have hMax:closure K∩S⊆K:=by
    have hKI:K⊆closure K∩S:=fun z hz=>⟨subset_closure hz,hK hz⟩
    have hConn:IsPreconnected (closure K∩S):=hKC.2.subset_closure hKI inter_subset_left
    exact hConn.subset_connectedComponentIn (hKI hKt) inter_subset_right
  have haN:a∉S:=by
    intro ha
    have H:=hMax ⟨hA,ha⟩
    rw [hEq] at H
    exact (lt_irrefl a) H.1
  have hcN:c∉S:=by
    intro hc
    have H:=hMax ⟨hC,hc⟩
    rw [hEq] at H
    exact (lt_irrefl c) H.2
  exact ⟨a,c,le_csInf hKC.1 (fun z hz=>(hBound (hK hz)).1.le),
    csSup_le hKC.1 (fun z hz=>(hBound (hK hz)).2.le),hT.1,hT.2,hEq,haN,hcN,closure_mono hK hA,closure_mono hK hC⟩

end
end R604
