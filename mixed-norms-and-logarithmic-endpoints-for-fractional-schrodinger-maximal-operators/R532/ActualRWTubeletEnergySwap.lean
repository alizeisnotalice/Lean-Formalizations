module
public import R532.ActualRWTubeletHighLow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeletActive_mem {δ w:ℝ}{U W V:ℕ}{P T:Finset (ℤ×ℤ)}{v:ℤ×ℤ→ℝ}{β:ℝ}{B Q u:ℤ×ℤ}:
    (Q,u)∈rwTubeletActive δ w U W V P T v β B↔
      (B,u)∈rwTubeletPatchAtQ δ w U W P T Q ∧
      2≤(rwTubeletRichParents δ w U W V P v β Q B u).card:=by
  rw [rwTubeletActive,Finset.mem_filter,rwTubeletPatchAtQ_mem]
  constructor
  · rintro ⟨ha,hN⟩
    obtain ⟨hp,t,ht,hBt,hFine⟩:=Finset.mem_filter.mp ha
    obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp hp
    exact ⟨⟨p,hp,congrArg Prod.fst hEq,congrArg Prod.snd hEq,t,ht,hBt,hFine⟩,hN⟩
  · rintro ⟨⟨p,hp,hQ,hU,t,ht,hBt,hFine⟩,hN⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hp,Prod.ext hQ hU⟩,t,ht,hBt,hFine⟩,hN⟩

theorem rwTubeletActive_fst {δ w:ℝ}{U W V:ℕ}{P T:Finset (ℤ×ℤ)}{v:ℤ×ℤ→ℝ}{β:ℝ}{B:ℤ×ℤ}
    {a:(ℤ×ℤ)×(ℤ×ℤ)}(ha:a∈rwTubeletActive δ w U W V P T v β B):
    a.1∈P.image (rwParent W):=by
  obtain ⟨hc,_⟩:=rwTubeletActive_mem.mp ha
  obtain ⟨p,hp,hQ,hU,t,ht,hBt,hFine⟩:=rwTubeletPatchAtQ_mem.mp hc
  exact Finset.mem_image.mpr ⟨p,hp,hQ⟩

theorem rwTubeletPatchAtQ_fst {δ w:ℝ}{U W:ℕ}{P T:Finset (ℤ×ℤ)}{Q:ℤ×ℤ}
    {a:(ℤ×ℤ)×(ℤ×ℤ)}(ha:a∈rwTubeletPatchAtQ δ w U W P T Q):
    a.1∈T.image (rwParent U):=by
  obtain ⟨p,hp,hQ,hU,t,ht,hBt,hFine⟩:=rwTubeletPatchAtQ_mem.mp ha
  exact Finset.mem_image.mpr ⟨t,ht,hBt⟩

theorem rwTubelet_energy_swap (δ w:ℝ)(U W V:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β:ℝ):
    let A(B:ℤ×ℤ):=rwTubeletActive δ w U W V P T v β B
    let J(Q:ℤ×ℤ):=rwTubeletPatchAtQ δ w U W P T Q
    let N(Q B u:ℤ×ℤ):ℕ:=(rwTubeletRichParents δ w U W V P v β Q B u).card
    (∑B∈T.image (rwParent U),∑a∈A B,(N a.1 B a.2:ℝ)^2)=
      ∑Q∈P.image (rwParent W),∑a∈(J Q).filter (fun a=>2≤N Q a.1 a.2),(N Q a.1 a.2:ℝ)^2:=by
  dsimp only
  let A(B:ℤ×ℤ):=rwTubeletActive δ w U W V P T v β B
  let J(Q:ℤ×ℤ):=(rwTubeletPatchAtQ δ w U W P T Q).filter
    (fun a=>2≤(rwTubeletRichParents δ w U W V P v β Q a.1 a.2).card)
  let N(Q B u:ℤ×ℤ):ℝ:=(rwTubeletRichParents δ w U W V P v β Q B u).card
  let Bs:=T.image (rwParent U)
  let Qs:=P.image (rwParent W)
  have hA(B:ℤ×ℤ): (∑a∈A B,(N a.1 B a.2)^2)=
    ∑Q∈Qs,∑a∈(A B).filter (fun a=>a.1=Q),(N a.1 B a.2)^2:=
    (Finset.sum_fiberwise_of_maps_to (fun a ha=>rwTubeletActive_fst ha) (fun a=>(N a.1 B a.2)^2)).symm
  have hJ(Q:ℤ×ℤ): (∑a∈J Q,(N Q a.1 a.2)^2)=
    ∑B∈Bs,∑a∈(J Q).filter (fun a=>a.1=B),(N Q a.1 a.2)^2:=
    (Finset.sum_fiberwise_of_maps_to (fun a ha=>rwTubeletPatchAtQ_fst (Finset.mem_filter.mp ha).1) (fun a=>(N Q a.1 a.2)^2)).symm
  change (∑B∈Bs,∑a∈A B,(N a.1 B a.2)^2)=∑Q∈Qs,∑a∈J Q,(N Q a.1 a.2)^2
  simp_rw [hA,hJ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q hQ
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_nbij' (fun a:((ℤ×ℤ)×(ℤ×ℤ))=>(B,a.2)) (fun a:((ℤ×ℤ)×(ℤ×ℤ))=>(Q,a.2))
  · intro a ha
    obtain ⟨haJ,haQ⟩:=Finset.mem_filter.mp ha
    have h:(Q,a.2)∈A B:=by rw [show (Q,a.2)=a from Prod.ext haQ.symm rfl];exact haJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr (rwTubeletActive_mem.mp h),rfl⟩
  · intro a ha
    obtain ⟨haJ,haB⟩:=Finset.mem_filter.mp ha
    have h:(B,a.2)∈J Q:=by rw [show (B,a.2)=a from Prod.ext haB.symm rfl];exact haJ
    exact Finset.mem_filter.mpr ⟨rwTubeletActive_mem.mpr (Finset.mem_filter.mp h),rfl⟩
  · intro a ha
    exact Prod.ext (Finset.mem_filter.mp ha).2.symm rfl
  · intro a ha
    exact Prod.ext (Finset.mem_filter.mp ha).2.symm rfl
  · intro a ha
    rw [(Finset.mem_filter.mp ha).2]

end
end R532
