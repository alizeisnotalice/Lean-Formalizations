module
public import R532.ActualSPParentShape
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spBranchLoss (T:ℕ):ℕ:=128*(T+1)^2

/-- Common actual gap and branching exponents at a whole level.
The mass loss is polynomial in T, rather than exponential in T. -/
theorem spUniformBranches_actual (T:ℕ)(S:Finset ℕ):
    ∃U⊆S,∃b e:ℕ,b≤T∧e≤T∧S.card≤ spBranchLoss T*U.card∧
      ∀p∈U.image (fun i=>i/2^T),spBranchShape T b e (U.filter (fun i=>i/2^T=p)):=by
  let f:ℕ→ℕ:=fun i=>i/2^T
  let I:=S.image f
  let F(p:ℕ):Finset ℕ:=S.filter (fun i=>f i=p)
  have hShape(p:ℕ)(hp:p∈I):∃b e B,B⊆F p∧spBranchShape T b e B∧(F p).card≤ 128*B.card:=by
    obtain ⟨i,hi,hif⟩:=Finset.mem_image.mp hp
    exact spParent_shape_actual ⟨i,Finset.mem_filter.mpr ⟨hi,hif⟩⟩ (fun j hj=>(Finset.mem_filter.mp hj).2)
  choose b e B hB hReg hLoss using hShape
  let g(p:ℕ):ℕ × ℕ:=if hp:p∈I then (b p hp,e p hp) else (0,0)
  let V(p:ℕ):Finset ℕ:=if hp:p∈I then B p hp else ∅
  have hV(p:ℕ)(hp:p∈I):V p⊆F p∧spBranchShape T (g p).1 (g p).2 (V p)∧(F p).card≤ 128*(V p).card:=by
    simp only [V,g,dif_pos hp]
    exact ⟨hB p hp,hReg p hp,hLoss p hp⟩
  let J:=Finset.range (T+1) ×ˢ Finset.range (T+1)
  have hJ:J.Nonempty:=⟨(0,0),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩⟩
  have hg:∀p∈I,g p∈J:=by
    intro p hp
    have H:=(hV p hp).2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le H.1),Finset.mem_range.mpr (Nat.lt_succ_of_le H.2.1)⟩
  let w(j:ℕ × ℕ):ℕ:=∑p∈I.filter (fun p=>g p=j),(V p).card
  have hSum:(∑p∈I,(V p).card)=∑j∈J,w j:=(Finset.sum_fiberwise_of_maps_to hg (fun p=>(V p).card)).symm
  obtain ⟨j,hj,hMass⟩:=ww_weighted_pigeonhole J hJ w
  let I':=I.filter (fun p=>g p=j)
  let U:=I'.biUnion V
  have hUS:U⊆S:=by
    intro x hx
    obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((hV p (Finset.mem_filter.mp hp).1).1 hxp)).1
  have hDisj:(I':Set ℕ).PairwiseDisjoint V:=by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro x hx hxx
    exact hn ((Finset.mem_filter.mp ((hV p (Finset.mem_filter.mp hp).1).1 hx)).2.symm.trans (Finset.mem_filter.mp ((hV q (Finset.mem_filter.mp hq).1).1 hxx)).2)
  have hCard:U.card=w j:=by
    dsimp [U,w,I']
    rw [Finset.card_biUnion hDisj]
  have hJcard:J.card=(T+1)^2:=by simp [J,pow_two]
  have hAll:S.card≤ 128*∑p∈I,(V p).card:=by
    rw [Finset.card_eq_sum_card_image f S,Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp=>(hV p hp).2.2)
  refine ⟨U,hUS,j.1,j.2,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hj).1),
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hj).2),?_,?_⟩
  · rw [←hSum,hJcard,←hCard] at hMass
    have H:=hAll.trans (Nat.mul_le_mul_left 128 hMass)
    simpa only [spBranchLoss,Nat.mul_assoc] using H
  · intro p hp
    obtain ⟨x,hx,hxp⟩:=Finset.mem_image.mp hp
    obtain ⟨q,hq,hxq⟩:=Finset.mem_biUnion.mp hx
    have hpq:p=q:=hxp.symm.trans (Finset.mem_filter.mp ((hV q (Finset.mem_filter.mp hq).1).1 hxq)).2
    have hpI':p∈I':=hpq.symm ▸ hq
    have hpI: p∈I:=(Finset.mem_filter.mp hpI').1
    have heq:g p=j:=(Finset.mem_filter.mp hpI').2
    have hF:U.filter (fun i=>i/2^T=p)=V p:=by
      ext z
      constructor
      · intro hz
        obtain ⟨hzU,hzp⟩:=Finset.mem_filter.mp hz
        obtain ⟨q,hq,hzq⟩:=Finset.mem_biUnion.mp hzU
        have he:p=q:=hzp.symm.trans (Finset.mem_filter.mp ((hV q (Finset.mem_filter.mp hq).1).1 hzq)).2
        rwa [he]
      · intro hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hpI',hz⟩,(Finset.mem_filter.mp ((hV p hpI).1 hz)).2⟩
    rw [hF,←heq]
    exact (hV p hpI).2.1

end
end R532
