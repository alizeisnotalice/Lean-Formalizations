module
public import R532.ActualSPSlopeSelection
public import R532.ActualWWUniformTreeDyadic
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- One genuine residue class; all distinct retained integer children
are separated by 64 fine cells. -/
theorem spBranch_residue {S:Finset ℕ}(hS:S.Nonempty):
    ∃A⊆S,A.Nonempty∧S.card≤64*A.card∧
      (∀x∈A,∀y∈A,x<y → 64≤ y-x):=by
  let f:ℕ→ℕ:=fun x=>x%64
  let I:=S.image f
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image I (fun j=>(S.filter (fun x=>f x=j)).card) (hS.image f)
  let A:=S.filter (fun x=>f x=i)
  have hA:A.Nonempty:=by
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hi
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  have hI:I.card≤64:=by
    apply (Finset.card_le_card (t:=Finset.range 64) ?_).trans_eq (by simp)
    intro j hj
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.mod_lt x (by norm_num))
  refine ⟨A,Finset.filter_subset _ _,hA,?_,?_⟩
  · calc
      S.card=∑j∈I,(S.filter (fun x=>f x=j)).card:=Finset.card_eq_sum_card_image f S
      _≤ ∑_j∈I,A.card:=Finset.sum_le_sum hmax
      _=I.card*A.card:=by simp
      _≤ _:=Nat.mul_le_mul_right _ hI
  · intro x hx y hy hxy
    have he:x%64=y%64:=(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hX:=Nat.mod_add_div x 64
    have hY:=Nat.mod_add_div y 64
    omega

/-- Exact integer minimal gap, with an actual pair attaining it. -/
theorem spBranch_minGap {A:Finset ℕ}(hA:1<A.card):
    ∃d:ℕ,0<d∧(∀x∈A,∀y∈A,x<y → d≤ y-x)∧
      ∃x∈A,∃y∈A,x<y∧y-x=d:=by
  let D:=((A ×ˢ A).filter (fun p=>p.1<p.2)).image (fun p=>p.2-p.1)
  obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp hA
  have hD:D.Nonempty:=by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact ⟨y-x,Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,h⟩,rfl⟩⟩
    · exact ⟨x-y,Finset.mem_image.mpr ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,h⟩,rfl⟩⟩
  let d:=D.min' hD
  have hd:d∈D:=Finset.min'_mem _ _
  obtain ⟨p,hp,hpd⟩:=Finset.mem_image.mp hd
  obtain ⟨hpA,hpLt⟩:=Finset.mem_filter.mp hp
  obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hpA
  refine ⟨d,by omega,?_,p.1,hp1,p.2,hp2,hpLt,hpd⟩
  intro a ha b hb hab
  exact Finset.min'_le D _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩)

theorem spBranch_dyadicGap {d:ℕ}(hd:64≤ d):
    ∃e:ℕ,4≤e∧4*2^e≤ d∧d<8*2^e:=by
  let e:=Nat.log 2 d-2
  have hLog:6≤Nat.log 2 d:=(Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num;omega)
  have he:e+2=Nat.log 2 d:=by dsimp[e];omega
  have h1:=Nat.pow_log_le_self 2 (show d≠0 by omega)
  have h2:=Nat.lt_pow_succ_log_self (b:=2) (by norm_num) d
  rw [←he,pow_add] at h1
  rw [←he,Nat.succ_eq_add_one,add_assoc,pow_add] at h2
  norm_num at h1 h2
  exact ⟨e,by dsimp[e];omega,by omega,by omega⟩

/-- Keep a power-of-two branch count without discarding a specified
minimum-gap ordered pair. -/
theorem spBranch_keepPair {A:Finset ℕ}(hA:1<A.card){x y:ℕ}(hx:x∈A)(hy:y∈A)(hxy:x≠y):
    ∃b:ℕ,0<b∧∃B⊆A,B.card=2^b∧A.card≤ 2*B.card∧x∈B∧y∈B:=by
  let b:=Nat.log 2 A.card
  have hb:0<b:=by have H:= (Nat.le_log_iff_pow_le (b:=2) (by norm_num) (show A.card≠0 by omega)).2 (show 2^1≤ A.card by omega);omega
  have h2:2≤2^b:=by simpa using (Nat.pow_le_pow_right (by norm_num:0<2) (show 1≤ b by omega))
  have hL:=Nat.pow_log_le_self 2 (show A.card≠0 by omega)
  have hU:=Nat.lt_pow_succ_log_self (b:=2) (by norm_num) A.card
  let P:Finset ℕ:={x,y}
  have hP:P⊆A:=by
    intro z hz
    have h:z=x∨z=y:=by simpa [P] using hz
    exact h.elim (fun h=>h.symm ▸ hx) (fun h=>h.symm ▸ hy)
  have hPc:P.card=2:=by simp [P,hxy]
  have hRest:(A \ P).card=A.card-2:=by rw [Finset.card_sdiff_of_subset hP,hPc]
  obtain ⟨E,hE,hEc⟩:=Finset.exists_subset_card_eq (s:=A \ P) (n:=2^b-2) (by rw [hRest];change 2^b-2≤ A.card-2;dsimp[b];omega)
  let B:=P∪E
  have hDisj:Disjoint P E:=Finset.disjoint_left.mpr (fun z hz hze=>(Finset.mem_sdiff.mp (hE hze)).2 hz)
  have hB:B.card=2^b:=by dsimp[B];rw [Finset.card_union_of_disjoint hDisj,hPc,hEc];omega
  refine ⟨b,hb,B,Finset.union_subset hP (fun _ hz=>(Finset.mem_sdiff.mp (hE hz)).1),hB,?_,Finset.mem_union.mpr (Or.inl (by simp [P])),Finset.mem_union.mpr (Or.inl (by simp [P]))⟩
  rw [hB]
  change _<2^(b+1) at hU
  rw [pow_succ] at hU
  omega

/-- A single actual populated tree parent admits a power-of-two
degree, with one witnessed short gap and all other gaps controlled,
losing at most 128 of its original children. -/
theorem spBranch_pair_actual {S:Finset ℕ}(hS:S.Nonempty):
    ∃b e:ℕ,∃B⊆S,B.card=2^b∧S.card≤128*B.card∧
      (b=0∨(0<b∧4≤e∧
        (∀x∈B,∀y∈B,x<y → 4*2^e≤ y-x)∧∃x∈B,∃y∈B,x<y∧y-x<8*2^e)):=by
  obtain ⟨A,hAS,hA,hCard,hSep⟩:=spBranch_residue hS
  by_cases hSize:1<A.card
  · obtain ⟨d,hd,hGap,x,hx,y,hy,hxy,he⟩:=spBranch_minGap hSize
    have hd64:64≤ d:=by rw [←he];exact hSep x hx y hy hxy
    obtain ⟨e,he4,hLo,hHi⟩:=spBranch_dyadicGap hd64
    obtain ⟨b,hb,B,hBA,hBc,hCards,hxB,hyB⟩:=spBranch_keepPair hSize hx hy hxy.ne
    refine ⟨b,e,B,hBA.trans hAS,hBc,?_,Or.inr ⟨hb,he4,fun u hu v hv huv=>hLo.trans (hGap u (hBA hu) v (hBA hv) huv),x,hxB,y,hyB,hxy,by rwa [he]⟩⟩
    omega
  · obtain ⟨x,hx⟩:=hA
    refine ⟨0,0,{x},Finset.singleton_subset_iff.mpr (hAS hx),by simp,?_,Or.inl rfl⟩
    simp only [Finset.card_singleton];omega

end
end R532
