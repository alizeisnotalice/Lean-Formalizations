module
public import R532.ActualRWBranchProfile

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchLocalNodes (S N:ℕ) (P:Finset (ℤ×ℤ)) (c d:ℕ) (q:ℤ×ℤ):Finset (ℤ×ℤ):=
  ((rwBranchNodes S N P d).filter (fun p=>rwParent (S^(d-c)) p=q)).image (rwTubeRemainder (S^(d-c)))

theorem rwBranchLocalNodes_card {S N c d:ℕ}(hS:0 < S) (hcd:c ≤ d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀j ≤ N,rwUniformAt P (S^(N-j))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P c):
    ((rwBranchLocalNodes S N P c d q).card:ℝ)=
      (rwBranchCount S N P d:ℝ)/(rwBranchCount S N P c:ℝ):=by
  unfold rwBranchLocalNodes
  rw [Finset.card_image_of_injOn (fun p hp r hr he=>rwTubeRemainder_inj
    (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2 he)]
  exact rwBranchNode_fiber_ratio hS hcd hd hP hU hq

theorem rwBranchLocalNodes_nonempty {S N c d:ℕ}(hS:0 < S) (hcd:c ≤ d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)} {q:ℤ×ℤ}(hq:q∈rwBranchNodes S N P c):
    (rwBranchLocalNodes S N P c d q).Nonempty:=by
  rw [←rwBranchNodes_nested hS hcd hd] at hq
  obtain ⟨p,hp,h⟩:=Finset.mem_image.mp hq
  exact ⟨rwTubeRemainder _ p,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,rfl⟩⟩

theorem rwBranchLocalNodes_box {S N c d:ℕ}(hS:0 < S){P:Finset (ℤ×ℤ)}{q p:ℤ×ℤ}
    (hp:p∈rwBranchLocalNodes S N P c d q):
    0 ≤ p.1∧p.1 < (S^(d-c):ℕ)∧0 ≤ p.2∧p.2 < (S^(d-c):ℕ):=by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  exact rwTubeRemainder_bounds (by positivity) x

/-- Translation of a true grid cell within its actual enclosing parent.
The local label is its actual physical coordinate remainder. -/
theorem rwBranchRemainder_coord {W:ℕ}{p q:ℤ×ℤ}(hp:rwParent W p=q):
    rwTubeRemainder W p=(p.1-(W:ℤ)*q.1,p.2-(W:ℤ)*q.2):=by
  apply Prod.ext
  · have H:p.1/(W:ℤ)=q.1:=congrArg Prod.fst hp
    have H':=Int.emod_add_mul_ediv p.1 (W:ℤ)
    rw [H] at H'
    exact eq_sub_of_add_eq H'
  · have H:p.2/(W:ℤ)=q.2:=congrArg Prod.snd hp
    have H':=Int.emod_add_mul_ediv p.2 (W:ℤ)
    rw [H] at H'
    exact eq_sub_of_add_eq H'

theorem rwBranchRemainder_parent {K V W:ℕ}(hK:0 < K) (hW:W=K*V)
    {p q:ℤ×ℤ}(hp:rwParent W p=q):
    rwParent K (rwTubeRemainder W p)=
      ((rwParent K p).1-(V:ℤ)*q.1,(rwParent K p).2-(V:ℤ)*q.2):=by
  rw [rwBranchRemainder_coord hp]
  have hK':(K:ℤ)≠0:=by positivity
  apply Prod.ext
  · change (p.1-(W:ℤ)*q.1)/(K:ℤ)=p.1/(K:ℤ)-(V:ℤ)*q.1
    rw [hW,Nat.cast_mul,show p.1-(K:ℤ)*(V:ℤ)*q.1=p.1+(-(V:ℤ)*q.1)*(K:ℤ) by ring,
      Int.add_mul_ediv_right _ _ hK']
    ring
  · change (p.2-(W:ℤ)*q.2)/(K:ℤ)=p.2/(K:ℤ)-(V:ℤ)*q.2
    rw [hW,Nat.cast_mul,show p.2-(K:ℤ)*(V:ℤ)*q.2=p.2+(-(V:ℤ)*q.2)*(K:ℤ) by ring,
      Int.add_mul_ediv_right _ _ hK']
    ring

/-- Exact local descendant formula (RW Lemma 6.6, (32)), on actual
translated and rescaled occupied dyadic cells. -/
theorem rwBranchLocalNodes_fiber {S N c j d:ℕ}(hS:0 < S) (hcj:c ≤ j) (hjd:j ≤ d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P (S^(N-r))) {q r:ℤ×ℤ}
    (hr:r∈(rwBranchLocalNodes S N P c d q).image (rwParent (S^(d-j)))):
    (((rwBranchLocalNodes S N P c d q).filter (fun p=>rwParent (S^(d-j)) p=r)).card:ℝ)=
      (rwBranchCount S N P d:ℝ)/(rwBranchCount S N P j:ℝ):=by
  let W:=S^(d-c)
  let K:=S^(d-j)
  let V:=S^(j-c)
  have hK:0 < K:=by dsimp[K];positivity
  have hV:0 < V:=by dsimp[V];positivity
  have hW:W=K*V:=by dsimp[W,K,V];rw [←pow_add];congr;omega
  let A:=(rwBranchNodes S N P d).filter (fun p=>rwParent W p=q)
  let L:=rwBranchLocalNodes S N P c d q
  obtain ⟨x,hx,hxr⟩:=Finset.mem_image.mp hr
  obtain ⟨p,hp,hpx⟩:=Finset.mem_image.mp hx
  have hpA:p∈A:=hp
  have hpq:rwParent W p=q:=(Finset.mem_filter.mp hpA).2
  let a:=rwParent K p
  have ha:a∈rwBranchNodes S N P j:=by
    rw [←rwBranchNodes_nested hS hjd hd]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hpA).1
  have hR:rwParent K (rwTubeRemainder W p)=r:=by rw [hpx];exact hxr
  have hFilter:(L.filter (fun x=>rwParent K x=r))=
      ((rwBranchNodes S N P d).filter (fun x=>rwParent K x=a)).image (rwTubeRemainder W):=by
    ext z
    constructor
    · intro hz
      obtain ⟨hzL,hzr⟩:=Finset.mem_filter.mp hz
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hzL
      have huA:u∈A:=hu
      have huq:rwParent W u=q:=(Finset.mem_filter.mp huA).2
      have he:rwParent K u=a:=by
        rw [rwBranchRemainder_parent hK hW huq] at hzr
        rw [rwBranchRemainder_parent hK hW hpq] at hR
        apply Prod.ext
        · have H:=congrArg Prod.fst (hzr.trans hR.symm);change (rwParent K u).1-(V:ℤ)*q.1=(rwParent K p).1-(V:ℤ)*q.1 at H;dsimp[a];linarith
        · have H:=congrArg Prod.snd (hzr.trans hR.symm);change (rwParent K u).2-(V:ℤ)*q.2=(rwParent K p).2-(V:ℤ)*q.2 at H;dsimp[a];linarith
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huA).1,he⟩,rfl⟩
    · intro hz
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨huN,hua⟩:=Finset.mem_filter.mp hu
      have huq:rwParent W u=q:=by rw [hW,←rwParent_compose hK hV,hua];dsimp[a];rwa [rwParent_compose hK hV,←hW]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨huN,huq⟩,rfl⟩,?_⟩
      rw [rwBranchRemainder_parent hK hW huq,hua,←rwBranchRemainder_parent hK hW hpq]
      exact hR
  change ((L.filter (fun x=>rwParent K x=r)).card:ℝ)=_
  rw [hFilter,Finset.card_image_of_injOn]
  · exact rwBranchNode_fiber_ratio hS hjd hd hP hU ha
  · intro x hx y hy hxy
    have hxA:= (Finset.mem_filter.mp hx).2
    have hyA:= (Finset.mem_filter.mp hy).2
    apply rwTubeRemainder_inj (B:=q) _ _ hxy
    · rw [hW,←rwParent_compose hK hV,hxA];dsimp[a];rwa [rwParent_compose hK hV,←hW]
    · rw [hW,←rwParent_compose hK hV,hyA];dsimp[a];rwa [rwParent_compose hK hV,←hW]

end
end R532
