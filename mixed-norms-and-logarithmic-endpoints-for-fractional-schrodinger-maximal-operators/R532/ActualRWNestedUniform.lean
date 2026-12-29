module
public import R532.ActualRWSemiWellIncidencePrune
public import R532.ActualWWUniformFiberDyadic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwUniformAt (P:Finset (ℤ×ℤ))(W:ℕ):Prop:=
  ∃a:ℕ,0<a∧∀q∈P.image (rwParent W),(P.filter (fun p=>rwParent W p=q)).card=a

theorem rwParent_pullback_image (P:Finset (ℤ×ℤ))(W:ℕ)(A:Finset (ℤ×ℤ))
    (hA:A⊆P.image (rwParent W)):
    (P.filter (fun p=>rwParent W p∈A)).image (rwParent W)=A:=by
  ext q
  constructor
  · rintro h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  · intro h
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp (hA h)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he.symm ▸ h⟩,he⟩

theorem rwUniformAt_one (P:Finset (ℤ×ℤ)):rwUniformAt P 1:=by
  refine ⟨1,by norm_num,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  have he:P.filter (fun r=>rwParent 1 r=rwParent 1 p)={p}:=by
    ext r
    simp only [Finset.mem_filter,rwParent_one,Finset.mem_singleton]
    exact ⟨And.right,fun h=>⟨h.symm ▸ hp,h⟩⟩
  rw [he,Finset.card_singleton]

theorem rwUniformAt_pullback {V W:ℕ}(hV:0<V)(hW:0<W)(hVW:V∣W)
    (P:Finset (ℤ×ℤ))(hP:rwUniformAt P V)(A:Finset (ℤ×ℤ)):
    rwUniformAt (P.filter (fun p=>rwParent W p∈A)) V:=by
  obtain ⟨b,hb,hU⟩:=hP
  obtain ⟨K,hK⟩:=hVW
  have hK':0<K:=by rw [hK] at hW;exact Nat.pos_of_mul_pos_left hW
  let T:=P.filter (fun p=>rwParent W p∈A)
  refine ⟨b,hb,?_⟩
  intro q hq
  obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
  have hqP:q∈P.image (rwParent V):=Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,hpq⟩
  have he:T.filter (fun r=>rwParent V r=q)=P.filter (fun r=>rwParent V r=q):=by
    ext r
    simp only [T,Finset.mem_filter]
    constructor
    · intro h;exact ⟨h.1.1,h.2⟩
    · intro h
      have he:rwParent W r=rwParent W p:=by
        rw [hK,←rwParent_compose hV hK',←rwParent_compose hV hK',h.2,hpq]
      exact ⟨⟨h.1,he.symm ▸ (Finset.mem_filter.mp hp).2⟩,h.2⟩
  change (T.filter _).card=b
  rw [he]
  exact hU q hqP

/-- Actual finite nested dyadic uniformization at arbitrary chosen
scales, with explicit logarithmic loss per scale (not per fine level).
Retained leaves are unchanged physical grid squares. -/
theorem rwUniform_nested (P:Finset (ℤ×ℤ))(W:ℕ→ℕ)
    (hW:∀j,0<W j)(h0:W 0=1)(hDiv:∀i j,i≤j→W i∣W j):
    ∀n:ℕ,∃T⊆P,P.card≤(2*(Nat.log 2 P.card+1))^n*T.card∧∀j≤n,rwUniformAt T (W j):=by
  intro n
  induction n with
  |zero=>
    refine ⟨P,Finset.Subset.rfl,by simp,?_⟩
    intro j hj
    have he:j=0:=by omega
    rw [he,h0]
    exact rwUniformAt_one _
  |succ n ih=>
    obtain ⟨P',hP',hLoss,hU⟩:=ih
    let A:=P'.image (rwParent (W n))
    obtain ⟨V,hV⟩:=hDiv n (n+1) (by omega)
    have hV':0<V:=by have h:=hW (n+1);rw [hV] at h;exact Nat.pos_of_mul_pos_left h
    obtain ⟨J,hJ,k,hk,hMass,hReg⟩:=ww_uniform_fiber_dyadic A (rwParent V) P.card
      (fun q hq=>(Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (Finset.card_le_card hP')))
    let T:=P'.filter (fun p=>rwParent (W n) p∈J)
    have hT:T⊆P':=Finset.filter_subset _ _
    have hImage:T.image (rwParent (W n))=J:=rwParent_pullback_image P' (W n) J hJ
    obtain ⟨b,hb,hUn⟩:=hU n le_rfl
    have hAcard:P'.card=A.card*b:=by
      rw [Finset.card_eq_sum_card_image (rwParent (W n)) P']
      exact Finset.sum_const_nat hUn
    have hTcard:T.card=J.card*b:=ww_fiber_pullback_card P' (rwParent (W n)) hJ (fun q hq=>hUn q (hJ hq))
    have hL:P'.card≤(2*(Nat.log 2 P.card+1))*T.card:=by
      rw [hAcard,hTcard]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right b hMass
    refine ⟨T,hT.trans hP',hLoss.trans ((Nat.mul_le_mul_left _ hL).trans_eq (by rw [pow_succ];ring)),?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with he|he
    · subst j
      refine ⟨(2^k)*b,Nat.mul_pos (by positivity) hb,?_⟩
      intro q hq
      obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
      have hPar:rwParent V (rwParent (W n) p)=q:=by rw [rwParent_compose (hW n) hV',←hV,hpq]
      have hqJ:q∈J.image (rwParent V):=Finset.mem_image.mpr ⟨rwParent (W n) p,(Finset.mem_filter.mp hp).2,hPar⟩
      let C:=J.filter (fun a=>rwParent V a=q)
      have hC:C⊆P'.image (rwParent (W n)):=(Finset.filter_subset _ _).trans hJ
      have hPull:T.filter (fun p=>rwParent (W (n+1)) p=q)=P'.filter (fun p=>rwParent (W n) p∈C):=by
        ext r
        simp only [T,C,Finset.mem_filter,hV,←rwParent_compose (hW n) hV',and_assoc]
      rw [hPull,ww_fiber_pullback_card P' (rwParent (W n)) hC (fun q hq=>hUn q (hC hq))]
      change C.card*b=_
      rw [hReg q hqJ]
    · have hj':j≤n:=by omega
      exact rwUniformAt_pullback (hW j) (hW n) (hDiv j n hj') P' (hU j hj') J

end
end R532
