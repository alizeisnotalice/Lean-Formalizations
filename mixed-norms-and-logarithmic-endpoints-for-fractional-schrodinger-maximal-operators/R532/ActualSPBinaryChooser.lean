module
public import R532.ActualSPUniformTree
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spProfile (T N:ℕ)(S:Finset ℕ)(b e:ℕ→ℕ):Prop:=
  ∀k<N,b k≤T∧e k≤T∧∀p∈wwNodeSet (2^T) S (k+1),
    spBranchShape T (b k) (e k) ((wwNodeSet (2^T) S k).filter (fun i=>i/2^T=p))

theorem spProfile_exists {T N:ℕ}{S:Finset ℕ}(hS:spRegularTree T N S):
    ∃b e:ℕ→ℕ,spProfile T N S b e:=by
  obtain ⟨b,e,h⟩:=spUniformTree_profile hS
  refine ⟨fun k=>if hk:k<N then b ⟨k,hk⟩ else 0,
    fun k=>if hk:k<N then e ⟨k,hk⟩ else T,?_⟩
  intro k hk
  simpa only [dif_pos hk] using h ⟨k,hk⟩

structure SPBinaryChoice (T N:ℕ)(S:Finset ℕ)(b e:ℕ→ℕ) where
  child : ℕ→ℕ→Bool→ℕ
  mem : ∀k<N,∀p∈wwNodeSet (2^T) S (k+1),∀v:Bool,
    child k p v∈wwNodeSet (2^T) S k∧child k p v/2^T=p
  active : ∀k<N,∀p∈wwNodeSet (2^T) S (k+1),0<b k→
    child k p false<child k p true∧
    4*2^(e k)≤ child k p true-child k p false∧
    child k p true-child k p false<8*2^(e k)
  inactive : ∀k<N,∀p∈wwNodeSet (2^T) S (k+1),b k=0→ child k p false=child k p true

/-- Choose actual two ordered children in every nontrivial parent,
using the previously verified minimum-gap witness, not a
manufactured abstract binary tree. -/
theorem spBinaryChoice_exists {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}(h:spProfile T N S b e):
    Nonempty (SPBinaryChoice T N S b e):=by
  let F(k p:ℕ):Finset ℕ:=(wwNodeSet (2^T) S k).filter (fun i=>i/2^T=p)
  have hChoose(k p:ℕ)(hk:k<N)(hp:p∈wwNodeSet (2^T) S (k+1)):
      ∃x∈F k p,∃y∈F k p,
        (0<b k→ x<y∧4*2^(e k)≤ y-x∧y-x<8*2^(e k))∧(b k=0→ x=y):=by
    have hB:=(h k hk).2.2 p hp
    by_cases hb:b k=0
    · have hC:(F k p).card=1:=by rw [show (F k p).card=2^(b k) from hB.2.2.1,hb,pow_zero]
      obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<(F k p).card)
      exact ⟨x,hx,x,hx,by omega,fun _=>rfl⟩
    · obtain ⟨he,hSep,x,hx,y,hy,hxy,hHi⟩:=hB.2.2.2.2.2 (by omega)
      exact ⟨x,hx,y,hy,fun _=>⟨hxy,hSep x hx y hy hxy,hHi⟩,fun hc=>False.elim (hb hc)⟩
  choose x hx y hy hxy using hChoose
  let L(k p:ℕ)(v:Bool):ℕ:=if hk:k<N then if hp:p∈wwNodeSet (2^T) S (k+1) then
      if v then y k p hk hp else x k p hk hp else 0 else 0
  refine ⟨⟨L,?_,?_,?_⟩⟩
  · intro k hk p hp v
    cases v
    · simpa only [L,dif_pos hk,dif_pos hp,Bool.false_eq_true,if_false] using (Finset.mem_filter.mp (hx k p hk hp))
    · simpa only [L,dif_pos hk,dif_pos hp,if_true] using (Finset.mem_filter.mp (hy k p hk hp))
  · intro k hk p hp hb
    simpa only [L,dif_pos hk,dif_pos hp,Bool.false_eq_true,if_false,if_true] using (hxy k p hk hp).1 hb
  · intro k hk p hp hb
    simpa only [L,dif_pos hk,dif_pos hp,Bool.false_eq_true,if_false,if_true] using (hxy k p hk hp).2 hb

def spDescend (child:ℕ→ℕ→Bool→ℕ)(path:ℕ→Bool):ℕ→ℕ→ℕ
  | 0, p => p
  | k+1, p => spDescend child path k (child k p (path k))

theorem spDescend_actual {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (C:SPBinaryChoice T N S b e)(path:ℕ→Bool):
    ∀k≤N,∀p∈wwNodeSet (2^T) S k,
      spDescend C.child path k p∈S∧spDescend C.child path k p/(2^T)^k=p:=by
  intro k
  induction k with
  |zero=>
    intro hk p hp
    rw [wwNodeSet_zero] at hp
    exact ⟨hp,by simp [spDescend]⟩
  |succ k ih=>
    intro hk p hp
    have hC:=C.mem k (by omega) p hp (path k)
    obtain ⟨hLeaf,hPar⟩:=ih (by omega) _ hC.1
    refine ⟨hLeaf,?_⟩
    change (spDescend C.child path k (C.child k p (path k)))/(2^T)^(k+1)=p
    rw [wwNode_parent_eq,hPar,hC.2]

/-- Paths that agree at all strictly larger levels really arrive
at the same physical tree parent. -/
theorem spDescend_common {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (C:SPBinaryChoice T N S b e)(u v:ℕ→Bool)(k:ℕ):
    ∀l≤N, k<l→∀p∈wwNodeSet (2^T) S l,
      (∀j,k<j→ j<l→ u j=v j)→
      ∃q∈wwNodeSet (2^T) S (k+1),
        spDescend C.child u l p=spDescend C.child u (k+1) q∧
        spDescend C.child v l p=spDescend C.child v (k+1) q:=by
  intro l
  induction l with
  |zero=>omega
  |succ l ih=>
    intro hl hk p hp hSame
    by_cases he:l=k
    · subst l
      exact ⟨p,hp,rfl,rfl⟩
    · have hkl:k<l:=by omega
      have hu:=C.mem l (by omega) p hp (u l)
      obtain ⟨q,hq,h1,h2⟩:=ih (by omega) hkl _ hu.1 (fun j hj1 hj2=>hSame j hj1 (by omega))
      refine ⟨q,hq,h1,?_⟩
      change spDescend C.child v l (C.child l p (v l))=_
      rw [←hSame l hkl (by omega)]
      exact h2

end
end R532
