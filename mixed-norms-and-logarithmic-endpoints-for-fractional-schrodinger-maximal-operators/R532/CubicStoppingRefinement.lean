module
public import R532.CubicStoppingPartition

@[expose] public section
namespace R532
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 6500000

def cubicFineParents (w r trim:ℝ)(Q:Finset CubicPacketCell)(τ:CubicPacketCell→ℕ→ℚ):Finset CubicParent:=
  Q.biUnion (fun i=>cubicSubdivide w (i.left r trim) (i.right r trim) (τ i))

theorem cubicFineParents_mem {w r trim:ℝ}{Q:Finset CubicPacketCell}{τ:CubicPacketCell→ℕ→ℚ}{p:CubicParent}:
    p ∈ cubicFineParents w r trim Q τ ↔
      ∃i ∈ Q,∃k < cubicSubCount w (i.left r trim) (i.right r trim),cubicSubParent w (i.left r trim) (i.right r trim) (τ i) k=p:=by
  unfold cubicFineParents cubicSubdivide
  constructor
  · intro hp;obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp;obtain ⟨k,hk,hk'⟩:=Finset.mem_image.mp hp
    exact ⟨i,hi,k,Finset.mem_range.mp hk,hk'⟩
  · intro h;obtain ⟨i,hi,k,hk,hk'⟩:=h
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,hk'⟩⟩

theorem cubicFineParents_union {w r trim:ℝ}(hw:0 < w)(hr:0 < r)(Q:Finset CubicPacketCell)
    (hLength:∀i ∈ Q,i.right r trim-i.left r trim=r)(τ:CubicPacketCell→ℕ→ℚ):
    cubicParentUnion (cubicFineParents w r trim Q τ)=cubicPacketUnion r trim Q:=by
  ext x;constructor
  · intro hx
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨i,hi,hp'⟩:=Finset.mem_biUnion.mp hp
    have hLt:i.left r trim < i.right r trim:=by linarith [hLength i hi]
    have h:x ∈ cubicParentUnion (cubicSubdivide w (i.left r trim) (i.right r trim) (τ i)):=Set.mem_iUnion₂.mpr ⟨p,hp',hxp⟩
    rw [cubicSubdivide_union hw hLt] at h
    exact Set.mem_iUnion₂.mpr ⟨i,hi,h⟩
  · intro hx
    obtain ⟨i,hi,hxi⟩:=Set.mem_iUnion₂.mp hx
    have hLt:i.left r trim < i.right r trim:=by linarith [hLength i hi]
    have h:x ∈ cubicParentUnion (cubicSubdivide w (i.left r trim) (i.right r trim) (τ i)):=by rw [cubicSubdivide_union hw hLt];exact hxi
    obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_biUnion.mpr ⟨i,hi,hp⟩,hxp⟩

theorem cubicFineParents_geometry {w r trim B:ℝ}(hw:0 < w)(hr:0 < r)(Q:Finset CubicPacketCell)
    (hLength:∀i ∈ Q,i.right r trim-i.left r trim=r)
    (hBox:∀i ∈ Q,-B ≤ i.left r trim∧i.right r trim ≤ B)
    (hOrder:∀i ∈ Q,∀j ∈ Q,i≠j → i.right r trim ≤ j.left r trim ∨ j.right r trim ≤ i.left r trim)
    (τ:CubicPacketCell→ℕ→ℚ):
    (∀p ∈ cubicFineParents w r trim Q τ,-B ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ B ∧ p.length ≤ w) ∧
    (∀p ∈ cubicFineParents w r trim Q τ,∀q ∈ cubicFineParents w r trim Q τ,p≠q → p.hi ≤ q.lo ∨ q.hi ≤ p.lo):=by
  constructor
  · intro p hp
    obtain ⟨i,hi,hp'⟩:=Finset.mem_biUnion.mp hp
    have hLt:i.left r trim < i.right r trim:=by linarith [hLength i hi]
    obtain ⟨h1,h2,h3,h4⟩:=cubicSubdivide_geometry hw hLt (τ i) p hp'
    exact ⟨(hBox i hi).1.trans h1,h2,h3.trans (hBox i hi).2,h4⟩
  · intro p hp q hq hne
    obtain ⟨i,hi,hp'⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨j,hj,hq'⟩:=Finset.mem_biUnion.mp hq
    have hLi:i.left r trim < i.right r trim:=by linarith [hLength i hi]
    have hLj:j.left r trim < j.right r trim:=by linarith [hLength j hj]
    by_cases h:i=j
    · subst j;exact cubicSubdivide_order hw hLi (τ i) p hp' q hq' hne
    · have Hp:=cubicSubdivide_geometry hw hLi (τ i) p hp'
      have Hq:=cubicSubdivide_geometry hw hLj (τ j) q hq'
      rcases hOrder i hi j hj h with h|h
      · left;exact Hp.2.2.1.trans (h.trans Hq.1)
      · right;exact Hq.2.2.1.trans (h.trans Hp.1)

theorem cubicFineParents_card {w r trim B:ℝ}(hw:0 < w)(hr:0 < r)(hwr:w ≤ r)(hB:0 ≤ B)
    (Q:Finset CubicPacketCell)(hLength:∀i ∈ Q,i.right r trim-i.left r trim=r)
    (hMass:(Q.card:ℝ)*r ≤ 2*B)(τ:CubicPacketCell→ℕ→ℚ):
    ((cubicFineParents w r trim Q τ).card:ℝ) ≤ 4*B/w:=by
  have hC:∀i ∈ Q,((cubicSubdivide w (i.left r trim) (i.right r trim) (τ i)).card:ℝ) ≤ 2*r/w:=by
    intro i hi
    have hLt:i.left r trim < i.right r trim:=by linarith [hLength i hi]
    rw [cubicSubdivide_card hw hLt]
    obtain ⟨_,_,_,_,h⟩:=cubicSubCount_width hw hLt
    rw [hLength i hi] at h
    have H:1 ≤ r/w:=(le_div_iff₀ hw).mpr (by linarith)
    rw [mul_div_assoc];linarith
  calc
    _ ≤ ∑i∈Q,((cubicSubdivide w (i.left r trim) (i.right r trim) (τ i)).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑i∈Q,2*r/w:=Finset.sum_le_sum hC
    _=(Q.card:ℝ)*(2*r/w):=by simp
    _ ≤ 4*B/w:=by apply (le_div_iff₀ hw).mpr;field_simp [hw.ne'];nlinarith only [hMass]

/-- Exact rational replacement at every actual fine-cell midpoint.
No uniformizing of times across different parent cells. -/
theorem cubicFineParents_rational_choice {w r trim ε:ℝ}(hw:0 < w)(hr:0 < r)
    (Q:Finset CubicPacketCell)(hLength:∀i ∈ Q,i.right r trim-i.left r trim=r)
    (Good:CubicPacketCell→ℝ→ℝ→Prop)
    (hGood:∀i ∈ Q,∀x ∈ i.interval r trim,∃t:ℝ,|t-i.focusTime| ≤ ε ∧ Good i x t):
    ∃τ:CubicPacketCell→ℕ→ℚ,∀i ∈ Q,∀k < cubicSubCount w (i.left r trim) (i.right r trim),
      let p:=cubicSubParent w (i.left r trim) (i.right r trim) (τ i) k
      ∃t:ℝ,|t-i.focusTime| ≤ ε ∧ Good i ((p.lo+p.hi)/2) t ∧ |(p.time:ℝ)-t|<w ∧
        |(p.time:ℝ)-i.focusTime| ≤ ε+w:=by
  have H:∀i k,∃q:ℚ,(i ∈ Q ∧ k < cubicSubCount w (i.left r trim) (i.right r trim)) →
      let p:=cubicSubParent w (i.left r trim) (i.right r trim) (fun _=>q) k
      ∃t:ℝ,|t-i.focusTime| ≤ ε ∧ Good i ((p.lo+p.hi)/2) t ∧ |(p.time:ℝ)-t|<w ∧
        |(p.time:ℝ)-i.focusTime| ≤ ε+w:=by
    intro i k;by_cases h:i ∈ Q∧k < cubicSubCount w (i.left r trim) (i.right r trim)
    · have hLt:i.left r trim < i.right r trim:=by linarith [hLength i h.1]
      let p₀:=cubicSubParent w (i.left r trim) (i.right r trim) (fun _=>0) k
      have hP:p₀ ∈ cubicSubdivide w (i.left r trim) (i.right r trim) (fun _=>0):=Finset.mem_image_of_mem _ (Finset.mem_range.mpr h.2)
      have hG:=cubicSubdivide_geometry hw hLt (fun _=>0) p₀ hP
      have hMid:(p₀.lo+p₀.hi)/2 ∈ i.interval r trim:=⟨by linarith [hG.1,hG.2.1],by linarith [hG.2.1,hG.2.2.1]⟩
      obtain ⟨t,ht,hgt⟩:=hGood i h.1 _ hMid
      obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show t-w < t+w by linarith)
      have hqt:|(q:ℝ)-t|<w:=abs_lt.mpr ⟨by linarith,by linarith⟩
      refine ⟨q,fun _=>⟨t,ht,hgt,hqt,?_⟩⟩
      exact (abs_sub_le (q:ℝ) t i.focusTime).trans (by linarith)
    · exact ⟨0,fun hh=>False.elim (h hh)⟩
  choose τ hτ using H
  refine ⟨τ,?_⟩
  intro i hi k hk
  exact hτ i k ⟨hi,hk⟩

end
end R532
