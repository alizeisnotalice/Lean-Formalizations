module
public import R532.CubicStoppingStep

@[expose] public section
namespace R532
open MeasureTheory Set Finset Metric FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact physical interval step, including rational time replacement,
comparison with previous real observation, and true geometric loss. -/
theorem cubic_stop_refine_step {P:Finset CubicParent}{B w a T r v w' ε A c H L L':ℝ}
    (hP:cubicParentStateGeometry P B w a T)(hT:T < a/2)
    (hB:0 < B)(hw:0 < w)(ha:0 < a)(hv:0 < v)(hr:0 < r)(hwr:0 < w')(hwr':w' ≤ r)
    (hC:0 ≤ c)(hL':0 ≤ L')(hE:0 ≤ ε)
    (Z:ℝ→ℂ)(U V:ℝ→ℝ→ℂ)
    (hPrev:∀p ∈ P,∀x∈p.interval,H ≤ (U p.time x).re)
    (hPrevLip:∀t t' x,‖U t x-U t' x‖ ≤ L*|t-t'|)
    (hIncrLip:∀t t' x x',‖V t x-V t' x'‖ ≤ L'*(|t-t'|+|x-x'|))
    (hErr:L*(ε+w') ≤ c/8)(hErr':L'*(2*w') ≤ c/8)
    (hFavorable:∀i ∈ cubicTileFamily r (10*a*v) (cubicGoodParents P Z A),
       ∀x ∈ i.interval r (10*a*v),∃t,|t-i.focusTime| ≤ ε∧3*c/4 ≤ (V t x).re):
    ∃P':Finset CubicParent,
      cubicParentStateGeometry P' B w' a (T+ε+w') ∧
      cubicParentUnion P'⊆cubicParentUnion (cubicGoodParents P Z A) ∧
      (∀p ∈ P',∀x∈p.interval,H+c/2 ≤ (U p.time x+V p.time x).re) ∧
      volume (cubicParentUnion (cubicGoodParents P Z A) \ cubicParentUnion P')  ≤ 
        ENNReal.ofReal ((4*B/w)*(20*a*v+r)):=by
  let G:=cubicGoodParents P Z A
  let trim:=10*a*v
  let Q:=cubicTileFamily r trim G
  have htrim:0 ≤ trim:=by dsimp [trim];positivity
  have hSub:G⊆P:=Finset.filter_subset _ _
  have hOrder:∀p ∈ G,∀q ∈ G,p≠q→p.hi ≤ q.lo ∨ q.hi ≤ p.lo:=
    fun p hp q hq hne=> hP.2.1 p (hSub hp) q (hSub hq) hne
  have hBox:∀p ∈ G,-B ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ B:=by
    intro p hp
    obtain ⟨hl,hm,hu,_⟩:=hP.1 p (hSub hp)
    exact ⟨hl,hm.le,hu⟩
  have hCell:∀i ∈ Q,i.parent∈G ∧
      i.parent.lo ≤ i.left r trim ∧ i.right r trim ≤ i.parent.hi ∧
      i.right r trim-i.left r trim=r:=by
    intro i hi
    have H:=cubicTileFamily_mem.mp hi
    have HH:=cubicTileParent_geometry hr htrim (cubicTileParent_mem.mpr ⟨rfl,H.2⟩)
    refine ⟨H.1, by linarith [HH.1],by linarith [HH.2.1],HH.2.2.1⟩
  have hLength:∀i ∈ Q,i.right r trim-i.left r trim=r:=fun i hi=> (hCell i hi).2.2.2
  obtain ⟨τ,hτ⟩:=cubicFineParents_rational_choice hwr hr Q hLength
    (fun _ x t=> 3*c/4 ≤ (V t x).re) hFavorable
  let P':=cubicFineParents w' r trim Q τ
  have hGeo:=cubicFineParents_geometry hwr hr Q hLength
    (fun i hi=> ⟨(hBox i.parent (hCell i hi).1).1.trans (hCell i hi).2.1,
      (hCell i hi).2.2.1.trans (hBox i.parent (hCell i hi).1).2.2⟩)
    (cubicTileFamily_order hr htrim G hOrder) τ
  have hCard:=cubicFineParents_card hwr hr hwr' hB.le Q hLength
    (cubicTileFamily_card_bound hr htrim hB.le G hBox hOrder) τ
  have hUnion:=cubicFineParents_union hwr hr Q hLength τ
  have hContain:cubicParentUnion P'⊆cubicParentUnion G:=by
    rw [show cubicParentUnion P'=cubicPacketUnion r trim Q from hUnion]
    exact cubicTileFamily_subset hr htrim G
  have hAux:∀p ∈ P',∃i ∈ Q,∃t:ℝ,
      p.interval⊆i.parent.interval∧|(p.time:ℝ)-i.focusTime| ≤ ε+w' ∧
      |(p.time:ℝ)-t| < w' ∧ 3*c/4 ≤ (V t ((p.lo+p.hi)/2)).re:=by
    intro p hp
    obtain ⟨i,hi,k,hk,he⟩:=cubicFineParents_mem.mp hp
    have H:=hτ i hi k hk
    dsimp only at H
    rw [he] at H
    obtain ⟨t,ht,hVal,hT',hT''⟩:=H
    have hLt:i.left r trim < i.right r trim:=by linarith [hLength i hi]
    have hpS:p∈cubicSubdivide w' (i.left r trim) (i.right r trim) (τ i):=Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,he⟩
    have hSubGeo:=cubicSubdivide_geometry hwr hLt (τ i) p hpS
    exact ⟨i,hi,t,fun x hx=> ⟨by linarith [hx.1,hSubGeo.1,(hCell i hi).2.1],
      by linarith [hx.2,hSubGeo.2.2.1,(hCell i hi).2.2.1]⟩,hT'',hT',hVal⟩
  refine ⟨P',⟨?_,hGeo.2,hCard⟩,hContain,?_,?_⟩
  · intro p hp
    obtain ⟨hl,hm,hu,hW⟩:=hGeo.1 p hp
    obtain ⟨i,hi,t,hSubP,hTime,hT',hVal⟩:=hAux p hp
    have hPrevT:= (hP.1 i.parent (hSub (hCell i hi).1)).2.2.2.2
    refine ⟨hl,hm,hu,hW,?_⟩
    exact (abs_sub_le (p.time:ℝ) i.focusTime (3*a/2)).trans (by
      change |(i.parent.time:ℝ)-3*a/2| ≤ T at hPrevT
      change |(p.time:ℝ)-i.focusTime|+|(i.parent.time:ℝ)-3*a/2| ≤ _
      linarith)
  · intro p hp x hx
    obtain ⟨i,hi,t,hSubP,hTime,hT',hVal⟩:=hAux p hp
    have hU:=hPrev i.parent (hSub (hCell i hi).1) x (hSubP hx)
    have h1:=hPrevLip (i.parent.time:ℝ) (p.time:ℝ) x
    rw [abs_sub_comm] at h1
    have hL:0 ≤ L:=by
      have HH:=hPrevLip 0 1 0
      norm_num at HH
      exact (norm_nonneg _).trans HH
    have h1':‖U (i.parent.time:ℝ) x-U p.time x‖ ≤ c/8:=
      h1.trans ((mul_le_mul_of_nonneg_left hTime hL).trans hErr)
    have hxMid:|x-(p.lo+p.hi)/2| ≤ w':=by
      have hW: p.hi-p.lo ≤ w':=(hGeo.1 p hp).2.2.2
      exact abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
    have h2:=hIncrLip t (p.time:ℝ) ((p.lo+p.hi)/2) x
    rw [abs_sub_comm t,abs_sub_comm ((p.lo+p.hi)/2)] at h2
    have h2':‖V t ((p.lo+p.hi)/2)-V p.time x‖ ≤ c/8:=
      h2.trans ((mul_le_mul_of_nonneg_left (by linarith) hL').trans hErr')
    have hRe1:=Complex.abs_re_le_norm (U (i.parent.time:ℝ) x-U p.time x)
    have hRe2:=Complex.abs_re_le_norm (V t ((p.lo+p.hi)/2)-V p.time x)
    simp only [Complex.sub_re] at hRe1 hRe2
    simp only [Complex.add_re]
    linarith [(le_abs_self _).trans hRe1,(le_abs_self _).trans hRe2]
  · rw [show cubicParentUnion P'=cubicPacketUnion r trim Q from hUnion]
    refine (cubicTileFamily_lost_measure hr htrim G (fun p hp=> (hBox p hp).2.1)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hGC: (G.card:ℝ) ≤ 4*B/w:=(by exact_mod_cast Finset.card_le_card hSub : (G.card:ℝ) ≤ P.card).trans hP.2.2
    have hN:0 ≤ 2*trim+r:=by positivity
    exact (mul_le_mul_of_nonneg_right hGC hN).trans_eq (by dsimp [trim];ring)

end
end R532
