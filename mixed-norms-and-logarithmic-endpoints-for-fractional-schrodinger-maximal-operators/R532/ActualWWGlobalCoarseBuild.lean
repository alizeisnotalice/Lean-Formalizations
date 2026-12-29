module
public import R532.ActualWWGlobalCoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Each row is built from actual original physical coarse cells. These
conditions are local constraints on each line, not an assumed incidence
gain. The lower global incidence is obtained only from true induction. -/
structure WWGlobalCoarseRowInput (n l:ℕ)(t β Γ ρ B C X H:ℝ)
    (P U:Finset GridPoint) where
  W : GridPoint→Finset TubeLabel
  size : ∀p∈P,X≤(W p).card
  near : ∀p∈P,∀T∈W p,incidence (delta n) C (coarseLabel l p) T∧|gridX (delta n) T|≤1
  dense : ∀p∈P,∀T∈W p,H≤((tubeFiber l U T).card:ℝ)
  absolute : ∀p∈P,∀a r:ℝ,delta n≤r→(((W p).filter (fun T=>|gridX (delta n) T-a|≤r)).card:ℝ)≤Γ*(r/delta n)^β
  relative : ∀p∈P,∀V⊆W p,X≤(V.card:ℝ)→∀a r:ℝ,ρ≤r→
    ((V.filter (fun T=>|gridX (delta n) T-a|≤r)).card:ℝ)≤B*r^t*V.card

/-- Exact selection and physical reconstruction of the recursive
configuration. The original fine rows need not have a common retained
cardinality: actual min-card truncation produces one, retaining the
explicit mass lower bound. All discarded lines remain in the original
fine point count through the proved coarse KT selection. -/
theorem wwGlobal_coarse_build (n l:ℕ){t β s Γ ρ B C X H K:ℝ}(ht:0<t)(ht2:t<2)(hK:1≤K)
    (hX:0<X)(P U:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p∈P,inBox (n+l) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+l)≤r→((P.filter (fun p=>gridDist (delta (n+l)) q p≤r)).card:ℝ)≤K*(r/delta (n+l))^t)
    (R:WWGlobalCoarseRowInput n l s β Γ ρ B C X H P U):
    ∃M:ℕ,0<M∧X≤(M:ℝ)∧∃D:NiceConfig n 0 1 C M,
      (P.card:ℝ)≤1440*K*(delta n/delta (n+l))^t*D.P.card∧
      (∀q:GridPoint,∀r:ℝ,delta n≤r→((D.P.filter (fun p=>gridDist (delta n) q p≤r)).card:ℝ)≤315*(r/delta n)^t)∧
      (∀p∈D.P,∀a r:ℝ,delta n≤r→((D.rows p |>.filter (fun T=>|gridX (delta n) T-a|≤r)).card:ℝ)≤Γ*(r/delta n)^β)∧
      (∀p∈D.P,∀a r:ℝ,ρ≤r→((D.rows p |>.filter (fun T=>|gridX (delta n) T-a|≤r)).card:ℝ)≤B*r^s*(D.rows p).card)∧
      H*D.U.card≤(U.card:ℝ):=by
  obtain ⟨Q,hQ,hInj,hMass,hQKT⟩:=wwGlobal_coarse_KT n l ht ht2 hK P hBox hKT
  have hQ0:Q.Nonempty:=by
    by_contra! h
    have hE:Q=∅:=h
    rw [hE] at hMass
    simp at hMass
    exact hP.ne_empty hMass
  obtain ⟨M,hM,hMX,V,hV⟩:=wwGlobal_equal_card_subsets Q hQ0 R.W hX (fun p hp=>R.size p (hQ hp))
  let Qc:=Q.image (coarseLabel l)
  have hInv:∀q∈Qc,∃p∈Q,coarseLabel l p=q:=fun q hq=>Finset.mem_image.mp hq
  let p:GridPoint→GridPoint:=fun q=>if hq:q∈Qc then Classical.choose (hInv q hq) else (0,0)
  have hp:∀q∈Qc,p q∈Q∧coarseLabel l (p q)=q:=by
    intro q hq;unfold p;rw [dif_pos hq];exact Classical.choose_spec (hInv q hq)
  let W:=fun q=>V (p q)
  let Uc:=Qc.biUnion W
  let D:NiceConfig n 0 1 C M:=
    { P:=Qc, U:=Uc, rows:=W, P_pos:=hQ0.image _, P_box:=fun q hq=>by
        rw [←(hp q hq).2];exact coarseLabel_box_general n l (hBox _ (hQ (hp q hq).1)),
      row_sub:=fun q hq T hT=>Finset.mem_biUnion.mpr ⟨q,hq,hT⟩,
      row_card:=fun q hq=>(hV _ (hp q hq).1).2,
      row_nc:=fun q hq a r hr=>by
        rw [Real.rpow_zero,mul_one,one_mul];exact_mod_cast Finset.card_filter_le _ _,
      row_inc:=fun q hq T hT=>by
        have H':=R.near _ (hQ (hp q hq).1) T ((hV _ (hp q hq).1).1 hT)
        rwa [(hp q hq).2] at H' }
  have hQcCard:Qc.card=Q.card:=Finset.card_image_of_injOn hInj
  refine ⟨M,hM,hMX,D,?_,hQKT,?_,?_,?_⟩
  · change (P.card:ℝ)≤1440*K*(delta n/delta (n+l))^t*Qc.card
    rwa [hQcCard]
  · intro q hq a r hr
    have hpQ: p q∈Q:=(hp q hq).1
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun T=>|gridX (delta n) T-a|≤r) (hV (p q) hpQ).1) :
      (_:ℝ)≤_).trans (R.absolute _ (hQ hpQ) a r hr)
  · intro q hq a r hr
    have hpQ:p q∈Q:=(hp q hq).1
    apply R.relative _ (hQ hpQ) _ (hV _ hpQ).1
    · rw [(hV _ hpQ).2];exact hMX
    · exact hr
  · apply wwGlobal_dense_union l U Uc
    intro T hT
    obtain ⟨q,hq,hT⟩:=Finset.mem_biUnion.mp hT
    exact R.dense _ (hQ (hp q hq).1) T ((hV _ (hp q hq).1).1 hT)

end
end R532.OS29
