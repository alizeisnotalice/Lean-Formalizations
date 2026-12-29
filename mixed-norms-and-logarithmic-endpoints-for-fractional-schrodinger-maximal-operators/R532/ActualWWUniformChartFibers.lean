module
public import R532.ActualWWLocalUniformRefinement

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual uniform local physical line-segment fibers. Equalize
the number of original line labels per chart segment, then
uniformize the chart segments and lift the entire retained
fiber. The enumeration is injective and surjective on each
fiber, providing genuine disjoint layers. -/
theorem ww_actual_uniform_chart_fibers (w N:ℕ)(P:Finset GridPoint)(hP:P.Nonempty)
    (f:GridPoint→GridPoint):
    ∃R⊆P,R.Nonempty∧∃μ:ℕ,0<μ∧∃Q:Finset GridPoint,
      Q=R.image f ∧ Q.Nonempty∧ (∀j≤N,branchUniformAt Q (w*j))∧
      P.card≤2*(Nat.log 2 P.card+1)*(2*(2*w+1))^N*R.card∧
      (∀q∈Q,(R.filter (fun p=>f p=q)).card=μ)∧
      ∃g:GridPoint→Fin μ→GridPoint,
        (∀q∈Q,∀j:Fin μ,g q j∈R ∧ f (g q j)=q)∧
        (∀q∈Q,Function.Injective (g q))∧
        ∀p∈R,∃j:Fin μ,g (f p) j=p:=by
  classical
  obtain ⟨P₀,hP₀,k,hk,hRet,hFib⟩:=ww_uniform_fiber_dyadic P f P.card (fun _ _=>Finset.card_filter_le _ _)
  let μ:=2^k
  have hμ:0 < μ:=by dsimp[μ];positivity
  have hP₀pos:P₀.Nonempty:=Finset.card_pos.mp (by
    by_contra! h
    rw[show P₀.card=0 by omega,mul_zero] at hRet
    exact (not_lt_of_ge hRet) (Finset.card_pos.mpr hP))
  obtain ⟨Q,hQ,hQpos,hQRet,hQUni⟩:=actual_branch_uniform_tree w N (P₀.image f) (hP₀pos.image _)
  let R:=P₀.filter (fun p=>f p∈Q)
  have hRImage:R.image f=Q:=by
    ext q;constructor
    · intro hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq;exact (Finset.mem_filter.mp hp).2
    · intro hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hQ hq)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hq⟩)
  have hRpos:R.Nonempty:=Finset.Nonempty.of_image (by rwa[hRImage])
  have hRFib:∀q∈Q,(R.filter (fun p=>f p=q)).card=μ:=by
    intro q hq
    have he:R.filter (fun p=>f p=q)=P₀.filter (fun p=>f p=q):=by
      ext p;simp only [R,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hp,he⟩;exact ⟨⟨hp,he.symm ▸ hq⟩,he⟩
    rw[he];exact hFib q (hQ hq)
  have hRC:R.card=Q.card*μ:=by
    rw[Finset.card_eq_sum_card_image f R,hRImage]
    exact Finset.sum_const_nat hRFib
  have hPCard:P₀.card=(P₀.image f).card*μ:=by
    rw[Finset.card_eq_sum_card_image f P₀]
    exact Finset.sum_const_nat hFib
  have hLoss:P.card≤2*(Nat.log 2 P.card+1)*(2*(2*w+1))^N*R.card:=by
    have h1:P₀.card≤(2*(2*w+1))^N*R.card:=by
      rw[hPCard,hRC,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right μ hQRet
    exact hRet.trans ((Nat.mul_le_mul_left _ h1).trans_eq (by ring))
  let E:=fun q=>R.filter (fun p=>f p=q)
  have hEnum:∀q∈Q,∃g:Fin μ→GridPoint,(∀j:Fin μ,g j∈E q)∧Function.Injective g∧∀p∈E q,∃j,g j=p:=by
    intro q hq
    have hCard:Fintype.card (↥(E q))=μ:=by simpa only [Fintype.card_coe] using hRFib q hq
    let e:Fintype.card (↥(E q))=μ:=hCard
    let e':(↥(E q))≃Fin μ:=Fintype.equivFinOfCardEq e
    let g:=fun j:Fin μ=>(e'.symm j).val
    refine ⟨g,fun j=>(e'.symm j).property,?_,?_⟩
    · intro i j he
      exact e'.symm.injective (Subtype.ext he)
    · intro p hp
      refine ⟨e' ⟨p,hp⟩,?_⟩
      simp[g]
  let g:=fun q:GridPoint=>if hq:q∈Q then (hEnum q hq).choose else fun _=>0
  have hg:∀q∈Q,(∀j:Fin μ,g q j∈E q)∧Function.Injective (g q)∧∀p∈E q,∃j,g q j=p:=by
    intro q hq;dsimp[g];rw[dif_pos hq];exact (hEnum q hq).choose_spec
  refine ⟨R,(Finset.filter_subset _ _).trans hP₀,hRpos,μ,hμ,Q,hRImage.symm,hQpos,hQUni,hLoss,hRFib,g,?_,?_,?_⟩
  · intro q hq j
    exact Finset.mem_filter.mp ((hg q hq).1 j)
  · intro q hq;exact (hg q hq).2.1
  · intro p hp
    have hq:f p∈Q:=by rw[←hRImage];exact Finset.mem_image_of_mem _ hp
    exact (hg (f p) hq).2.2 p (Finset.mem_filter.mpr ⟨hp,rfl⟩)

end
end R532.OS29
