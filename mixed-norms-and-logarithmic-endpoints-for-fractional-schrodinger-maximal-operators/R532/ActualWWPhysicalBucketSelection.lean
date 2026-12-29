module
public import R532.ActualWWStepOneLift

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Refine a true shade row on the horizontal-parent scale by
retaining exactly one actual physical cell per occupied horizontal
parent, keeping the largest original fine fiber. All occupied rows
keep a fixed fraction of their genuine mass; each occupied physical
cell then contains the desired fraction of the common fine leaves. -/
theorem ww_actual_physical_bucket_selection (n l:ℕ){C K L:ℝ}(hC:0 ≤ C)(hK:0 < K)(hL:0 ≤ L)
    (p:GridPoint)(hp:inBox (n+l) p)(V:Finset TubeLabel)
    (hI:∀T∈V,incidence (delta (n+l)) C p T ∧ |gridX (delta (n+l)) T| ≤ 1)
    (hFine:∀T∈V,K ≤ L*(((V.filter (fun U=>(coarseLabel l U).1=(coarseLabel l T).1)).card:ℝ))):
    ∃Y⊆V,(V.card:ℝ) ≤ (2*C+9)*Y.card ∧
      ∀T∈Y,K ≤ L*(2*C+9)*(((Y.filter (fun U=>coarseLabel l U=coarseLabel l T)).card:ℝ)):=by
  classical
  by_cases hV:V.Nonempty
  · let f:=coarseLabel l
    obtain ⟨W,hW,hWN,hWpr,hWCard,hWInj,hWFib⟩:=ww_actual_coarse_shade_representatives (delta_pos n)
      (show 0 ≤ C+4 by linarith) (coarseLabel l p) V f hV (fun T hT=>
        coarse_incidence_general n l hC hp (hI T hT).2 (hI T hT).1)
    let Y:=V.filter (fun T=>f T∈W)
    have hYsub:Y⊆V:=Finset.filter_subset _ _
    have hYF:∀T∈W,(Y.filter (fun U=>f U=T))=V.filter (fun U=>f U=T):=by
      intro T hT
      ext U;simp only [Y,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hU,he⟩;exact ⟨⟨hU,he.symm ▸ hT⟩,he⟩
    have hYIm:Y.image f=W:=by
      ext T;constructor
      · intro hT;obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT;exact (Finset.mem_filter.mp hU).2
      · intro hT;obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp (hW hT)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hU,hT⟩)
    let X:=(V.image f).image Prod.fst
    let g:=fun T:TubeLabel=>(f T).1
    have hX:V.image g=X:=by dsimp[g,X];rw[Finset.image_image];rfl
    have hChoose:∀a∈X,∃T∈W,T.1=a:=by
      intro a ha;change a∈(V.image f).image Prod.fst at ha;rw[←hWpr] at ha
      exact Finset.mem_image.mp ha
    let s:=fun a:ℤ=>if ha:a∈X then (hChoose a ha).choose else 0
    have hS:∀a∈X,s a∈W∧(s a).1=a:=by
      intro a ha;dsimp[s];rw[dif_pos ha];exact (hChoose a ha).choose_spec
    have hSImg:X.image s=W:=by
      ext T;constructor
      · intro hT
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT
        exact (hS a ha).1
      · intro hT
        have ha:T.1∈X:=by change T.1∈(V.image f).image Prod.fst;rw[←hWpr];exact Finset.mem_image_of_mem _ hT
        have hEq:s T.1=T:=hWInj (hS _ ha).1 hT (hS _ ha).2
        exact Finset.mem_image.mpr ⟨T.1,ha,hEq⟩
    have hSInj:Set.InjOn s (↑X:Set ℤ):=by
      intro a ha b hb he
      have h:=congrArg Prod.fst he
      rwa[(hS a ha).2,(hS b hb).2] at h
    have hSum:∑a∈X,(((Y.filter (fun U=>f U=s a)).card:ℝ))=(Y.card:ℝ):=by
      calc
        _=∑T∈W,(((Y.filter (fun U=>f U=T)).card:ℝ)):=by
          rw[←hSImg,Finset.sum_image hSInj]
        _=_:=by rw[←hYIm,←Nat.cast_sum,←Finset.card_eq_sum_card_image f Y]
    refine ⟨Y,hYsub,?_,?_⟩
    · calc
        _=∑a∈X,(((V.filter (fun U=>g U=a)).card:ℝ)):=by rw[←hX,←Nat.cast_sum];exact_mod_cast Finset.card_eq_sum_card_image g V
        _ ≤ ∑a∈X,(2*C+9)*(((Y.filter (fun U=>f U=s a)).card:ℝ)):=by
          apply Finset.sum_le_sum
          intro a ha
          have H:=hWFib (s a) (hS a ha).1
          rw[(hS a ha).2] at H
          rw[hYF (s a) (hS a ha).1]
          simpa only [g,show 2*(C+4)+1=2*C+9 by ring] using H
        _=(2*C+9)*Y.card:=by rw[←Finset.mul_sum,hSum]
    · intro T hT
      obtain ⟨hT,hTW⟩:=Finset.mem_filter.mp hT
      have HF:=hFine T hT
      have H:=hWFib (f T) hTW
      rw[←hYF (f T) hTW] at H
      exact HF.trans ((mul_le_mul_of_nonneg_left H hL).trans_eq (by
        change L*((2*(C+4)+1)*((Y.filter (fun U=>f U=f T)).card:ℝ))=
          L*(2*C+9)*((Y.filter (fun U=>f U=f T)).card:ℝ)
        ring))
  · refine ⟨∅,Finset.empty_subset _,?_,by simp⟩
    rw[Finset.not_nonempty_iff_eq_empty.mp hV,Finset.card_empty,Nat.cast_zero,mul_zero]

end
end R532.OS29
