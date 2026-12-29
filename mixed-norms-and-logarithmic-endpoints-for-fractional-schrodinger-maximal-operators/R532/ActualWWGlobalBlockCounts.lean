module
public import R532.ActualWWGlobalCoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Each actual physical parent along one near line has bounded
intercept multiplicity, and each represented horizontal column
corresponds to the full fixed number of original fine leaves. -/
theorem wwGlobal_coarse_count_full_fibres (n m k:ℕ){C:ℝ}(hC:0≤C)(hk:0<k)
    (p:GridPoint)(F Q U:Finset TubeLabel)
    (hF:F⊆U)(hQ:Q⊆F.image (coarseLabel m))
    (hNear:∀q∈Q,incidence (delta n) C p q)
    (hUniform:∀a∈wwGlobalParentSlopes m F,(F.filter (fun T=>(coarseLabel m T).1=a)).card=k)
    (a r:ℝ)(hr:delta n≤r):
    (k:ℝ)*((Q.filter (fun T=>|gridX (delta n) T-a|≤r)).card:ℝ)≤
      (2*C+1)*((U.filter (fun T=>|gridX (delta (n+m)) T-a|≤2*r)).card:ℝ):=by
  let D:=delta n; let d:=delta (n+m)
  let V:=Q.filter (fun T=>|gridX D T-a|≤r)
  let A:=V.image Prod.fst
  let B:=F.filter (fun T=>(coarseLabel m T).1∈A)
  have hA:∀i∈A,i∈wwGlobalParentSlopes m F:=by
    intro i hi
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨t,ht,ht'⟩:=Finset.mem_image.mp (hQ (Finset.mem_filter.mp hT).1)
    exact Finset.mem_image.mpr ⟨t,ht,congrArg Prod.fst ht'⟩
  have hBimg:wwGlobalParentSlopes m B=A:=by
    ext i;constructor
    · intro hi;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hi;exact (Finset.mem_filter.mp hT).2
    · intro hi;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp (hA i hi)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT,hi⟩)
  have hBcard:B.card=A.card*k:=by
    rw [Finset.card_eq_sum_card_image (fun T:TubeLabel=>(coarseLabel m T).1) B]
    change ∑i∈wwGlobalParentSlopes m B,(B.filter (fun T=>(coarseLabel m T).1=i)).card=_
    rw [hBimg]
    apply Finset.sum_const_nat
    intro i hi
    have H:B.filter (fun T=>(coarseLabel m T).1=i)=F.filter (fun T=>(coarseLabel m T).1=i):=by
      ext T;simp only [B,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hT,he⟩;exact ⟨⟨hT,he.symm ▸ hi⟩,he⟩
    rw [H];exact hUniform i (hA i hi)
  have hBsub:B⊆U.filter (fun T=>|gridX d T-a|≤2*r):=by
    intro T hT
    obtain ⟨ht,hi⟩:=Finset.mem_filter.mp hT
    obtain ⟨v,hv,hEq⟩:=Finset.mem_image.mp hi
    have H:|gridX D (coarseLabel m T)-a|≤r:=by
      have hVr:|gridX D v-a|≤r:=(Finset.mem_filter.mp hv).2
      simpa [gridX,hEq] using hVr
    have hOff:=offsets_general n m T
    exact Finset.mem_filter.mpr ⟨hF ht,abs_le.mpr ⟨by linarith [hOff.1,(abs_le.mp H).1,delta_pos n],
      by linarith [hOff.2.1,(abs_le.mp H).2]⟩⟩
  have hVcard:(V.card:ℝ)≤(2*C+1)*A.card:=by
    rw [Finset.card_eq_sum_card_image Prod.fst V,Nat.cast_sum]
    calc
      _≤∑i∈A,(2*C+1):=Finset.sum_le_sum (fun i _=>tube_intercept_count (delta_pos _) hC p i V
        (fun T hT=>hNear T (Finset.mem_filter.mp hT).1))
      _=_:=by simp [mul_comm];ring
  have hBreal:(B.card:ℝ)=(A.card:ℝ)*k:=by exact_mod_cast hBcard
  have hBbound:(B.card:ℝ)≤((U.filter (fun T=>|gridX d T-a|≤2*r)).card:ℝ):=by exact_mod_cast Finset.card_le_card hBsub
  calc
    _≤(k:ℝ)*((2*C+1)*A.card):=mul_le_mul_of_nonneg_left hVcard (Nat.cast_nonneg _)
    _=(2*C+1)*B.card:=by rw [hBreal];ring
    _≤_:=mul_le_mul_of_nonneg_left hBbound (by linarith)

/-- Literal finite union of selected coarse rows over parent cells.
The cells arising from different parents are disjoint, because the
coarse parent label is a fixed actual function. -/
theorem wwGlobal_nested_cells_card (j:ℕ)(Q:Finset TubeLabel)(W:TubeLabel→Finset TubeLabel)
    (hP:∀q∈Q,∀v∈W q,coarseLabel j v=q):
    (Q.biUnion W).card=∑q∈Q,(W q).card:=by
  apply Finset.card_biUnion
  intro q hq q' hq' hne
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  exact hne ((hP q hq v hv).symm.trans (hP q' hq' v hv'))

theorem wwGlobal_nested_window {n j:ℕ}(Q:Finset TubeLabel)(W:TubeLabel→Finset TubeLabel)
    (hP:∀q∈Q,∀v∈W q,coarseLabel j v=q)(a r:ℝ):
    (Q.biUnion W).filter (fun v=>|gridX (delta (n+j)) v-a|≤r)⊆
      (Q.filter (fun q=>|gridX (delta n) q-a|≤r+delta n)).biUnion
        (fun q=>(W q).filter (fun v=>|gridX (delta (n+j)) v-a|≤r)):=by
  intro v hv
  obtain ⟨hvW,hvr⟩:=Finset.mem_filter.mp hv
  obtain ⟨q,hq,hvQ⟩:=Finset.mem_biUnion.mp hvW
  have hOff:=offsets_general n j v
  rw [hP q hq v hvQ] at hOff
  have hqr:|gridX (delta n) q-a|≤r+delta n:=by
    apply abs_le.mpr
    exact ⟨by linarith [hOff.2.1,(abs_le.mp hvr).1],by linarith [hOff.1,(abs_le.mp hvr).2,delta_pos n]⟩
  exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hqr⟩,Finset.mem_filter.mpr ⟨hvQ,hvr⟩⟩

theorem wwGlobal_nested_window_large {n j:ℕ}(Q:Finset TubeLabel)(W:TubeLabel→Finset TubeLabel){d₁:ℝ}
    (hP:∀q∈Q,∀v∈W q,coarseLabel j v=q)(hW:∀q∈Q,((W q).card:ℝ)≤d₁)(a r:ℝ):
    (((Q.biUnion W).filter (fun v=>|gridX (delta (n+j)) v-a|≤r)).card:ℝ)≤
      d₁*((Q.filter (fun q=>|gridX (delta n) q-a|≤r+delta n)).card:ℝ):=by
  let Q' := Q.filter (fun q=>|gridX (delta n) q-a|≤r+delta n)
  have hSub:=wwGlobal_nested_window (n:=n) Q W hP a r
  calc
    _≤((Q'.biUnion (fun q=>(W q).filter (fun v=>|gridX (delta (n+j)) v-a|≤r))).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _≤∑q∈Q',(((W q).filter (fun v=>|gridX (delta (n+j)) v-a|≤r)).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _≤∑q∈Q',d₁:=Finset.sum_le_sum (fun q hq=>(by exact_mod_cast Finset.card_filter_le (W q) (fun v=>|gridX (delta (n+j)) v-a|≤r) : (((W q).filter (fun v=>|gridX (delta (n+j)) v-a|≤r)).card:ℝ)≤(W q).card).trans (hW q (Finset.mem_filter.mp hq).1))
    _=_:=by simp [Q',mul_comm]

end
end R532.OS29
