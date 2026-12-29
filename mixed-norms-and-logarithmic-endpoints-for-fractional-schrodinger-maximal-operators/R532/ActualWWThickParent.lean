module
public import R532.ActualWWLocalHighDimension

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

def wwParentNice {n m M:ℕ}{s A C:ℝ}(D:NiceConfig (n+m) s A C M)
    (q:GridPoint)(hq:q∈D.P.image (coarseLabel m)):NiceConfig (n+m) s A C M:=
  { P:=pointFiber m D.P q
    U:=(pointFiber m D.P q).biUnion D.rows
    rows:=D.rows
    P_pos:=pointFiber_nonempty m hq
    P_box:=fun p hp=>D.P_box p (Finset.mem_filter.mp hp).1
    row_sub:=fun p hp t ht=>Finset.mem_biUnion.mpr ⟨p,hp,ht⟩
    row_card:=fun p hp=>D.row_card p (Finset.mem_filter.mp hp).1
    row_nc:=fun p hp=>D.row_nc p (Finset.mem_filter.mp hp).1
    row_inc:=fun p hp=>D.row_inc p (Finset.mem_filter.mp hp).1 }

/-- In the high-dimensional suffix, every occupied line-parameter
parent has enough distinct actual shaded cells, via the true local
affine Furstenerberg lower bound. Fine original shade uniformity
then gives a genuine family of thick occupied coarse cells and
the exact fine count in each retained row's coarse child.
This is the finite grid form of WW Proposition 3.10 (3). -/
theorem actual_WW_thick_parent {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε):
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,
      ∀n m:ℕ,N₀ ≤ m → ∀s t A B C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 2 ≤ s+t → 1 ≤ A → 0 ≤ B → 0 ≤ C → C+4 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig (n+m) s A C M,
      (∀q∈D.P.image (coarseLabel m),pointNC (delta m) t B (localPoints m D.P q)) → 
      4*A*(Nat.log 2 M+1) ≤ (delta m)^(-a) → B*(Nat.log 2 M+1) ≤ (delta m)^(-a) → 
      branchUniformAt D.used m → (∀p∈D.P,branchUniformAt (D.rows p) m) → 
      ∀p∈D.P,∃K₁ K₂:Finset TubeLabel,K₂=(D.rows p).image (coarseLabel m) ∧ K₁.Nonempty ∧ 
       K₂⊆K₁ ∧ K₁⊆D.used.image (coarseLabel m) ∧ 
       (∀v∈K₁,incidence (delta n) (C+4) (coarseLabel m p) v) ∧ 
       (∀v∈K₁,(c/(2*(Nat.log 2 M+1)))*(delta m)^(-1+ε)*(M:ℝ) ≤ 
          ((pointFiber m D.used v).card:ℝ)*K₁.card) ∧ 
       ∀v∈K₂,(pointFiber m (D.rows p) v).card*K₂.card=M:=by
  obtain ⟨a,ha,H⟩:=actual_WW_local_high_dimension hs₀ hs₁ hε
  refine ⟨a,ha,?_⟩
  intro C₀ hC₀
  obtain ⟨c,hc,N,HN⟩:=H C₀ hC₀
  refine ⟨c,hc,N,?_⟩
  intro n m hm s t A B C hs hs1 ht ht2 hst hA hB hC hC₀' M hM D hNC hAa hBa hUE hRows p hp
  let q:=coarseLabel m p
  have hq:q∈D.P.image (coarseLabel m):=Finset.mem_image_of_mem _ hp
  let F:=wwParentNice D q hq
  have hLocal:∀r∈F.P,coarseLabel m r=q:=fun r hr=>(Finset.mem_filter.mp hr).2
  have hU:=HN n m hm q s t A B C hs hs1 ht ht2 hst hA hB hC₀' M hM F hLocal (hNC q hq) hAa hBa
  have hGain:(c/(2*(Nat.log 2 M+1)))*(delta m)^(-1+ε)*M ≤ (F.U.card:ℝ):=
    (le_div_iff₀ (by exact_mod_cast hM : 0 < (M:ℝ))).1 hU
  let K₁:=F.U.image (coarseLabel m)
  let K₂:=(D.rows p).image (coarseLabel m)
  have hpF:p∈F.P:=Finset.mem_filter.mpr ⟨hp,rfl⟩
  have hSub:F.U⊆D.used:=by
    intro v hv
    obtain ⟨r,hr,hvR⟩:=Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨r,(Finset.mem_filter.mp hr).1,hvR⟩
  have hSub1:K₁⊆D.used.image (coarseLabel m):=Finset.image_subset_image hSub
  have hK₂:K₂⊆K₁:=Finset.image_subset_image (F.row_sub p hpF)
  have hK₁:K₁.Nonempty:=by
    have hP0:(D.rows p).Nonempty:=Finset.card_pos.mp (by rwa [D.row_card p hp])
    exact hP0.image (coarseLabel m) |>.mono hK₂
  obtain ⟨b,hb,hbE⟩:=hUE
  have hSum:F.U.card ≤ K₁.card*b:=by
    rw [Finset.card_eq_sum_card_image (coarseLabel m) F.U]
    calc
      _ ≤ ∑v∈K₁,(pointFiber m D.used v).card:=Finset.sum_le_sum (fun v hv=>Finset.card_le_card (Finset.filter_subset_filter _ hSub))
      _=_:=Finset.sum_const_nat (fun v hv=>hbE v (hSub1 hv))
  obtain ⟨d,hd,hdR⟩:=hRows p hp
  have hCard:M=K₂.card*d:=by
    rw [←D.row_card p hp,Finset.card_eq_sum_card_image (coarseLabel m) (D.rows p)]
    exact Finset.sum_const_nat hdR
  refine ⟨K₁,K₂,rfl,hK₁,hK₂,hSub1,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨r,hr,huR⟩:=Finset.mem_biUnion.mp hu
    have H:=D.row_inc r (Finset.mem_filter.mp hr).1 u huR
    have hI:=coarse_incidence_general n m hC (D.P_box r (Finset.mem_filter.mp hr).1) H.2 H.1
    rw [(Finset.mem_filter.mp hr).2] at hI
    exact hI
  · intro v hv
    rw [hbE v (hSub1 hv)]
    exact hGain.trans (by exact_mod_cast (hSum.trans_eq (Nat.mul_comm _ _)))
  · intro v hv
    rw [hdR v hv,Nat.mul_comm];exact hCard.symm

end
end R532.OS29
