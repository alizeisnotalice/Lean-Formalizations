module
public import R532.ActualWWPhysicalFrameProducer

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- True global broad family is prepared for every actual local
layer and the genuine three-way dichotomy. Explicit scalar budget
receives only the finite geometric losses; the cover assumption is
deduced from actual original partner lines. -/
theorem ww_actual_broad_prepare {s₀ ν ηcap:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hν:0 < ν)(hCap:0 < ηcap):
    ∃η:ℝ,0 < η ∧ η ≤ ηcap ∧ η ≤ 1 ∧ ∀ξ:ℝ,0 < ξ → ∃w₀:ℕ,
    ∀w≥w₀,∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c∧∃N₀:ℕ,
    ∀l n N k:ℕ,N₀ ≤ N → n+w=w*N → 0 < k → 
    ∀(P:Finset GridPoint)(Y:GridPoint → Finset TubeLabel)(s A C L t α:ℝ),
      s₀ ≤ s → s ≤ 1 → 0 ≤ C → (C+2)*(2:ℝ)^w+2 ≤ C₀ → 1 ≤ A → 1 ≤ L → 0 ≤ t → t ≤ 2 → 
      0 < α → α ≤ 1 → 16*delta (n+3) ≤ α → 
      ∀G:WWGlobalCellFrame l n w N k P Y s A C,
      ∀B:Finset (wwPhysicalCells n P Y),
      (∀Q∈B,∃p∈(G.F Q).R,∃S⊆(G.F Q).Z p,S.Nonempty∧(k:ℝ) ≤ 4*S.card∧
        ∀T∈S,∃q∈(G.F Q).R,T∈(G.F Q).Z q∧α ≤ |gridY (delta (l+n)) q-gridY (delta (l+n)) p|) → 
      (∀Q∈B,wwLocalRefinementLoss w N ξ (G.F Q).Ls ≤ L) → 
      A*L ≤ (delta (n+w))^(-η) → L*(delta (n+w))^(-s+η) ≤ k → (k:ℝ) ≤ (delta (n+w))^(-s-η) → 
      L*(delta (n+w))^η*(4*A)*((2+4*((C+2)*(2:ℝ)^w))/(α/16))^s ≤ 1 → 
      Nonempty (WWGlobalTaggedFrame G B η L ν c t):=by
  obtain ⟨η,hη,hηcap,hη1,Htag⟩:=ww_actual_tag_local_layers hs₀ hs₁ hν hCap
  refine ⟨η,hη,hηcap,hη1,?_⟩
  intro ξ hξ
  obtain ⟨w₁,Hprep⟩:=ww_actual_local_layer_prep hξ
  refine ⟨max 3 w₁,?_⟩
  intro w hw C₀ hC₀
  have hw3:3 ≤ w:=(le_max_left _ _).trans hw
  obtain ⟨c,hc,N₀,HT⟩:=Htag w (by omega) C₀ hC₀
  refine ⟨c,hc,N₀,?_⟩
  intro l n N k hN hTot hk P Y s A C L t α hs hs1 hC hC₀' hA hL ht ht2 hα hα1 hαsep G B hB hLoss hCoeff hMlow hMhi hCoverBudget
  have hPos:0 < (2+4*((C+2)*(2:ℝ)^w))/(α/16):=by positivity
  have hs0:0 ≤ s:=hs₀.le.trans hs
  have H:∀i:WWBroadIndex G B,Nonempty (WWLocalLayerTagged (G.F i.1.val) i.2 η L ν c t):=by
    intro i
    let Q:=i.1.val
    let F:=G.F Q
    obtain ⟨p,hp,S,hS,hSpos,hSm,hPartner⟩:=hB Q i.1.property
    have hQ:∀p∈F.R,∀T∈F.Z p,coarseLabel n T=Q.val:=fun p hp T hT=>(Finset.mem_filter.mp (F.Z_sub p hp hT)).2
    have HCov:=ww_actual_local_cell_broad_cover F hw3 hC hs0 (zero_lt_one.trans_le hA) (by norm_num:1 ≤ (4:ℝ)) hα hα1 hαsep hQ
      p hp S hSpos hS hSm hPartner
    have hCover:∀j ≤ N,L*((delta (w*j))^(-s)*(delta (n+w))^η)  ≤  ((F.Ls.image (coarseLabel (n+w-w*j))).card:ℝ):=by
      intro j hj
      have hle:w*j ≤ n+w:=by rw[hTot];exact Nat.mul_le_mul_left w hj
      have H':=HCov (w*j) (n+w-w*j) (by omega)
      let g:= (A*4)*((2+4*((C+2)*(2:ℝ)^w))/(α/16))^s
      have hEq: (A*4)*((2+4*((C+2)*(2:ℝ)^w))*delta (w*j)/(α/16))^s=
        g*(delta (w*j))^s:=by
        rw[show (2+4*((C+2)*(2:ℝ)^w))*delta (w*j)/(α/16)=(2+4*((C+2)*(2:ℝ)^w))/(α/16)*delta (w*j) by ring,
          Real.mul_rpow hPos.le (delta_pos _).le]
        dsimp[g];ring
      rw[mul_assoc,hEq] at H'
      have hG0:0 < g:=mul_pos (by positivity) (Real.rpow_pos_of_pos hPos _)
      have hGP:0 < (delta (w*j))^s:=Real.rpow_pos_of_pos (delta_pos _) _
      have hBnd:L*(delta (n+w))^η*g ≤ 1:=by dsimp[g];convert hCoverBudget using 1 <;> ring
      apply (le_of_mul_le_mul_right ?_ (mul_pos hG0 hGP))
      calc
        _=L*(delta (n+w))^η*g:=by
          rw[Real.rpow_neg (delta_pos _).le];field_simp [hGP.ne'] <;> ring
        _ ≤ 1:=hBnd
        _ ≤ _:=H'.trans_eq (by ring)
    obtain ⟨W⟩:=Hprep w ((le_max_right _ _).trans hw) l n N k hTot hk Q.val
      (wwPhysicalCellPoints n P Y Q.val) (wwPhysicalCellRow n Y Q.val) s A C η L (zero_le_one.trans hA) (zero_le_one.trans hL)
      F (hLoss Q i.1.property) hCoeff hMlow hMhi hCover (fun p hp T hT=>ww_paddedTube_box n w hw3 T) i.2
    exact HT l n N k hN hTot hk Q.val _ _ s A C L t hs hs1 hC hC₀' (zero_le_one.trans hL) ht ht2 F i.2 W
  exact ⟨⟨fun i=>(H i).some⟩⟩

end
end R532.OS29
