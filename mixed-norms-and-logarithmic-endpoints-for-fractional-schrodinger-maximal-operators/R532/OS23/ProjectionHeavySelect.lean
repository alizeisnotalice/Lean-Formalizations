module
public import R532.OS23.ProjectionHeavyGeometry

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem heavy_cell_sum {m:ℕ}{θ:ℝ}{F Q:Finset GridPoint}(hQ:Q⊆F):
    (Q.card:ℝ)=∑k∈F.image (heavyCellKey m θ),((heavyCell m θ Q k).card:ℝ):=by
  exact_mod_cast Finset.card_eq_sum_card_fiberwise (f:=heavyCellKey m θ) (s:=Q)
    (t:=F.image (heavyCellKey m θ)) (fun p hp=>Finset.mem_image_of_mem _ (hQ hp))

theorem projection_strip_partition {m:ℕ}{θ:ℝ}(F:Finset GridPoint)(a:ℤ):
    projectionCells (2*m) θ (stripPoints (2*m) m θ a F)=
      (projectionCells (2*m) θ F).filter (fun k=>k/gridBase m=a):=by
  ext k
  constructor
  · intro hk
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hk
    obtain ⟨hpF,hpa⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpF,(stripKey_eq_fine_parent m θ p).symm.trans hpa⟩
  · intro hk
    obtain ⟨hkF,hka⟩:=Finset.mem_filter.mp hk
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hkF
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(stripKey_eq_fine_parent m θ p).trans hka⟩,rfl⟩

theorem projection_strips_sum_le {m:ℕ}{θ:ℝ}(F:Finset GridPoint)(S:Finset ℤ):
    ∑a∈S,((projectionCells (2*m) θ (stripPoints (2*m) m θ a F)).card:ℝ)≤
      (projectionCells (2*m) θ F).card:=by
  simp only [projection_strip_partition]
  let G:=projectionCells (2*m) θ F
  have h:∑a∈S,((G.filter (fun k=>k/gridBase m=a)).card:ℝ) ≤ G.card:=by
    have hh:=Finset.card_eq_sum_card_image (fun k:ℤ=>k/gridBase m) G
    have he:∑a∈S,((G.filter (fun k=>k/gridBase m=a)).card:ℝ)=
        ∑a∈S∩G.image (fun k:ℤ=>k/gridBase m),((G.filter (fun k=>k/gridBase m=a)).card:ℝ):=by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro a ha hn
      have he:G.filter (fun k=>k/gridBase m=a)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hk':k/gridBase m∈G.image (fun k:ℤ=>k/gridBase m):=Finset.mem_image_of_mem _ (Finset.mem_filter.mp hk).1
        rw [(Finset.mem_filter.mp hk).2] at hk'
        exact hn (Finset.mem_inter.mpr ⟨ha,hk'⟩)
      rw [he,Finset.card_empty,Nat.cast_zero]
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _=>by positivity)).trans_eq (by exact_mod_cast hh.symm)
  exact h

/-- Actual heavy-cell deletion and one heavy strip, the quantitative
finite pigeonhole mechanism in (4.65)–(4.76). The sole supplied local
mass constraint is literal thin-tube multiplicity at the half scale. -/
theorem actual_heavy_strip {m:ℕ}{θ L R Amax η Qmax U:ℝ}
    (hL:0 < L)(hR:0 < R)(hAmax:0 < Amax)(hη:0 < η)
    (P F:Finset GridPoint)(hF:F⊆P)(hP:P.Nonempty)(E:Finset ℝ)(hE:E.Nonempty)
    (G:ℝ→Finset GridPoint)(hG:∀v∈E,G v⊆F)
    (hMass:∀v∈E,η*P.card ≤ (G v).card)
    (hLocal:∀p∈F,((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ) ≤ R)
    (hCells:((F.image (heavyCellKey m θ)).card:ℝ) ≤ Qmax)
    (hLight:Qmax*L ≤ η*P.card/2)
    (hProj:((projectionCells (2*m) θ F).card:ℝ) ≤ Amax)(hU:0 < U)
    (hUpper:∀a:ℤ,((stripPoints (2*m) m θ a F).card:ℝ) ≤ U):
    ∃K:Finset (GridPoint×ℤ),K⊆F.image (heavyCellKey m θ)∧
      ∃a:ℤ,∃E'⊆E,E'.Nonempty∧
      η*P.card*L/(4*Amax*R*U)*E.card≤E'.card∧
      ∀v∈E',η*P.card*L/(4*Amax*R)≤
        ((stripPoints (2*m) m θ a ((G v).filter (fun p=>heavyCellKey m θ p∈K))).card:ℝ) :=by
  let S:=F.image (heavyCellKey m θ)
  let w:=fun k:GridPoint×ℤ=>∑v∈E,((heavyCell m θ (G v) k).card:ℝ)
  let K:=S.filter (fun k=>L*E.card ≤ w k)
  let S':=K.image Prod.snd
  let G':=fun v=>(G v).filter (fun p=>heavyCellKey m θ p∈K)
  have hEp:0 < (E.card:ℝ):=by exact_mod_cast hE.card_pos
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hWsum:∑k∈S,w k=∑v∈E,((G v).card:ℝ):=by
    dsimp [w]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v hv=>(heavy_cell_sum (m:=m) (θ:=θ) (hG v hv)).symm
  have hWlow:η*P.card*E.card≤∑k∈S,w k:=by
    rw [hWsum]
    simpa [nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s:=E) (f:=fun _=>η*P.card) (g:=fun v=>((G v).card:ℝ)) hMass
  have hLightSum:∑k∈S.filter (fun k=>¬L*E.card ≤ w k),w k ≤ η*P.card/2*E.card:=by
    calc
      _ ≤ ∑k∈S.filter (fun k=>¬L*E.card ≤ w k),L*E.card:=Finset.sum_le_sum fun k hk=>(lt_of_not_ge (Finset.mem_filter.mp hk).2).le
      _ = ((S.filter (fun k=>¬L*E.card ≤ w k)).card:ℝ)*(L*E.card):=by simp [nsmul_eq_mul]
      _ ≤ Qmax*(L*E.card):=mul_le_mul_of_nonneg_right
        ((by exact_mod_cast Finset.card_filter_le _ _ : ((S.filter (fun k=>¬L*E.card ≤ w k)).card:ℝ) ≤ S.card).trans hCells) (by positivity)
      _ ≤ _:=by have hh:=mul_le_mul_of_nonneg_right hLight hEp.le;nlinarith
  have hHeavySum:η*P.card/2*E.card≤∑k∈K,w k:=by
    have hPart:=Finset.sum_filter_add_sum_filter_not S (fun k=>L*E.card ≤ w k) w
    change (∑k∈K,w k)+_ = _ at hPart
    linarith
  have hK0:K.Nonempty:=by
    by_contra! hK
    rw [hK,Finset.sum_empty] at hHeavySum
    exact (not_le_of_gt (by positivity : 0 < η*P.card/2*E.card)) hHeavySum
  have hS'0:S'.Nonempty:=hK0.image _
  have hKmass:∀k∈K,L ≤ ((heavyCell m θ F k).card:ℝ):=by
    intro k hk
    apply (mul_le_mul_iff_right₀ hEp).mp
    calc
      _ ≤ w k:=by simpa only [mul_comm] using (Finset.mem_filter.mp hk).2
      _ ≤ ∑v∈E,((heavyCell m θ F k).card:ℝ):=Finset.sum_le_sum fun v hv=>by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hG v hv))
      _ = _:=by simp [nsmul_eq_mul]
  have hSstrip:∀a∈S',L/R ≤ ((projectionCells (2*m) θ (stripPoints (2*m) m θ a F)).card:ℝ):=by
    intro a ha
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ha
    have hInner:heavyCell m θ F k⊆stripPoints (2*m) m θ k.2 F:=by
      intro p hp
      obtain ⟨hpF,hpk⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpF,congrArg Prod.snd hpk⟩
    exact (div_le_div_of_nonneg_right (hKmass k hk) hR.le).trans
      ((heavy_cell_projection_lower hF hR hLocal).trans (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hInner)))
  have hSBound:(S'.card:ℝ) ≤ Amax*R/L:=by
    have h: (S'.card:ℝ)*(L/R) ≤ Amax:=by
      calc
        _ = ∑a∈S',L/R:=by simp [nsmul_eq_mul]
        _ ≤ _:=Finset.sum_le_sum hSstrip
        _ ≤ _:=(projection_strips_sum_le F S').trans hProj
    apply (le_div_iff₀ hL).mpr
    have hh:= (mul_le_mul_iff_right₀ hR).mpr h
    field_simp [hR.ne'] at hh
    nlinarith
  have hG'sum:∑v∈E,((G' v).card:ℝ)=∑k∈K,w k:=by
    rw [show (∑v∈E,((G' v).card:ℝ))=∑v∈E,∑k∈K,((heavyCell m θ (G v) k).card:ℝ) by
      apply Finset.sum_congr rfl
      intro v hv
      have hMap:∀p∈G' v,heavyCellKey m θ p∈K:=fun p hp=>(Finset.mem_filter.mp hp).2
      have he:=Finset.card_eq_sum_card_fiberwise (f:=heavyCellKey m θ) (s:=G' v) (t:=K) hMap
      rw [he,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      apply congrArg Finset.card
      ext p
      simp only [G',heavyCell,Finset.mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hk⟩,h.2⟩⟩]
    exact Finset.sum_comm
  have hPartition:∀v∈E,((G' v).card:ℝ)=∑a∈S',((stripPoints (2*m) m θ a (G' v)).card:ℝ):=by
    intro v hv
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f:=stripKey (2*m) m θ) (s:=G' v) (t:=S')
      (fun p hp=>Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).2)
  obtain ⟨a,ha,hMax⟩:=S'.exists_max_image (fun a=>∑v∈E,((stripPoints (2*m) m θ a (G' v)).card:ℝ)) hS'0
  have hTotal:η*P.card/2*E.card ≤ (S'.card:ℝ)*(∑v∈E,((stripPoints (2*m) m θ a (G' v)).card:ℝ)):=
    hHeavySum.trans (by
      rw [←hG'sum]
      calc
        _ = ∑v∈E,∑a'∈S',((stripPoints (2*m) m θ a' (G' v)).card:ℝ):=Finset.sum_congr rfl hPartition
        _ = ∑a'∈S',∑v∈E,((stripPoints (2*m) m θ a' (G' v)).card:ℝ):=Finset.sum_comm
        _ ≤ ∑a'∈S',(∑v∈E,((stripPoints (2*m) m θ a (G' v)).card:ℝ)):=Finset.sum_le_sum hMax
        _ = _:=by simp [nsmul_eq_mul])
  let H:=η*P.card*L/(2*Amax*R)
  have hHp:0 < H:=by dsimp [H];positivity
  have hHMass:H*E.card≤∑v∈E,((stripPoints (2*m) m θ a (G' v)).card:ℝ):=by
    have hSpos:0 < Amax*R/L:=by positivity
    have hn:0≤∑v∈E,((stripPoints (2*m) m θ a (G' v)).card:ℝ):=Finset.sum_nonneg fun _ _=>by positivity
    have hh:=hTotal.trans (mul_le_mul_of_nonneg_right hSBound hn)
    apply (mul_le_mul_iff_left₀ hSpos).mp
    have he:Amax*R/L*(H*E.card)=η*P.card/2*E.card:=by dsimp [H];field_simp [hL.ne',hAmax.ne',hR.ne'] <;> ring
    rw [←he] at hh
    simpa only [mul_comm] using hh
  obtain ⟨E',hE',hE'0,hE'card,hRich⟩:=rich_points E hE (fun v=>((stripPoints (2*m) m θ a (G' v)).card:ℝ)) hHp hU
    (fun v hv=>⟨by positivity,(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans (hG v hv))) :
      ((stripPoints (2*m) m θ a (G' v)).card:ℝ)≤(stripPoints (2*m) m θ a F).card).trans (hUpper a)⟩) hHMass
  refine ⟨K,Finset.filter_subset _ _,a,E',hE',hE'0,?_,?_⟩
  · have he:H*E.card/(2*U)=η*P.card*L/(4*Amax*R*U)*E.card:=by dsimp [H];ring
    rwa [he] at hE'card
  · intro v hv
    exact (show η*P.card*L/(4*Amax*R)=H/2 by dsimp [H];ring).le.trans (hRich v hv)

end
end R532.OS23
