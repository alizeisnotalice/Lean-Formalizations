module
public import R532.OS23.RegularLocal

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

def coarseTubeStrip (m:ℕ)(θ W:ℝ)(P:Finset GridPoint)(p:GridPoint):Finset GridPoint:=
    (P.image (coarseLabel m)).filter (fun q=>|regularProjection m θ q-regularProjection (2*m) θ p|≤W*delta m)

theorem projection_coarse_error {m:ℕ}{θ:ℝ}(hθ:|θ|≤1)(p:GridPoint):
    |regularProjection (2*m) θ p-regularProjection m θ (coarseLabel m p)|≤2*delta m:=by
  have h:=offsets_general m m p
  rw [show m+m=2*m by omega] at h
  have hx:|gridX (delta (2*m)) p-gridX (delta m) (coarseLabel m p)|≤delta m:=by rw [abs_of_nonneg h.1];exact h.2.1.le
  have hy:|gridY (delta (2*m)) p-gridY (delta m) (coarseLabel m p)|≤delta m:=by rw [abs_of_nonneg h.2.2.1];exact h.2.2.2.le
  unfold regularProjection
  rw [show θ*gridX (delta (2*m)) p+gridY (delta (2*m)) p-(θ*gridX (delta m) (coarseLabel m p)+gridY (delta m) (coarseLabel m p))=
      θ*(gridX (delta (2*m)) p-gridX (delta m) (coarseLabel m p))+
      (gridY (delta (2*m)) p-gridY (delta m) (coarseLabel m p)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul hθ hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]

theorem same_strip_projection_bound {m:ℕ}{θ₀ θ:ℝ}{p q:GridPoint}
    (hp:inBox (2*m) p)(hq:inBox (2*m) q)(hθ:|θ-θ₀|≤delta m)
    (h:stripKey (2*m) m θ₀ p=stripKey (2*m) m θ₀ q):
    |regularProjection (2*m) θ q-regularProjection (2*m) θ p|≤2*delta m:=by
  have hδ:=delta_pos m
  have hpF:=R532.spFloor_error hδ (regularProjection (2*m) θ₀ p)
  have hqF:=R532.spFloor_error hδ (regularProjection (2*m) θ₀ q)
  change delta m*(stripKey (2*m) m θ₀ p:ℝ) ≤ regularProjection (2*m) θ₀ p∧
      regularProjection (2*m) θ₀ p < delta m*((stripKey (2*m) m θ₀ p:ℝ)+1) at hpF
  change delta m*(stripKey (2*m) m θ₀ q:ℝ) ≤ regularProjection (2*m) θ₀ q∧
      regularProjection (2*m) θ₀ q < delta m*((stripKey (2*m) m θ₀ q:ℝ)+1) at hqF
  rw [h] at hpF
  have h1:|regularProjection (2*m) θ₀ q-regularProjection (2*m) θ₀ p|≤delta m:=abs_le.mpr ⟨by linarith [hpF.2,hqF.1],by linarith [hpF.1,hqF.2]⟩
  have h2:|gridX (delta (2*m)) q-gridX (delta (2*m)) p|≤1:=max_le_iff.mp (box_dist_le_one hq hp) |>.1
  unfold regularProjection at *
  rw [show θ*gridX (delta (2*m)) q+gridY (delta (2*m)) q-(θ*gridX (delta (2*m)) p+gridY (delta (2*m)) p)=
      (θ₀*gridX (delta (2*m)) q+gridY (delta (2*m)) q-(θ₀*gridX (delta (2*m)) p+gridY (delta (2*m)) p))+
      (θ-θ₀)*(gridX (delta (2*m)) q-gridX (delta (2*m)) p) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul hθ h2 (abs_nonneg _) hδ.le]

theorem coarseTubeStrip_capture {m:ℕ}{θ₀ θ W:ℝ}{P:Finset GridPoint}{p q z:GridPoint}
    (hW:0 ≤ W)(hθ:|θ|≤1)(hθclose:|θ-θ₀|≤delta m)(hp:inBox (2*m) p)(hq:inBox (2*m) q)
    (hKey:stripKey (2*m) m θ₀ p=stripKey (2*m) m θ₀ q)
    (hz: z∈projectionNear (2*m) θ W P q):
    coarseLabel m z∈coarseTubeStrip m θ (W+4) P p:=by
  obtain ⟨hzP,hzNear⟩:=Finset.mem_filter.mp hz
  have h1:=projection_coarse_error (m:=m) hθ z
  have h2:=same_strip_projection_bound hp hq hθclose hKey
  have hD:delta (2*m) ≤ delta m:=by rw [show 2*m=m+m by omega];exact delta_add_le_left m m
  have h3:|regularProjection (2*m) θ z-regularProjection (2*m) θ q|≤W*delta m:=
    hzNear.trans (mul_le_mul_of_nonneg_left hD hW)
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hzP,?_⟩
  have he:=abs_sub_le (regularProjection m θ (coarseLabel m z)) (regularProjection (2*m) θ z) (regularProjection (2*m) θ p)
  rw [abs_sub_comm (regularProjection m θ (coarseLabel m z)) (regularProjection (2*m) θ z)] at he
  have he':=abs_sub_le (regularProjection (2*m) θ z) (regularProjection (2*m) θ q) (regularProjection (2*m) θ p)
  linarith only [he,he',h1,h2,h3]

theorem actual_pool_mass {n m:ℕ}{t K:ℝ}{P Q:Finset GridPoint}
    (h:regularCover (n+m) t K P)(hK:0 ≤ K):
    ((P.filter (fun p=>coarseLabel m p∈Q)).card:ℝ) ≤ Q.card*(K*(delta m)^(-t)):=by
  let G:=P.filter (fun p=>coarseLabel m p∈Q)
  have hSub:G.image (coarseLabel m)⊆Q:=by
    intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq;exact (Finset.mem_filter.mp hp).2
  have hFiber:∀q∈G.image (coarseLabel m),((pointFiber m G q).card:ℝ) ≤ K*(delta m)^(-t):=by
    intro q hq
    have hh:=regular_cover_fiber (j:=n) (Nat.le_add_right n m) h q
    rw [show n+m-n=m by omega] at hh
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) :
      ((pointFiber m G q).card:ℝ) ≤ (pointFiber m P q).card).trans hh
  change (G.card:ℝ) ≤ _
  rw [←pointFiber_card_sum m G]
  calc
    _ ≤ ∑q∈G.image (coarseLabel m),K*(delta m)^(-t):=Finset.sum_le_sum hFiber
    _ = ((G.image (coarseLabel m)).card:ℝ)*(K*(delta m)^(-t)):=by simp [nsmul_eq_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSub) (by positivity [Real.rpow_nonneg (delta_pos m).le (-t)])

/-- Actual OS23 Lemma 4.59 geometry at the half scale. A high
fine multiplicity set in one strip with a genuinely bounded
coarse occupied strip has small projected covering number. -/
theorem projection_strip_upper {m:ℕ}{θ₀ θ W M t K H:ℝ}{a:ℤ}{P G:Finset GridPoint}
    (hW:0 ≤ W)(hM:0 < M)(hK:0 ≤ K)(hH:0 ≤ H)(hθ:|θ|≤1)(hClose:|θ-θ₀|≤delta m)
    (hBox:∀p∈P,inBox (2*m) p)(hReg:regularCover (2*m) t K P)
    (hG:G⊆stripPoints (2*m) m θ₀ a P)
    (hHigh:G⊆projectionHigh (2*m) θ W M P)
    (hCoarse:∀p∈G,((coarseTubeStrip m θ (W+4) P p).card:ℝ) ≤ H):
    ((projectionCells (2*m) θ G).card:ℝ) ≤ (2*W+3)*H*K*(delta m)^(-t)/M:=by
  by_cases hG0:G.Nonempty
  · obtain ⟨p,hp⟩:=hG0
    let Q:=coarseTubeStrip m θ (W+4) P p
    let S:=P.filter (fun q=>coarseLabel m q∈Q)
    have hContain:∀q∈G,projectionNear (2*m) θ W P q⊆S:=by
      intro q hq v hv
      obtain ⟨hpP,hpK⟩:=Finset.mem_filter.mp (hG hp)
      obtain ⟨hqP,hqK⟩:=Finset.mem_filter.mp (hG hq)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
        coarseTubeStrip_capture hW hθ hClose (hBox p hpP) (hBox q hqP) (hpK.trans hqK.symm) hv⟩
    have hGS:G⊆projectionHigh (2*m) θ W M S:=by
      intro q hq
      have hqP: q∈P:=(Finset.mem_filter.mp (hG hq)).1
      have hqNear:q∈projectionNear (2*m) θ W P q:=Finset.mem_filter.mpr ⟨hqP,by simp;positivity [delta_pos (2*m)]⟩
      have hEq:projectionNear (2*m) θ W S q=projectionNear (2*m) θ W P q:=by
        ext v;simp only [projectionNear,Finset.mem_filter]
        constructor
        · exact fun hv=>⟨(Finset.mem_filter.mp hv.1).1,hv.2⟩
        · exact fun hv=>⟨hContain q hq (Finset.mem_filter.mpr hv),hv.2⟩
      refine Finset.mem_filter.mpr ⟨hContain q hq hqNear,?_⟩
      rw [hEq]
      exact (Finset.mem_filter.mp (hHigh hq)).2
    have hMass: (S.card:ℝ) ≤ H*(K*(delta m)^(-t)):=by
      have hh:=actual_pool_mass (n:=m) (m:=m) (Q:=Q) (by simpa [two_mul] using hReg) hK
      exact hh.trans (mul_le_mul_of_nonneg_right (hCoarse p hp) (by positivity [Real.rpow_nonneg (delta_pos m).le (-t)]))
    calc
      _ ≤ ((projectionCells (2*m) θ (projectionHigh (2*m) θ W M S)).card:ℝ):=by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hGS)
      _ ≤ (2*W+3)*S.card/M:=high_projection_upper hW hM S
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ hM.le
        exact (mul_le_mul_of_nonneg_left hMass (by linarith)).trans_eq (by ring)
  · have he:G=∅:=Finset.not_nonempty_iff_eq_empty.mp hG0
    rw [he]
    simp only [projectionCells,Finset.image_empty,Finset.card_empty,Nat.cast_zero]
    positivity [Real.rpow_nonneg (delta_pos m).le (-t)]

end
end R532.OS23
