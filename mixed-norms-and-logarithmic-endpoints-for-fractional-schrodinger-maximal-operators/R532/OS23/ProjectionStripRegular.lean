module
public import R532.OS23.ProjectionHeavySelect

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem abcChartA_card (m:ℕ)(θ:ℝ)(a:ℤ)(F:Finset GridPoint):
    (abcChartA m θ a F).card=(projectionCells (2*m) θ F).card:=by
  have he:abcChartA m θ a F=(projectionCells (2*m) θ F).image (fun k:ℤ=>delta m*(k:ℝ)-(a:ℝ)):=by
    simp [abcChartA,abcChart,projectionCells,Finset.image_image,Function.comp_def]
  rw [he]
  apply Finset.card_image_of_injective
  intro x y h
  have hh:(x:ℝ)=(y:ℝ):=mul_left_cancel₀ (delta_pos m).ne' (by linarith)
  exact_mod_cast hh

theorem abcChartB_image (m:ℕ)(θ:ℝ)(a:ℤ)(F:Finset GridPoint):
    abcChartB m θ a F=(F.image (coarseLabel m)).image (gridX (delta m)):=by
  simp [abcChartB,abcChart,Finset.image_image,Function.comp_def]

theorem strip_points_coarse_count {m:ℕ}{θ W H:ℝ}{a:ℤ}{F P:Finset GridPoint}
    (hF:F⊆P)(hBox:∀p∈P,inBox (2*m) p)(hW:0 ≤ W)(hH:0 ≤ H)(hθ:|θ|≤1)
    (hCoarse:∀p∈F,((coarseTubeStrip m θ (W+4) P p).card:ℝ) ≤ H):
    (((stripPoints (2*m) m θ a F).image (coarseLabel m)).card:ℝ) ≤ H:=by
  let Q:=stripPoints (2*m) m θ a F
  by_cases hQ:Q.Nonempty
  · obtain ⟨p,hp⟩:=hQ
    obtain ⟨hpF,hpKey⟩:=Finset.mem_filter.mp hp
    have hsub:Q.image (coarseLabel m)⊆coarseTubeStrip m θ (W+4) P p:=by
      intro q hq
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hq
      obtain ⟨hvF,hvKey⟩:=Finset.mem_filter.mp hv
      exact coarseTubeStrip_capture hW hθ (by simpa using (delta_pos m).le) (hBox p (hF hpF)) (hBox v (hF hvF))
        (hpKey.trans hvKey.symm) (show v∈projectionNear (2*m) θ W P v by
          exact Finset.mem_filter.mpr ⟨hF hvF,by simp;positivity [delta_pos (2*m)]⟩)
    exact (by exact_mod_cast Finset.card_le_card hsub : ((Q.image (coarseLabel m)).card:ℝ)≤
      (coarseTubeStrip m θ (W+4) P p).card).trans (hCoarse p hpF)
  · have he:Q=∅:=Finset.not_nonempty_iff_eq_empty.mp hQ
    change ((Q.image (coarseLabel m)).card:ℝ) ≤ _
    rw [he,Finset.image_empty,Finset.card_empty,Nat.cast_zero]
    exact hH

theorem strip_points_mass_from_coarse {m:ℕ}{θ t K H:ℝ}{a:ℤ}{F P:Finset GridPoint}
    (hF:F⊆P)(hReg:regularCover (2*m) t K P)(hK:0 ≤ K)
    (hCoarse:(((stripPoints (2*m) m θ a F).image (coarseLabel m)).card:ℝ) ≤ H):
    ((stripPoints (2*m) m θ a F).card:ℝ) ≤ H*K*(delta m)^(-t):=by
  let Q:=stripPoints (2*m) m θ a F
  let S:=Q.image (coarseLabel m)
  have hsub:Q⊆P.filter (fun p=>coarseLabel m p∈S):=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp hp).1,Finset.mem_image_of_mem _ hp⟩
  calc
    _ ≤ ((P.filter (fun p=>coarseLabel m p∈S)).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    _ ≤ S.card*(K*(delta m)^(-t)):=actual_pool_mass (n:=m) (m:=m) (by simpa [two_mul] using hReg) hK
    _ ≤ _:= (mul_le_mul_of_nonneg_right hCoarse (by positivity [Real.rpow_nonneg (delta_pos m).le (-t)])).trans_eq (by ring)

theorem strip_coarse_x_count {m:ℕ}{θ:ℝ}{a:ℤ}{F:Finset GridPoint}
    (hθ:|θ|≤1):
    (((stripPoints (2*m) m θ a F).image (coarseLabel m)).card:ℝ)≤
      7*(abcChartB m θ a (stripPoints (2*m) m θ a F)).card:=by
  let Q:=stripPoints (2*m) m θ a F
  let S:=Q.image (coarseLabel m)
  let B:=S.image Prod.fst
  have hB:B.card=(abcChartB m θ a Q).card:=by
    rw [abcChartB_image]
    have he:S.image (gridX (delta m))=B.image (fun k:ℤ=>delta m*(k:ℝ)):=by simp [B,gridX,Finset.image_image,Function.comp_def];rfl
    rw [he,Finset.card_image_of_injective _ (fun (x y:ℤ) h=>by
      have hh:(x:ℝ)=(y:ℝ):=mul_left_cancel₀ (delta_pos m).ne' h
      exact_mod_cast hh)]
  have hF:∀b∈B,((S.filter (fun q=>q.1=b)).card:ℝ) ≤ 7:=by
    intro b hb
    let V:=S.filter (fun q=>q.1=b)
    let J:=V.image Prod.snd
    have hc:V.card=J.card:=by
      symm
      apply Finset.card_image_of_injOn
      intro q hq r hr he
      exact Prod.ext ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm) he
    have hJ:∀k∈J,|delta m*(k:ℝ)-(delta m*a-θ*(delta m*b))|≤3*delta m:=by
      intro k hk
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hk
      obtain ⟨hqS,hqb⟩:=Finset.mem_filter.mp hq
      obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hqS
      obtain ⟨hpF,hpa⟩:=Finset.mem_filter.mp hp
      have h1:=projection_coarse_error (m:=m) hθ p
      rw [hpq,abs_sub_comm] at h1
      have h2:=R532.spFloor_error (delta_pos m) (regularProjection (2*m) θ p)
      change delta m*(stripKey (2*m) m θ p:ℝ) ≤ regularProjection (2*m) θ p∧
        regularProjection (2*m) θ p < delta m*((stripKey (2*m) m θ p:ℝ)+1) at h2
      rw [hpa] at h2
      have h3:=abs_le.mp h1
      have h4:regularProjection m θ q=θ*(delta m*b)+delta m*q.2:=by unfold regularProjection gridX gridY;rw [hqb]
      rw [h4] at h3
      exact abs_le.mpr ⟨by linarith [h2.1,h3.1],by linarith [h2.2,h3.2]⟩
    have hh:=integer_interval_count (delta m) (delta_pos m) (delta m*a-θ*(delta m*b)) (3*delta m)
      (by positivity [delta_pos m]) J hJ
    change (V.card:ℝ) ≤ _
    rw [hc]
    exact hh.trans_eq (by field_simp [(delta_pos m).ne'] <;> ring)
  change (S.card:ℝ) ≤ _
  rw [←hB,Finset.card_eq_sum_card_image Prod.fst S,Nat.cast_sum]
  exact (Finset.sum_le_sum hF).trans_eq (by simp [B,nsmul_eq_mul,mul_comm])

theorem strip_B_mass_lower {m:ℕ}{θ t K:ℝ}{a:ℤ}{F P:Finset GridPoint}
    (hF:F⊆P)(hReg:regularCover (2*m) t K P)(hK:0 < K)(hθ:|θ|≤1):
    ((stripPoints (2*m) m θ a F).card:ℝ)/(7*K*(delta m)^(-t))≤
      (abcChartB m θ a (stripPoints (2*m) m θ a F)).card:=by
  apply (div_le_iff₀ (by positivity [Real.rpow_pos_of_pos (delta_pos m) (-t)])).mpr
  have hh:=strip_points_mass_from_coarse hF hReg hK.le (strip_coarse_x_count (a:=a) (F:=F) hθ)
  exact hh.trans_eq (by ring)

end
end R532.OS23
