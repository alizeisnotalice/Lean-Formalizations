module
public import R532.ActualWWDichotomyCases
public import R532.ActualWWBroadCover

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- At a fixed true angular threshold, narrow means all original
incident line directions lie within that width. Its negation gives
a separated partner for every original incident line, so no
pigeonhole broad-subfamily assumption is needed. -/
def wwNarrowFiber (d θ:ℝ)(P:Finset GridPoint)(rows:GridPoint → Finset TubeLabel)(T:TubeLabel):Prop:=
  ∀p∈fiber P rows T,∀q∈fiber P rows T,|gridY d p-gridY d q| ≤ θ

theorem ww_actual_broad_partner {d θ:ℝ}(P:Finset GridPoint)(rows:GridPoint → Finset TubeLabel)(T:TubeLabel)
    (h:¬wwNarrowFiber d θ P rows T):
    ∀p∈fiber P rows T,∃q∈fiber P rows T,θ/2 < |gridY d p-gridY d q|:=by
  unfold wwNarrowFiber at h
  push_neg at h
  obtain ⟨a,ha,b,hb,hab⟩:=h
  intro p hp
  by_cases hA:θ/2 < |gridY d p-gridY d a|
  · exact ⟨a,ha,hA⟩
  · have hB:θ/2 < |gridY d p-gridY d b|:=by
      by_contra! hB
      have H:=abs_sub_le (gridY d a) (gridY d p) (gridY d b)
      rw [abs_sub_comm (gridY d a) (gridY d p)] at H
      linarith [le_of_not_gt hA,hB]
    exact ⟨b,hb,hB⟩

/-- Actual dual line-parameter closeness at one occupied physical
shade point. In a narrow fiber both the slope and intercept
coordinates are confined, yielding a genuine finite coarse-cell
overlap bound for anisotropic summation. -/
theorem ww_actual_narrow_coarse_count (n m J:ℕ){s A C:ℝ}{M:ℕ}(hC:0 ≤ C)(hJ:2*C+3 ≤ J)
    (D:NiceConfig (n+m) s A C M)(T:TubeLabel)
    (hN:wwNarrowFiber (delta (n+m)) (delta n) D.P D.rows T):
    ((fiber D.P D.rows T).image (coarseLabel m)).card ≤ (2*J+1)^2:=by
  let F:=fiber D.P D.rows T
  let d:=delta (n+m)
  let Δ:=delta n
  have hd:=delta_pos (n+m)
  have hΔ:=delta_pos n
  have hdΔ:d ≤ Δ:=delta_add_le_left n m
  change (F.image (coarseLabel m)).card ≤ _
  by_cases hF:F.Nonempty
  · obtain ⟨p,hp⟩:=hF
    let q:=coarseLabel m p
    let K:=(Finset.Icc (q.1-(J:ℤ)) (q.1+(J:ℤ))).product (Finset.Icc (q.2-(J:ℤ)) (q.2+(J:ℤ)))
    have hSub:F.image (coarseLabel m)⊆K:=by
      intro u hu
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hu
      have hp':p∈D.P∧T∈D.rows p:=by simpa only [F,fiber,Finset.mem_filter] using hp
      have hr':r∈D.P∧T∈D.rows r:=by simpa only [F,fiber,Finset.mem_filter] using hr
      have hI:=D.row_inc p hp'.1 T hp'.2
      have hI':=D.row_inc r hr'.1 T hr'.2
      have hY:=hN p hp r hr
      have hX:|gridX d p-gridX d r| ≤ (2*C+1)*Δ:=by
        have he:gridX d p-gridX d r=gridX d T*(gridY d p-gridY d r) -
          (gridX d T*gridY d p+gridY d T-gridX d p) +
          (gridX d T*gridY d r+gridY d T-gridX d r):=by ring
        rw [he]
        have h1:|gridX d T*(gridY d p-gridY d r)| ≤ Δ:=by
          rw [abs_mul];exact (mul_le_mul hI.2 hY (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
        have h2:=hI.1
        have h3:=hI'.1
        change |gridX d T*gridY d p+gridY d T-gridX d p| ≤ C*d at h2
        change |gridX d T*gridY d r+gridY d T-gridX d r| ≤ C*d at h3
        have H:=abs_sub_le (gridX d T*(gridY d p-gridY d r)) 0 (gridX d T*gridY d p+gridY d T-gridX d p)
        simp only [sub_zero,zero_sub,abs_neg] at H
        have H':=abs_add_le (gridX d T*(gridY d p-gridY d r)-(gridX d T*gridY d p+gridY d T-gridX d p))
           (gridX d T*gridY d r+gridY d T-gridX d r)
        linarith [mul_le_mul_of_nonneg_left hdΔ hC]
      have hpOff:=offsets_general n m p
      have hrOff:=offsets_general n m r
      have hCoarseX:|gridX Δ (coarseLabel m r)-gridX Δ q| ≤ (J:ℝ)*Δ:=by
        have H1:=abs_le.mp hX
        have HH:=mul_le_mul_of_nonneg_right hJ hΔ.le
        apply abs_le.mpr
        change _ ≤ gridX Δ (coarseLabel m r)-gridX Δ (coarseLabel m p)  ∧  _ ≤ _
        exact ⟨by linarith [hpOff.1,hpOff.2.1,hrOff.1,hrOff.2.1,H1.2],
          by linarith [hpOff.1,hpOff.2.1,hrOff.1,hrOff.2.1,H1.1]⟩
      have hCoarseY:|gridY Δ (coarseLabel m r)-gridY Δ q| ≤ (J:ℝ)*Δ:=by
        have H1:=abs_le.mp hY
        have HH:=mul_le_mul_of_nonneg_right hJ hΔ.le
        apply abs_le.mpr
        change _ ≤ gridY Δ (coarseLabel m r)-gridY Δ (coarseLabel m p) ∧ _ ≤ _
        exact ⟨by nlinarith [hpOff.2.2.1,hpOff.2.2.2,hrOff.2.2.1,hrOff.2.2.2,H1.2],
          by nlinarith [hpOff.2.2.1,hpOff.2.2.2,hrOff.2.2.1,hrOff.2.2.2,H1.1]⟩
      have hCX:|(coarseLabel m r).1-q.1| ≤ (J:ℤ):=by
        have H:(|(coarseLabel m r).1-q.1|:ℝ) ≤ J:=by
          change |(((coarseLabel m r).1:ℤ):ℝ)-(q.1:ℝ)| ≤ J
          apply (mul_le_mul_iff_right₀ (show 0 < Δ from hΔ)).1
          have he : Δ*|(((coarseLabel m r).1:ℤ):ℝ)-(q.1:ℝ)|=|gridX Δ (coarseLabel m r)-gridX Δ q|:=by
            simp only [gridX,←mul_sub,abs_mul,abs_of_nonneg (show 0≤Δ from hΔ.le)]
          exact he.le.trans (hCoarseX.trans_eq (mul_comm (J:ℝ) Δ))
        exact_mod_cast H
      have hCY:|(coarseLabel m r).2-q.2| ≤ (J:ℤ):=by
        have H:(|(coarseLabel m r).2-q.2|:ℝ) ≤ J:=by
          change |(((coarseLabel m r).2:ℤ):ℝ)-(q.2:ℝ)| ≤ J
          apply (mul_le_mul_iff_right₀ (show 0 < Δ from hΔ)).1
          have he : Δ*|(((coarseLabel m r).2:ℤ):ℝ)-(q.2:ℝ)|=|gridY Δ (coarseLabel m r)-gridY Δ q|:=by
            simp only [gridY,←mul_sub,abs_mul,abs_of_nonneg (show 0≤Δ from hΔ.le)]
          exact he.le.trans (hCoarseY.trans_eq (mul_comm (J:ℝ) Δ))
        exact_mod_cast H
      obtain ⟨hL,hR⟩:=abs_le.mp hCX
      obtain ⟨hL',hR'⟩:=abs_le.mp hCY
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    have hK:K.card=(2*J+1)^2:=by
      dsimp[K];rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
      have h1:q.1+(J:ℤ)+1-(q.1-(J:ℤ))=((2*J+1:ℕ):ℤ):=by push_cast;ring
      have h2:q.2+(J:ℤ)+1-(q.2-(J:ℤ))=((2*J+1:ℕ):ℤ):=by push_cast;ring
      rw [h1,h2,Int.toNat_natCast,pow_two]
    exact (Finset.card_le_card hSub).trans_eq hK
  · rw [show F=∅ by exact Finset.not_nonempty_iff_eq_empty.mp hF]
    simp

end
end R532.OS29
