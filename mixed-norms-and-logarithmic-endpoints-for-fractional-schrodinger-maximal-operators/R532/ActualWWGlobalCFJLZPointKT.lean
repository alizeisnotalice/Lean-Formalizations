module
public import R532.ActualWWGlobalCFJLZGrid

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

theorem wwCFJLZGridPoint_inj (N:ℕ){κ δ:ℝ}(hκ:0<κ)(hκ1:κ ≤ 1/16)(hδ:0<δ)(hd:delta N ≤ κ*δ/8)
    (T:Finset (ℝ×ℝ))(hSep:∀z ∈ T,∀w ∈ T,z≠w → δ^2 ≤ (z.1-w.1)^2+(z.2-w.2)^2):
    Set.InjOn (wwCFJLZGridPoint N κ) (↑T:Set (ℝ×ℝ)):=by
  intro z hz w hw he
  by_contra hne
  have hx:=congrArg (gridX (delta N)) he
  have hy:=congrArg (gridY (delta N)) he
  have hZ:=wwCFJLZPoint_round N κ z
  have hW:=wwCFJLZPoint_round N κ w
  rw [hx,hy] at hZ
  have hX:|κ*(z.1-w.1)| ≤ delta N:=by apply abs_le.mpr;constructor <;> linarith [hZ.1,hZ.2.1,hW.1,hW.2.1]
  rw [abs_mul,abs_of_pos hκ] at hX
  have hX':|z.1-w.1| ≤ δ/8:=(le_of_mul_le_mul_left (hX.trans (by convert hd using 1 <;> ring)) hκ)
  have hY:|z.2-w.2| ≤ 2*delta N:=abs_le.mpr ⟨by linarith [hZ.2.2.1,hZ.2.2.2,hW.2.2.1,hW.2.2.2],
    by linarith [hZ.2.2.1,hZ.2.2.2,hW.2.2.1,hW.2.2.2]⟩
  have hY':|z.2-w.2| ≤ δ/8:=by
    have H:=mul_le_mul_of_nonneg_right hκ1 hδ.le
    nlinarith [hY,hd,H]
  have hxx:(z.1-w.1)^2 ≤ (δ/8)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity:0 ≤ δ/8)];exact hX')
  have hyy:(z.2-w.2)^2 ≤ (δ/8)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity:0 ≤ δ/8)];exact hY')
  nlinarith [hSep z hz w hw hne,sq_pos_of_pos hδ]

/-- Actual selected Borel lines round injectively to the dual
parameter grid and retain a fixed absolute Katz--Tao constant. -/
theorem wwCFJLZGridPoint_KT (N:ℕ){κ δ t:ℝ}(hκ:0<κ)(hκ1:κ ≤ 1/16)(hδ:0<δ)(hδ1:δ ≤ 1)
    (hdlo:κ*δ/16 ≤ delta N)(hdhi:delta N ≤ κ*δ/8)(ht:0<t)(ht2:t<2)
    (T:Finset (ℝ×ℝ))(hBox:(↑T:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)
    (hBall:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → ((T.filter (fun z=>z ∈ cfjlzEuclideanBall q r)).card:ℝ) ≤ 35*(r/δ)^t):
    ∀q:GridPoint,∀r:ℝ,delta N ≤ r → (((T.image (wwCFJLZGridPoint N κ)).filter (fun p=>gridDist (delta N) q p ≤ r)).card:ℝ) ≤ 140*(r/delta N)^t:=by
  intro q r hr
  let d:=delta N
  have hd:0<d:=delta_pos _
  have hr0:0<r:=hd.trans_le hr
  let R:=16*r/κ
  have hR:0<R:=by unfold R;positivity
  have hRδ:δ ≤ R:=(le_div_iff₀ hκ).mpr (by linarith)
  have hScale:R/δ ≤ 2*(r/d):=by
    unfold R
    apply (div_le_iff₀ hδ).mpr
    apply (div_le_iff₀ hκ).mpr
    have H:16*d ≤ 2*κ*δ:=by linarith
    have H':16 ≤ (2*κ*δ/d):=(le_div_iff₀ hd).mpr (by simpa using H)
    calc
      _=16*r:=by ring
      _ ≤ (2*κ*δ/d)*r:=mul_le_mul_of_nonneg_right H' hr0.le
      _=_:=by ring
  have hPow:(R/δ)^t ≤ 4*(r/d)^t:=by
    calc
      _ ≤ (2*(r/d))^t:=Real.rpow_le_rpow (by positivity) hScale ht.le
      _ ≤ _:=by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2.le).trans_eq (by rw [Real.rpow_two];norm_num)
  let V:=(T.image (wwCFJLZGridPoint N κ)).filter (fun p=>gridDist d q p ≤ r)
  by_cases hR1:R ≤ 1
  · let y:ℝ×ℝ:=(gridX d q/κ,2*gridY d q)
    let S:=T.filter (fun z=>z ∈ cfjlzEuclideanBall y R)
    have hSub:V⊆S.image (wwCFJLZGridPoint N κ):=by
      intro p hp
      obtain ⟨hpT,hpd⟩:=Finset.mem_filter.mp hp
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hpT
      have hX:|gridX d (wwCFJLZGridPoint N κ z)-gridX d q| ≤ r:=by rw [abs_sub_comm];exact (le_max_left _ _).trans hpd
      have hY:|gridY d (wwCFJLZGridPoint N κ z)-gridY d q| ≤ r:=by rw [abs_sub_comm];exact (le_max_right _ _).trans hpd
      have hP:=wwCFJLZPoint_round N κ z
      have h1:|κ*(z.1-y.1)| ≤ 2*r:=by
        have H:κ*(z.1-y.1)=κ*z.1-gridX d q:=by unfold y;field_simp [hκ.ne']
        rw [H];apply abs_le.mpr
        exact ⟨by linarith [hP.1,(abs_le.mp hX).1],by linarith [hP.2.1,(abs_le.mp hX).2]⟩
      rw [abs_mul,abs_of_pos hκ] at h1
      have h1':|z.1-y.1| ≤ R/4:=by
        apply (le_of_mul_le_mul_left ?_ hκ)
        unfold R;field_simp [hκ.ne'];linarith
      have h2:|z.2-y.2| ≤ 4*r:=by
        unfold y;apply abs_le.mpr
        exact ⟨by linarith [hP.2.2.1,(abs_le.mp hY).1],by linarith [hP.2.2.2,(abs_le.mp hY).2]⟩
      have h2':|z.2-y.2| ≤ R/4:=by
        apply h2.trans
        unfold R
        have H:4*r*κ ≤ 4*r:=mul_le_of_le_one_right (by positivity) (hκ1.trans (by norm_num))
        field_simp [hκ.ne']
        nlinarith [hκ1,hr0]
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,?_⟩)
      change (z.1-y.1)^2+(z.2-y.2)^2<R^2
      have hxx:(z.1-y.1)^2 ≤ (R/4)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity:0 ≤ R/4)];exact h1')
      have hyy:(z.2-y.2)^2 ≤ (R/4)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity:0 ≤ R/4)];exact h2')
      nlinarith [sq_pos_of_pos hR]
    exact (by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le : (V.card:ℝ) ≤ (S.card:ℝ)).trans ((hBall y R hRδ hR1).trans (by nlinarith [hPow]))
  · have hWhole:T.filter (fun z=>z ∈ cfjlzEuclideanBall (1/2,1/2) 1)=T:=Finset.filter_true_of_mem (fun z hz=>cfjlzClosedSquare_ball (hBox hz))
    have H:=hBall (1/2,1/2) 1 hδ1 le_rfl
    rw [hWhole] at H
    have hPow':(1/δ)^t ≤ (R/δ)^t:=Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le) ht.le
    have hV:(V.card:ℝ) ≤ T.card:=by exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
    exact hV.trans (H.trans (by nlinarith [hPow,hPow']))

end
end R532.OS29
