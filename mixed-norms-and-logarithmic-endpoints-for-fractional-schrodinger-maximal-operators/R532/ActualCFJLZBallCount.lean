module
public import R532.ActualCFJLZGridScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem cfjlzEuclideanBall_coord {q z:ℝ×ℝ}{r:ℝ}(hr:0<r)
    (hz:z∈cfjlzEuclideanBall q r):|z.1-q.1|<r∧|z.2-q.2|<r:=by
  change (z.1-q.1)^2+(z.2-q.2)^2<r^2 at hz
  constructor
  · by_contra! h
    have H:=mul_le_mul h h hr.le (abs_nonneg _)
    rw [←sq,←sq,sq_abs] at H
    nlinarith only [H,hz,sq_nonneg (z.2-q.2)]
  · by_contra! h
    have H:=mul_le_mul h h hr.le (abs_nonneg _)
    rw [←sq,←sq,sq_abs] at H
    nlinarith only [H,hz,sq_nonneg (z.1-q.1)]

theorem cfjlzGridCell_neighbor {k i j:ℕ}{q z w:ℝ×ℝ}{r:ℝ}(hr:0<r)
    (hR:r≤cfjlzGridSide k)(hz:z∈cfjlzGridCell k i)(hw:w∈cfjlzGridCell k j)
    (hzB:z∈cfjlzEuclideanBall q r)(hwB:w∈cfjlzEuclideanBall q r):
    cfjlzGridX k i≤cfjlzGridX k j+2 ∧ cfjlzGridX k j≤cfjlzGridX k i+2 ∧
    cfjlzGridY k i≤cfjlzGridY k j+2 ∧ cfjlzGridY k j≤cfjlzGridY k i+2:=by
  obtain ⟨hz₁,hz₂⟩:=cfjlzEuclideanBall_coord hr hzB
  obtain ⟨hw₁,hw₂⟩:=cfjlzEuclideanBall_coord hr hwB
  have hD:0<(2:ℝ)^k:=by positivity
  have H {a b:ℕ}{x y c:ℝ}(hx:x∈Ico ((a:ℝ)/2^k) ((a+1:ℝ)/2^k))
      (hy:y∈Ico ((b:ℝ)/2^k) ((b+1:ℝ)/2^k))
      (hxB:|x-c|<r)(hyB:|y-c|<r):a≤b+2:=by
    by_contra! h
    have hab:b+3≤a:=by omega
    have hab':(b+3:ℝ)≤a:=by exact_mod_cast hab
    have h₁: (a:ℝ)/2^k≤x:=hx.1
    have h₂:y<(b+1:ℝ)/2^k:=hy.2
    have h₃:x-y<2*r:=by linarith only [(abs_lt.mp hxB).2,(abs_lt.mp hyB).1]
    have hR':2*r≤(2:ℝ)/2^k:=by
      unfold cfjlzGridSide at hR
      nlinarith only [hR,show (2:ℝ)/2^k=2*(1/2^k) by ring]
    have hGap:(b+1:ℝ)/2^k+2/2^k≤(a:ℝ)/2^k:=by
      rw [←add_div];apply div_le_div_of_nonneg_right _ hD.le;linarith
    linarith only [h₁,h₂,h₃,hR',hGap]
  exact ⟨H hz.1 hw.1 hz₁ hw₁,H hw.1 hz.1 hw₁ hz₁,H hz.2 hw.2 hz₂ hw₂,H hw.2 hz.2 hw₂ hz₂⟩

theorem cfjlzGrid_ball_ancestor_count {K k l:ℕ}(hkl:k+l=K)
    {S:Finset ℕ}{z:ℕ→ℝ×ℝ}(hz:∀i∈S,i<4^K∧z i∈cfjlzGridCell K i)
    {q:ℝ×ℝ}{r:ℝ}(hr:0<r)(hR:r≤cfjlzGridSide k):
    (((S.filter (fun i=>z i∈cfjlzEuclideanBall q r)).image (fun i=>i/4^l)).card)≤25:=by
  let U:Finset ℕ:=(S.filter (fun i=>z i∈cfjlzEuclideanBall q r)).image (fun i=>i/4^l)
  change U.card≤25
  by_cases hU:U.Nonempty
  · obtain ⟨p₀,hp₀⟩:=hU
    have H(p:ℕ)(hp:p∈U):∃i∈S,i/4^l=p∧z i∈cfjlzGridCell k p ∧ z i∈cfjlzEuclideanBall q r ∧ p<4^k:=by
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hp
      obtain ⟨hiS,hiB⟩:=Finset.mem_filter.mp hi
      obtain ⟨hiK,hiC⟩:=hz i hiS
      have hA:=cfjlzGridCell_ancestor_subset k l i
      rw [hkl,he] at hA
      have hLt:i/4^l<4^k:=by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).2
        rwa [←pow_add,hkl]
      exact ⟨i,hiS,he,hA hiC,hiB,he ▸ hLt⟩
    obtain ⟨i₀,hi₀,he₀,hzi₀,hb₀,hp₀K⟩:=H p₀ hp₀
    let X:=Finset.Icc (cfjlzGridX k p₀-2) (cfjlzGridX k p₀+2)
    let Y:=Finset.Icc (cfjlzGridY k p₀-2) (cfjlzGridY k p₀+2)
    let v(p:ℕ):ℕ×ℕ:=(cfjlzGridX k p,cfjlzGridY k p)
    have hMaps:U.image v⊆X.product Y:=by
      intro a ha
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨i,hi,he,hzi,hb,hpK⟩:=H p hp
      obtain ⟨h₁,h₂,h₃,h₄⟩:=cfjlzGridCell_neighbor hr hR hzi hzi₀ hb hb₀
      apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_Icc.mpr <;> dsimp [v,X,Y] <;> omega
    have hInj:InjOn v U:=by
      intro p hp j hj hEq
      exact cfjlzGrid_injective k (H p hp).choose_spec.2.2.2.2
        (H j hj).choose_spec.2.2.2.2 (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
    have hX:X.card≤5:=by
      unfold X;rw [Nat.card_Icc];omega
    have hY:Y.card≤5:=by
      unfold Y;rw [Nat.card_Icc];omega
    rw [←Finset.card_image_of_injOn hInj]
    exact (Finset.card_le_card hMaps).trans (by change (X ×ˢ Y).card≤25; rw [Finset.card_product]; exact (Nat.mul_le_mul hX hY).trans_eq (by norm_num))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU];simp

end
end R532
