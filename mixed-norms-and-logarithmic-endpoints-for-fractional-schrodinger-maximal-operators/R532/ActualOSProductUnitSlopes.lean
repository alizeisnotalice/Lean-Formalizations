module
public import R532.ActualSPTranslate
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem osProduct_unit_slope_bin {L:ℝ}(hL:1000 ≤ L)(C:Finset ℝ)(hC:C.Nonempty)
    (hBound:∀c∈C,|c| ≤ L^2):
    ∃B⊆C,B.Nonempty∧(C.card:ℝ) ≤ L^3*B.card∧∀a∈B,∀b∈B,|a-b| ≤ 1:=by
  let G:=spGrid 1 C
  have hL0:0 < L:=by linarith
  have hG:G.Nonempty:=hC.image (spFloor 1)
  have hGc:(G.card:ℝ) ≤ L^3:=by
    have H:(G.card:ℝ) ≤ 2*L^2+2:=by
      rw [show 2*L^2+2=2*L^2+1+1 by ring]
      apply oswInteger_diameter_card G (D:=2*L^2+1) (by positivity)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
      have HD:|x-y| ≤ 2*L^2:=by
        rw [show 2*L^2=L^2+L^2 by ring]
        exact (abs_sub x y).trans (add_le_add (hBound x hx) (hBound y hy))
      simpa only [div_one] using spFloor_close (by norm_num:0 < (1:ℝ)) (by positivity:0 ≤ 2*L^2) HD
    apply H.trans
    have H1:=mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ L by linarith) (sq_nonneg L)
    have H2:2 ≤ L^2:=by nlinarith only [sq_nonneg (L-2),hL]
    nlinarith only [H1,H2]
  obtain ⟨q,hq,hMax⟩:=Finset.exists_max_image G (fun z=>(spBin C 1 z).card) hG
  let B:=spBin C 1 q
  have hSub:C⊆G.biUnion (spBin C 1):=fun x hx=>Finset.mem_biUnion.mpr
    ⟨spFloor 1 x,Finset.mem_image_of_mem _ hx,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have hCnt:(C.card:ℝ) ≤ (G.card:ℝ)*B.card:=by
    have H:(C.card:ℝ) ≤ ∑z∈G,((spBin C 1 z).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    apply H.trans
    exact (Finset.sum_le_sum (fun z hz=>(by exact_mod_cast hMax z hz:((spBin C 1 z).card:ℝ) ≤ B.card))).trans_eq (by simp)
  have hB:B.Nonempty:=by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hq
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  refine ⟨B,Finset.filter_subset _ _,hB,hCnt.trans (mul_le_mul_of_nonneg_right hGc (by positivity)),?_⟩
  intro a ha b hb
  exact osSameCell_bound (by norm_num:0 < (1:ℝ)) ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem osProduct_unit_slopes {δ L K H κ:ℝ}(hδ:0 < δ)(hL:1000 ≤ L)(hK:1 ≤ K)(hH:0 ≤ H)
    (X C:Finset ℝ)(hX:X.Nonempty)(hC:C.Nonempty)
    (hBound:∀c∈C,|c| ≤ L^2)(hNC:spRelNC δ H κ C)
    (hDub:spN δ (X+X) ≤ K*spN δ X)
    (hGood:∀c∈C,spGood δ K X c):
    ∃C':Finset ℝ,C'.Nonempty∧(∀c∈C',c∈Icc (0:ℝ) 1)∧
      spRelNC δ (H*L^3) κ C'∧
      ∀c∈C',spGood δ (1026*(2*K)^12) X c:=by
  obtain ⟨B,hBsub,hB,hCard,hDiam⟩:=osProduct_unit_slope_bin hL C hC hBound
  let b:=B.min' hB
  have hb:b∈B:=Finset.min'_mem _ _
  let C':=spTranslate (-b) B
  have hGood0:spGood δ K X 0:=by
    unfold spGood
    rw [spDil_zero_nonempty hX,add_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (spN_nonneg δ X)
  have hGood1:spGood δ K X 1:=by simpa only [spGood,spDil_one] using hDub
  refine ⟨C',spTranslate_nonempty _ hB,?_,spRelNC_translate _ _ (spRelNC_subset hδ hH hBsub hCard hNC),?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
    have H:b ≤ a:=Finset.min'_le _ _ ha
    have HD:=hDiam a ha b hb
    exact ⟨by linarith,by linarith only [(abs_le.mp HD).2]⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
    have H:=spFourSlope_upper hδ (by linarith:0 ≤ K) X hX hDub 1 0 a b hGood1 hGood0 (hGood a (hBsub ha)) (hGood b (hBsub hb))
    rw [sub_zero,spDil_one] at H
    unfold spGood
    simpa only [show -b+a=a-b by ring] using H

end
end R532
