module
public import R532.ActualSPGridSubset
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

variable {ι:Type*}

theorem osProduct_inter_product (A B C D:Finset ℝ):
    (A ×ˢ  B)∩(C ×ˢ  D)=(A∩C) ×ˢ (B∩D):=by
  ext p;simp only [Finset.mem_inter,Finset.mem_product];tauto

/-- Actual common positive-density subsets of the BSG rectangles,
using the same original finite set of third directions. -/
theorem osProduct_common_BSG {δ K M:ℝ}(hδ:0 < δ)(hK:2 ≤ K)(hM:0 < M)
    (U:Finset ι)(hU:U.Nonempty)(X Y:Finset ℝ)(A B:ι→Finset ℝ)
    (hX:spIsGrid δ X)(hY:spIsGrid δ Y)
    (hXu:spN δ X ≤ K*M)(hYu:spN δ Y ≤ K*M)
    (hAsub:∀w∈U,A w⊆X)(hBsub:∀w∈U,B w⊆Y)
    (hAl:∀w∈U,M ≤ K*spN δ (A w))(hBl:∀w∈U,M ≤ K*spN δ (B w)):
    ∃w₀∈U,∃V⊆U,(U.card:ℝ) ≤ K^9*(V.card:ℝ)∧
      ∀w∈V,M ≤ K^13*spN δ (A w₀∩A w)∧
        M ≤ K^13*spN δ (B w₀∩B w):=by
  have hK0:0 < K:=by linarith
  have hK1:1 ≤ K:=by linarith
  let P:=X ×ˢ Y
  let F(w:ι):Finset (ℝ × ℝ):=A w ×ˢ  B w
  have hSub(w:ι)(hw:w∈U):F w⊆P:=fun p hp=>Finset.mem_product.mpr
    ⟨hAsub w hw (Finset.mem_product.mp hp).1,hBsub w hw (Finset.mem_product.mp hp).2⟩
  rw [spIsGrid_card hδ hX] at hXu
  rw [spIsGrid_card hδ hY] at hYu
  have hAl' (w:ι)(hw:w∈U):M ≤ K*(A w).card:=by rw [←spIsGrid_card hδ (spIsGrid_mono hX (hAsub w hw))];exact hAl w hw
  have hBl' (w:ι)(hw:w∈U):M ≤ K*(B w).card:=by rw [←spIsGrid_card hδ (spIsGrid_mono hY (hBsub w hw))];exact hBl w hw
  have hFL(w:ι)(hw:w∈U):M^2 ≤ K^2*(F w).card:=by
    have H:=mul_le_mul (hAl' w hw) (hBl' w hw) hM.le (by positivity)
    dsimp[F]
    rw [Finset.card_product,Nat.cast_mul]
    nlinarith only [H]
  have hPU:(P.card:ℝ) ≤ K^2*M^2:=by
    dsimp[P]
    rw [Finset.card_product,Nat.cast_mul]
    have H:=mul_le_mul hXu hYu (by positivity:(0:ℝ) ≤ Y.card) (by positivity)
    nlinarith only [H]
  have hP:P.Nonempty:=by
    obtain ⟨w,hw⟩:=hU
    have hF:F w≠∅:=by
      intro he
      have H:=hFL w hw
      rw [he,Finset.card_empty,Nat.cast_zero,mul_zero] at H
      nlinarith only [H,sq_pos_of_pos hM]
    exact (Finset.nonempty_iff_ne_empty.mpr hF).mono (hSub w hw)
  let d:ℝ:=(K^4)⁻¹
  have hd:0 < d:=by dsimp[d];positivity
  have hd1:d ≤ 1:=by dsimp[d];rw [←one_div];apply (div_le_iff₀ (by positivity)).2; simpa using one_le_pow₀ hK1 (n:=4)
  have hD(w:ι)(hw:w∈U):d*(P.card:ℝ) ≤ ((bsgNbrA P (fun p w=>p∈F w) w).card:ℝ):=by
    have hEq:bsgNbrA P (fun p w=>p∈F w) w=F w:=by ext p;simp only [bsgNbrA,Finset.mem_filter];exact ⟨And.right,fun hp=>⟨hSub w hw hp,hp⟩⟩
    rw [hEq]
    dsimp[d]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ K^2*M^2:=hPU
      _ ≤ K^2*(K^2*(F w).card):=mul_le_mul_of_nonneg_left (hFL w hw) (by positivity)
      _=_:=by ring
  obtain ⟨w₀,hw₀,V,hVU,hV,hMeet⟩:=osProduct_intersection_star P U (fun p w=>p∈F w) (fun _ _=>False) hP hU hd hd1 hD
    (by intro w hw;simp;positivity)
  have hVL:(U.card:ℝ) ≤ K^9*(V.card:ℝ):=by
    dsimp[d] at hV
    rw [inv_pow,←pow_mul,show 4*2=8 by norm_num] at hV
    field_simp [show K≠0 from hK0.ne'] at hV
    have H: (2:ℝ)*K^8*(V.card:ℝ) ≤ K^9*(V.card:ℝ):=by
      calc
        _ ≤ K*K^8*(V.card:ℝ):=by gcongr
        _=_:=by ring
    nlinarith only [hV,H]
  refine ⟨w₀,hw₀,V,hVU,hVL,?_⟩
  intro w hw
  have HM: M^2 ≤ K^2*(P.card:ℝ):=(hFL w₀ hw₀).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hSub w₀ hw₀)) (by positivity))
  have HH: d^2*(P.card:ℝ)/4 ≤ ((F w₀∩F w).card:ℝ):=by
    have H:=(hMeet w hw).2
    rw [osProduct_common_eq P F w₀ w (hSub w₀ hw₀) (hSub w (hVU hw))] at H
    convert H using 2
    congr 1
    ext z
    simp only [Finset.mem_inter]
  dsimp[d] at HH
  rw [inv_pow,←pow_mul,show 4*2=8 by norm_num] at HH
  field_simp [show K≠0 from hK0.ne'] at HH
  let I:=A w₀∩A w
  let J:=B w₀∩B w
  have hIJ: (P.card:ℝ) ≤ 4*K^8*(I.card:ℝ)*J.card:=by
    dsimp[F] at HH
    rw [osProduct_inter_product,Finset.card_product,Nat.cast_mul] at HH
    change _ ≤ 4*K^8*(I.card:ℝ)*J.card
    dsimp[P,I,J]
    rw [Finset.card_product,Nat.cast_mul]
    have H:=HH
    rw [Finset.card_product,Nat.cast_mul] at H
    nlinarith only [H]
  have hIu:(I.card:ℝ) ≤ K*M:=by
    exact (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hAsub w₀ hw₀)): (I.card:ℝ) ≤ X.card).trans hXu
  have hJu:(J.card:ℝ) ≤ K*M:=by
    exact (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hBsub w₀ hw₀)): (J.card:ℝ) ≤ Y.card).trans hYu
  have hIJ' : M^2 ≤ 4*K^10*(I.card:ℝ)*J.card:=by
    have H:=mul_le_mul_of_nonneg_left hIJ (by positivity:(0:ℝ) ≤ K^2)
    nlinarith only [HM,H]
  have hI: M ≤ K^13*(I.card:ℝ):=by
    apply le_of_mul_le_mul_right _ hM
    calc
      _=M^2:=by ring
      _ ≤ 4*K^10*(I.card:ℝ)*J.card:=hIJ'
      _ ≤ 4*K^10*(I.card:ℝ)*(K*M):=by gcongr
      _ ≤ K^2*K^10*(I.card:ℝ)*(K*M):=by gcongr <;> nlinarith only [hK,sq_nonneg (K-2)]
      _=_:=by ring
  have hJ: M ≤ K^13*(J.card:ℝ):=by
    apply le_of_mul_le_mul_right _ hM
    calc
      _=M^2:=by ring
      _ ≤ 4*K^10*(I.card:ℝ)*J.card:=hIJ'
      _ ≤ 4*K^10*(K*M)*J.card:=by gcongr
      _ ≤ K^2*K^10*(K*M)*J.card:=by gcongr <;> nlinarith only [hK,sq_nonneg (K-2)]
      _=_:=by ring
  have hIG:spIsGrid δ I:=spIsGrid_inter (spIsGrid_mono hX (hAsub w₀ hw₀))
  have hJG:spIsGrid δ J:=spIsGrid_inter (spIsGrid_mono hY (hBsub w₀ hw₀))
  rw [spIsGrid_card hδ hIG,spIsGrid_card hδ hJG]
  exact ⟨hI,hJ⟩

end
end R532
