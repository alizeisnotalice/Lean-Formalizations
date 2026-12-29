module
public import R532.ActualRWProp46Literal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwScale_decreasing {i j:ℕ}(h:i≤ j):rwScale 2 j≤ rwScale 2 i:= by
  rw [rwScale_as_rpow,rwScale_as_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast h))

theorem rwActual_dyadic_cover (N:ℕ){r:ℝ}(hr:rwScale 2 N≤ r)(hr1:r≤1):
    ∃m≤ N,r≤ rwScale 2 m∧ rwScale 2 m≤2*r:= by
  let F:=(Finset.range (N+1)).filter (fun m=> r≤ rwScale 2 m)
  have hF:F.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa only [rwScale_zero] using hr1⟩⟩
  let m:= F.max' hF
  obtain ⟨hm,hmr⟩:= Finset.mem_filter.mp (Finset.max'_mem F hF)
  have hmN:m≤ N:= by have H:= Finset.mem_range.mp hm;omega
  refine ⟨m,hmN,hmr,?_⟩
  by_cases he:m= N
  · rw [he]
    linarith [rwScale_pos (show 0<2 by norm_num) N]
  · have H:¬r≤ rwScale 2 (m+1):= by
      intro h
      have hh:F.max' hF≥ m+1:= Finset.le_max' F _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
      change m+1≤ m at hh
      omega
    rw [←rwScale_succ (show 0<2 by norm_num)]
    norm_num
    linarith [lt_of_not_ge H]

/-- The original dyadic-square max spacing in Corollary 4.7 implies
an actual all-Euclidean-ball max spacing with a numerical factor 100.
No measure regularity or global geometry assumption is added. -/
theorem rwActual_max_ball (N:ℕ){s K:ℝ}(hs0:0≤ s)(hs1:s≤1)(hK:0≤ K)
    (P:Finset (ℤ×ℤ))
    (h:∀m≤ N,∀q:ℤ×ℤ,
      ((P.filter (fun p=> rwParent (2^(N-m)) p= q)).card:ℝ)≤
        K*max ((rwScale 2 m)^(2-s)*P.card) ((rwScale 2 m/rwScale 2 N)^s)):
    ∀z:ℂ,∀r:ℝ,rwScale 2 N≤ r→ r≤1→
      ((rwMeetingCells P (rwScale 2 N) r z).card:ℝ)≤100*K*max (r^(2-s)*P.card) ((r/rwScale 2 N)^s):= by
  intro z r hr hr1
  let δ:= rwScale 2 N
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  obtain ⟨m,hm,hrw,hwr⟩:= rwActual_dyadic_cover N hr hr1
  let V:=2^(N-m)
  let w:= rwScale 2 m
  have hV:0< V:= by dsimp[V];positivity
  have hw:0< w:= rwScale_pos (by norm_num) m
  have hEq:(V:ℝ)*δ= w:= rwScale_two_coarse_factor hm
  let X:= rwMeetingCells P δ r z
  let Q:= rwMeetingCells (P.image (rwParent V)) w r z
  have hMap:(↑X:Set (ℤ×ℤ)).MapsTo (rwParent V) Q:= by
    intro p hp
    obtain ⟨hpP,_,⟨x,hx,rfl⟩,hB⟩:= Finset.mem_filter.mp hp
    have hPar:x∈rwCell w (rwParent V p):= by rw [←hEq];exact rwCell_parent hδ hV p hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,⟨rwComplexPoint x,Set.mem_image_of_mem _ hPar,hB⟩⟩
  have hQ:Q.card≤25:= by have HH:= rwGridMeeting_card hw 1 (by simpa only [Nat.cast_one,one_mul] using hrw) (P.image (rwParent V)) z;norm_num at HH;exact HH
  have hX:(X.card:ℝ)≤(Q.card:ℝ)*(K*max (w^(2-s)*P.card) ((w/δ)^s)):= by
    rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
    calc
      _≤∑q∈Q,K*max (w^(2-s)*P.card) ((w/δ)^s):= Finset.sum_le_sum (fun q hq=>
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) : (_:ℝ)≤ _).trans (h m hm q))
      _= _:= by simp [nsmul_eq_mul]
  have hr0:0< r:= hδ.trans_le hr
  have hW1:w^(2-s)≤4*r^(2-s):= by
    have H:= Real.rpow_le_rpow hw.le hwr (show 0≤2-s by linarith)
    rw [Real.mul_rpow (by norm_num) hr0.le] at H
    have h₂:(2:ℝ)^(2-s)≤4:= by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 2-s≤(2:ℝ) by linarith)).trans_eq (by norm_num [Real.rpow_two])
    exact H.trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr0.le _))
  have hW2:(w/δ)^s≤4*(r/δ)^s:= by
    have HH:= Real.rpow_le_rpow (div_nonneg hw.le hδ.le) (div_le_div_of_nonneg_right hwr hδ.le) hs0
    rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hr0.le hδ.le)] at HH
    have h₂:(2:ℝ)^s≤4:= by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show s≤(2:ℝ) by linarith)).trans_eq (by norm_num [Real.rpow_two])
    exact HH.trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (div_nonneg hr0.le hδ.le) _))
  have hMax:max (w^(2-s)*P.card) ((w/δ)^s)≤4*max (r^(2-s)*P.card) ((r/δ)^s):= by
    apply max_le
    · exact (mul_le_mul_of_nonneg_right hW1 (Nat.cast_nonneg _)).trans ((by ring :
        (4*r^(2-s))*P.card=4*(r^(2-s)*P.card)).le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    · exact hW2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  exact hX.trans ((mul_le_mul (show (Q.card:ℝ)≤25 by exact_mod_cast hQ) (mul_le_mul_of_nonneg_left hMax hK)
    (by positivity) (by norm_num)).trans_eq (by ring))

end
end R532
