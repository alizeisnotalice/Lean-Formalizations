module
public import R532.ActualWWGlobalCFJLZLocalChart

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem wwCFJLZ_local_chart_weighted_KT (n m:ℕ)(Q:TubeLabel)(P:Finset GridPoint){t K:ℝ}
    (ht:0<t)(ht2:t<2)(hK:1 ≤ K)(hQ:|gridX (delta n) Q| ≤ 1)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+m) ≤ r → ((P.filter (fun p=>gridDist (delta (n+m)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (n+m))^t):
    ∀q:GridPoint,∀r:ℝ,delta (m+3) ≤ r →
      ((P.filter (fun p=>gridDist (delta (m+3)) q (wwGlobalUnpaddedLine n m Q p) ≤ r)).card:ℝ)
      ≤ (64*K*(delta n)^(-t))*(r/delta (m+3))^t:=by
  let R:=delta n
  let d:=delta (n+m)
  let h:=delta (m+3)
  have hR:0<R:=delta_pos _
  have hR1:R ≤ 1:=delta_le_one _
  have hh:0<h:=delta_pos _
  have hd:0<d:=delta_pos _
  have hScale:8*R*h=d:=by simpa using wwGlobal_chart_scale n m 0 (Nat.zero_le m)
  intro q r hr
  have hr0:=hh.trans_le hr
  let V:=P.filter (fun p=>gridDist h q (wwGlobalUnpaddedLine n m Q p) ≤ r)
  change (V.card:ℝ) ≤ (64*K*R^(-t))*(r/h)^t
  by_cases hV:V.Nonempty
  · obtain ⟨p0,hp0⟩:=hV
    have hSub:V⊆P.filter (fun p=>gridDist d p0 p ≤ 64*r):=by
      intro p hp
      obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
      have h0q: gridDist h q (wwGlobalUnpaddedLine n m Q p0) ≤ r:=(Finset.mem_filter.mp hp0).2
      have hPair:gridDist h (wwGlobalUnpaddedLine n m Q p0) (wwGlobalUnpaddedLine n m Q p) ≤ 2*r:=by
        have H:=gridDist_triangle h (wwGlobalUnpaddedLine n m Q p0) q (wwGlobalUnpaddedLine n m Q p)
        rw [gridDist_symm h (wwGlobalUnpaddedLine n m Q p0) q] at H
        linarith
      have hA:=wwCFJLZ_physicalPointChart_round n m Q p
      have hB:=wwCFJLZ_physicalPointChart_round n m Q p0
      have hXd:|wwGlobalChartLineX n m Q p0-wwGlobalChartLineX n m Q p| ≤ 4*r:=by
        have H:|gridX h (wwGlobalUnpaddedLine n m Q p0)-gridX h (wwGlobalUnpaddedLine n m Q p)| ≤ 2*r:=(le_max_left _ _).trans hPair
        exact abs_le.mpr ⟨by linarith [(abs_le.mp H).1,hA.1,hA.2.1,hB.1,hB.2.1],
          by linarith [(abs_le.mp H).2,hA.1,hA.2.1,hB.1,hB.2.1]⟩
      have hYd:|wwGlobalChartLineY n m p0-wwGlobalChartLineY n m p| ≤ 4*r:=by
        have H:|gridY h (wwGlobalUnpaddedLine n m Q p0)-gridY h (wwGlobalUnpaddedLine n m Q p)| ≤ 2*r:=(le_max_right _ _).trans hPair
        exact abs_le.mpr ⟨by linarith [(abs_le.mp H).1,hA.2.2.1,hA.2.2.2,hB.2.2.1,hB.2.2.2],
          by linarith [(abs_le.mp H).2,hA.2.2.1,hA.2.2.2,hB.2.2.1,hB.2.2.2]⟩
      have hY:|gridY d p0-gridY d p| ≤ 32*r:=by
        unfold wwGlobalChartLineY at hYd
        rw [←sub_div,abs_div,abs_of_pos (by norm_num:0<(8:ℝ))] at hYd
        linarith
      have hE:gridX d p0-gridX d p=8*R*(wwGlobalChartLineX n m Q p0-wwGlobalChartLineX n m Q p)+gridX R Q*(gridY d p0-gridY d p):=by
        unfold wwGlobalChartLineX
        dsimp [d,R]
        field_simp [(delta_pos n).ne'];ring
      have hX:|gridX d p0-gridX d p| ≤ 64*r:=by
        rw [hE]
        have H:=abs_add_le (8*R*(wwGlobalChartLineX n m Q p0-wwGlobalChartLineX n m Q p)) (gridX R Q*(gridY d p0-gridY d p))
        rw [abs_mul (8*R),abs_of_nonneg (by positivity:0 ≤ 8*R),abs_mul (gridX R Q)] at H
        have h1:=mul_le_mul hQ hY (abs_nonneg _) (by norm_num:0 ≤ (1:ℝ))
        have h2:=mul_le_mul (show 8*R ≤ 8 by linarith) hXd (abs_nonneg _) (by norm_num:0 ≤ (8:ℝ))
        linarith
      exact Finset.mem_filter.mpr ⟨hpP,max_le hX (hY.trans (by linarith))⟩
    have hD:d ≤ 64*r:=by
      have H:=mul_le_mul hR1 hr (delta_pos _).le (by norm_num:0 ≤ (1:ℝ))
      rw [←hScale]
      nlinarith
    have hPow:(64*r/d)^t ≤ 64*R^(-t)*(r/h)^t:=by
      rw [show 64*r/d=(8/R)*(r/h) by rw [←hScale];field_simp [hR.ne',hh.ne'];ring,
        Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (by norm_num) hR.le,Real.rpow_neg hR.le]
      have H:(8:ℝ)^t ≤ 64:=(Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2.le).trans_eq (by rw [Real.rpow_two];norm_num)
      have H':(8:ℝ)^t/(R^t) ≤ 64/(R^t):=div_le_div_of_nonneg_right H (by positivity)
      convert mul_le_mul_of_nonneg_right H' (Real.rpow_nonneg (by positivity:0 ≤ r/h) t) using 1 <;> ring
    exact (by exact_mod_cast Finset.card_le_card hSub : (V.card:ℝ) ≤ _).trans
      ((hKT p0 (64*r) hD).trans (by convert mul_le_mul_of_nonneg_left hPow (show 0 ≤ K by linarith) using 1 <;> ring))
  · rw [show V=∅ from Finset.not_nonempty_iff_eq_empty.mp hV]
    simp;positivity [show 0<K by linarith]

end
end R532.OS29
