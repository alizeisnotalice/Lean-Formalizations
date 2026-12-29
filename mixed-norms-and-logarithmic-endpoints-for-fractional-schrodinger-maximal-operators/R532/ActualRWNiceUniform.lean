module
public import R532.ActualRWUniformOpenAD
public import R532.ActualRWMultiCorrectedRows

@[expose] public section
namespace R532.OS29
open Set Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- A true physical cell meeting an arbitrary ball is controlled by the
original swapped corner metric in a radius-three ball. -/
theorem rw_actual_pointNC_swap_ball {d t A:ℝ}(hd:0 < d)(ht:0 ≤ t)(ht2:t ≤ 2)(hA:0 ≤ A)
    (P:Finset GridPoint)(hNC:pointNC d t A P):
    rwBallDensity (P.image rwMultiSwap) d t (9*A):=by
  intro z r hr hr1
  let q:=rwFloorCell d (z.im,z.re)
  let V:=P.filter (fun p=>gridDist d q p ≤ 3*r)
  have hF:rwMeetingCells (P.image rwMultiSwap) d r z⊆V.image rwMultiSwap:=by
    intro a ha
    obtain ⟨haP,_,⟨x,hx,rfl⟩,hBall⟩:=Finset.mem_filter.mp ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp haP
    have hC:=rwCell_coordinate_close hx (rwCell_lower_mem hd (rwMultiSwap p))
    have hQ:=rwCell_coordinate_close (rwFloorCell_member hd (z.im,z.re)) (rwCell_lower_mem hd q)
    have hDist:‖rwComplexPoint x-z‖<r:=by simpa only [Metric.mem_ball,dist_eq_norm] using hBall
    have hRe:|x.1-z.re| < r:=(Complex.abs_re_le_norm _).trans_lt hDist
    have hIm:|x.2-z.im| < r:=(Complex.abs_im_le_norm _).trans_lt hDist
    change |x.1-gridY d p| < d  ∧  |x.2-gridX d p| < d at hC
    change |z.im-gridX d q| < d  ∧  |z.re-gridY d q| < d at hQ
    have h1:|gridX d q-gridX d p|  ≤  3*r:=by
      have H:=abs_sub_le (gridX d q) z.im (gridX d p)
      rw [abs_sub_comm (gridX d q) z.im] at H
      have H':=abs_sub_le z.im x.2 (gridX d p)
      rw [abs_sub_comm z.im x.2] at H'
      linarith [hC.2,hQ.1,hIm]
    have h2:|gridY d q-gridY d p|  ≤  3*r:=by
      have H:=abs_sub_le (gridY d q) z.re (gridY d p)
      rw [abs_sub_comm (gridY d q) z.re] at H
      have H':=abs_sub_le z.re x.1 (gridY d p)
      rw [abs_sub_comm z.re x.1] at H'
      linarith [hC.1,hQ.2,hRe]
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,max_le h1 h2⟩,rfl⟩
  have hCard:((P.image rwMultiSwap).card:ℝ)=P.card:=by rw [Finset.card_image_of_injective _ rwMultiSwap_inj]
  have hCount:((rwMeetingCells (P.image rwMultiSwap) d r z).card:ℝ) ≤ V.card:=by
    exact_mod_cast (Finset.card_le_card hF).trans Finset.card_image_le
  have H:=hNC q (3*r) (by linarith)
  change (V.card:ℝ) ≤ A*(3*r)^t*P.card at H
  rw [hCard]
  rw [Real.mul_rpow (by norm_num) (hd.le.trans hr)] at H
  have hPow:(3:ℝ)^t ≤ 9:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3:ℝ)) ht2).trans_eq (by norm_num [Real.rpow_two])
  exact hCount.trans (H.trans (by
    calc
      _ ≤ A*(9*r^t)*P.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg (hd.le.trans hr) _)) hA) (Nat.cast_nonneg _)
      _=_:=by ring))

/-- Exact NiceConfig relative-count form of the full physical RW
uniform theorem. Corrected actual rows and swapped point labels
preserve all original quantifiers. The fixed tolerance bound C₀
costs only a fixed squared factor and is uniform in exponents. -/
theorem rw_actual_nice_uniform_of_RW {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε)
    (H:RWFurstenbergUniform s₀ ε)(C₀:ℕ)(hC₀:1 ≤ C₀):
    ∃a c:ℝ,0 < a ∧ 0 < c ∧ ∃N₀:ℕ,∀n ≥ N₀,∀s t A C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ A → A ≤ (delta n)^(-a) → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
      pointNC (delta n) t ((delta n)^(-a)) D.P  → 
      c*(delta n)^(-rwFurstenbergExponent s t+ε) ≤ (D.U.card:ℝ)/M:=by
  obtain ⟨a,c,ha,hc,N,H⟩:=H
  let L:ℝ:=rwMultiCorrectionLoss C₀
  have hL:0 < L:=by dsimp [L,rwMultiCorrectionLoss];positivity
  let b:=a/2
  have hb:0 < b:=by dsimp[b];positivity
  let B:=max 9 (2*L)
  have hB:0 ≤ B:=le_max_of_le_left (by norm_num)
  obtain ⟨N',hN'⟩:=dyadic_poly_eventual hb B hB 0
  refine ⟨b,c/L^2,hb,by positivity,max N N',?_⟩
  intro n hn s t A C hs hs1 ht ht2 hA hAa hC M hM D hPG
  let δ:=delta n
  have hδ:0 < δ:=delta_pos n
  obtain ⟨m,hm,R,hLoss,hCount,hInc,hSlope,hDeg,hRow⟩:=rwMultiCorrected_configuration (hs₀.le.trans hs) hs1
    (zero_le_one.trans hA) hC hM D
  have hBnd:B ≤ δ^(-b):=by simpa only [pow_zero,mul_one] using hN' n ((le_max_right _ _).trans hn)
  have hGrow:B*δ^(-b) ≤ δ^(-a):=by
    calc
      _ ≤ δ^(-b)*δ^(-b):=mul_le_mul_of_nonneg_right hBnd (Real.rpow_nonneg hδ.le _)
      _=_:=by rw [←Real.rpow_add hδ];congr 1;dsimp[b];ring
  have h9:9*δ^(-b) ≤ δ^(-a):=(mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)).trans hGrow
  have hRowBound:2*A*L ≤ δ^(-a):=by
    calc
      _=(2*L)*A:=by ring
      _ ≤ B*δ^(-b):=mul_le_mul (le_max_right _ _) hAa (zero_le_one.trans hA) hB
      _ ≤ _:=hGrow
  have hMono:∀P:Finset GridPoint,∀u A B:ℝ,A ≤ B → rwBallDensity P δ u A → rwBallDensity P δ u B:=by
    intro P u A B hAB H z r hr hr1
    exact (H z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  have hPoint:=rw_actual_pointNC_swap_ball hδ ht ht2 (Real.rpow_nonneg hδ.le _) D.P hPG
  have HH:=H n ((le_max_left _ _).trans hn) s t hs hs1 ht ht2 (D.P.image rwMultiSwap) (D.P_pos.image _) R m hm
    (fun p hp=>by obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp;exact rwMulti_box_cell (rwMulti_swap_box (D.P_box q hq)))
    hInc hSlope hDeg (hMono _ t _ _ h9 hPoint)
    (fun p hp=>hMono _ s _ _ hRowBound (hRow p hp))
  have hMloss:(M:ℝ) ≤ L*(m:ℝ):=by dsimp[L];exact_mod_cast hLoss
  have hRBound:((R.image Prod.snd).card:ℝ) ≤ L*D.U.card:=hCount
  have hBound:=HH.trans hRBound
  have hM0:0 < (M:ℝ):=by exact_mod_cast hM
  apply (le_div_iff₀ hM0).2
  apply (mul_le_mul_iff_of_pos_right hL).1
  calc
    _= (c/L)*δ^(-rwFurstenbergExponent s t+ε)*M:=by field_simp [hL.ne'] <;> ring
    _ ≤ (c/L)*δ^(-rwFurstenbergExponent s t+ε)*(L*m):=mul_le_mul_of_nonneg_left hMloss (by positivity)
    _=c*δ^(-rwFurstenbergExponent s t+ε)*m:=by field_simp [hL.ne'] <;> ring
    _ ≤ _:=hBound.trans_eq (by ring)

end
end R532.OS29
