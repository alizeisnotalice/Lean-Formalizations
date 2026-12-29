module
public import R532.ActualRWUnconditional

@[expose] public section
namespace R532.OS29
open Set Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rw_actual_nice_uniform_all_C_of_RW {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε)
    (H:RWFurstenbergUniform s₀ ε):
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,∀n ≥ N₀,∀s t A C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ A → A ≤ (delta n)^(-a) → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
      pointNC (delta n) t ((delta n)^(-a)) D.P  → 
      c*(delta n)^(-rwFurstenbergExponent s t+ε) ≤ (D.U.card:ℝ)/M:=by
  obtain ⟨a,c,ha,hc,N,H⟩:=H
  let b:=a/2
  have hb:0 < b:=by dsimp[b];positivity
  refine ⟨b,hb,?_⟩
  intro C₀ hC₀
  let L:ℝ:=rwMultiCorrectionLoss C₀
  have hL:0 < L:=by dsimp [L,rwMultiCorrectionLoss];positivity
  let B:=max 9 (2*L)
  have hB:0 ≤ B:=le_max_of_le_left (by norm_num)
  obtain ⟨N',hN'⟩:=dyadic_poly_eventual hb B hB 0
  refine ⟨c/L^2,by positivity,max N N',?_⟩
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


theorem actual_RW_nice_uniform_all_C {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε):
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,∀n ≥ N₀,∀s t A C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ A → A ≤ (delta n)^(-a) → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
      pointNC (delta n) t ((delta n)^(-a)) D.P  → 
      c*(delta n)^(-rwFurstenbergExponent s t+ε) ≤ (D.U.card:ℝ)/M :=
  rw_actual_nice_uniform_all_C_of_RW hs₀ hs₁ hε (actual_RW_uniform hs₀ hs₁ hε)

end
end R532.OS29
