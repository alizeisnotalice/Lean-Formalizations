module
public import R532.ActualWWMainInduction

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_coarse_beta_shrink {ρ d β β' B:ℝ}(hρ:0 < ρ)(hβ:0 ≤ β')(hβ':β' ≤ β)(hB:1 ≤ B)
    (T:Finset TubeLabel)(h:wwRowCoarse ρ d β B T):
    wwRowCoarse ρ d β' B T:=by
  intro a r hr
  have hr0:0 < r:=hρ.trans_le hr
  by_cases hr1:r ≤ 1
  · exact (h a r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hβ') (zero_le_one.trans hB)) (Nat.cast_nonneg _))
  · have HH:1 ≤ B*r^β':=one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow (le_of_not_ge hr1) hβ)
    exact (by exact_mod_cast Finset.card_filter_le _ _ : (_:ℝ) ≤ T.card).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) HH)

/-- The actual public WW grid theorem with all positive exponents;
larger loss and stronger two-ends inputs follow by monotonicity,
not by an extra geometric hypothesis. -/
theorem actual_WW_grid_at_all {t e β:ℝ}(ht:0 < t)(ht2:t < 2)(he:0 < e)(hβ:0 < β):
    ∃η L c:ℝ,0 < η ∧ η ≤ 1 ∧ 0 ≤ L ∧ 0 < c ∧ ∀n:ℕ,WWGridIncidenceAt n t η β e L c:=by
  let e₀:=min e 1
  let β₀:=min β 1
  have he₀:0 < e₀:=lt_min he (by norm_num)
  have hβ₀:0 < β₀:=lt_min hβ (by norm_num)
  obtain ⟨η,L,c,hη,hη1,hL,hc,H⟩:=actual_WW_grid_internal ht ht2 he₀ (min_le_right _ _) hβ₀ (min_le_right _ _)
  refine ⟨η,4*L,c,hη,hη1,by linarith,hc,?_⟩
  intro n
  apply ww_actual_internal_export (by linarith :0 ≤ L) hc.le
  intro C K B Γ ρ hC hK hB hΓ hρ hρcap M hM D hKT hRows hCoarse
  have HR:=H n C K B Γ ρ hC hK hB hΓ hρ hρcap M hM D hKT hRows
    (fun p hp=>ww_actual_coarse_beta_shrink ((delta_pos _).trans_le hρ) hβ₀.le (min_le_left _ _) hB _ (hCoarse p hp))
  have hPow:(delta n)^e ≤ (delta n)^e₀:=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (min_le_left _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hc.le) (Real.rpow_nonneg (by positivity) _))
    (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _))).trans HR

end
end R532.OS29
