module
public import R532.ActualCFJLZCutoffBounds

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact (2.25) for actual N, W=min(N,cap), where the cap is at least
H⁻³ and total underlying mass is bounded by M. These are the paper's
true elementary weight hypotheses, not an assumed estimate on χ. -/
theorem actual_massCutoff_weight {C κ M:ℝ}(hC:0 ≤ C)(hκ:0 < κ)(hM:0 ≤ M){N:ℕ}(hN:0 < N):
    ∃H₀ D:ℝ,1 < H₀ ∧ 1 ≤ D ∧ ∀ (P:Plane→ℝ)(v A H cap:ℝ)(hA:0 < A),
      H₀ ≤ H → A ≤ H → H^(-3:ℝ) ≤ cap → Measurable P → (∀x,0 ≤ P x ∧ P x ≤ M) →
      weightComparable P C v A H N → ∀x,
      ‖massCutoff P v A H κ cap hA x‖^3*P x ≤ D*min (P x) cap:=by
  obtain ⟨H₀,K,hH₀,hK,h⟩:=massCutoff_rapid hC hκ (B:=1) (by norm_num) hN
  refine ⟨H₀,max 1 (K^3*M),hH₀,le_max_left _ _,?_⟩
  intro P v A H cap hA hH hAH hcap hm hP hComp x
  have hHp:0 < H:=zero_lt_one.trans (hH₀.trans_le hH)
  have hcp:0 < cap:=(Real.rpow_pos_of_pos hHp _).trans_le hcap
  have hnorm:‖massCutoff P v A H κ cap hA x‖ ≤ 1:=actualCutoff_norm_le_one v A hA _ x
  by_cases hp:P x ≤ cap
  · rw [min_eq_left hp]
    have h₁:‖massCutoff P v A H κ cap hA x‖^3 ≤ 1:=pow_le_one₀ (norm_nonneg _) hnorm
    exact (mul_le_mul_of_nonneg_right h₁ (hP x).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hP x).1)
  · have hp':cap ≤ P x:=(lt_of_not_ge hp).le
    rw [min_eq_right hp']
    have hh:=((h P v A H cap hA hH hAH hcp hm (fun z=>(hP z).1) hComp x).1 hp')
    have hpow:=pow_le_pow_left₀ (norm_nonneg _) hh 3
    have hr: (K*H^(-(1:ℝ)))^3=K^3*H^(-3:ℝ):=by
      rw [mul_pow,←Real.rpow_mul_natCast hHp.le]
      norm_num
    rw [hr] at hpow
    calc
      _ ≤ (K^3*H^(-3:ℝ))*M:=mul_le_mul hpow (hP x).2 (hP x).1 (by positivity)
      _ = (K^3*M)*H^(-3:ℝ):=by ring
      _ ≤ max 1 (K^3*M)*cap:=mul_le_mul (le_max_right _ _) hcap (Real.rpow_nonneg hHp.le _) (le_trans zero_le_one (le_max_left _ _))

theorem literal_cap_lower {H A Λ δ:ℝ}(hH:1 ≤ H)(hA:0 < A)(hAH:A ≤ H)(hδ:0 ≤ δ)
    (hΛ:H^(-1+δ) ≤ Λ):
    H^(-3:ℝ) ≤ Λ*A^(-(1/2):ℝ):=by
  have hHp:0 < H:=zero_lt_one.trans_le hH
  have hΛp:0 ≤ Λ:=(Real.rpow_nonneg hHp.le _).trans hΛ
  have h₁:H^(-3:ℝ) ≤ H^(-1+δ+(-(1/2))):=Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  rw [Real.rpow_add hHp] at h₁
  exact h₁.trans (mul_le_mul hΛ (Real.rpow_le_rpow_of_nonpos hA hAH (by norm_num)) (Real.rpow_nonneg hHp.le _) hΛp)

end
end R532.Decoupling
