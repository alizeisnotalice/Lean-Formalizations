module
public import R532.ActualCFJLZProjectionSlopeCounts
public import R532.ActualCFJLZLogAbsorption

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem projection_slope_first_power {A S ρ δ₀ β β' Λ C N:ℝ}
    (hA:0<A)(hS:0<S)(hδ:0<δ₀)(hρ:δ₀/S ≤ ρ)(hAS:A ≤ 12*S)
    (hβ:0 ≤ β)(hβ':β ≤ β')(hΛ:0 ≤ Λ)(hC:0 ≤ C)
    (h:N ≤ C*Λ*(A*max ρ (1/A))^β):
    N ≤ (C*(max (12*δ₀) 1)^β)*Λ*(ρ/(δ₀/S))^β':=by
  let X:=ρ/(δ₀/S)
  let Y:=max (12*δ₀) 1
  have hx:1 ≤ X:=(le_div_iff₀ (div_pos hδ hS)).mpr (by simpa using hρ)
  have hρ0:0<ρ:=(div_pos hδ hS).trans_le hρ
  have hy:1 ≤ Y:=le_max_right _ _
  have hBound : A*max ρ (1/A)  ≤  Y*X :=by
    have hM : A*max ρ (1/A)=max (A*ρ) (A*(1/A)) := by
      rcases le_total ρ (1/A) with hh|hh
      · rw [max_eq_right hh,max_eq_right (mul_le_mul_of_nonneg_left hh hA.le)]
      · rw [max_eq_left hh,max_eq_left (mul_le_mul_of_nonneg_left hh hA.le)]
    rw [hM]
    apply max_le
    · calc
        _ ≤ 12*S*ρ:=mul_le_mul_of_nonneg_right hAS hρ0.le
        _=(12*δ₀)*X:=by unfold X;field_simp [hS.ne',hδ.ne']
        _ ≤ Y*X:=mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · rw [mul_one_div,div_self hA.ne']
      nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ Y by linarith),hy]
  have hB:=Real.rpow_le_rpow (mul_nonneg hA.le (hρ0.le.trans (le_max_left ρ _))) hBound hβ
  have hM:=Real.rpow_le_rpow_of_exponent_le hx hβ'
  calc
    _ ≤ C*Λ*(Y*X)^β:=h.trans (mul_le_mul_of_nonneg_left hB (mul_nonneg hC hΛ))
    _= (C*Y^β)*Λ*X^β:=by rw [Real.mul_rpow (by linarith:0 ≤ Y) (by linarith:0 ≤ X)];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hM (by positivity)

theorem projection_slope_second_power {K A ρ δ₀ a₀ η ε:ℝ}
    (hK:1 ≤ K)(hA:K^a₀ ≤ A)(hδ:0<δ₀)(hδ':δ₀ ≤ 1)(hρ:δ₀/K ≤ ρ)(hρ':ρ ≤ 1)
    (hη:0 ≤ η)(hε:0 ≤ ε)(hE:ε ≤ η)(hEa:ε ≤ a₀*η):
    (max ρ (1/A))^η ≤ δ₀^(-ε)*ρ^ε:=by
  have hK0:0<K:=by linarith
  have hA0:0<A:=(Real.rpow_pos_of_pos hK0 _).trans_le hA
  have hρ0:0<ρ:=(div_pos hδ hK0).trans_le hρ
  have hD:1 ≤ δ₀^(-ε):=by
    rw [Real.rpow_neg hδ.le,one_le_inv₀ (Real.rpow_pos_of_pos hδ _)]
    exact Real.rpow_le_one hδ.le hδ' hε
  rcases le_total (1/A) ρ with hh|hh
  · rw [max_eq_left hh]
    have H:=Real.rpow_le_rpow_of_exponent_ge hρ0 hρ' hE
    exact H.trans (by simpa using mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hρ0.le ε))
  · rw [max_eq_right hh]
    have H:1/A ≤ 1/K^a₀:=one_div_le_one_div_of_le (Real.rpow_pos_of_pos hK0 _) hA
    calc
      _ ≤ (1/K^a₀)^η:=Real.rpow_le_rpow (by positivity) H hη
      _=K^(-a₀*η):=by rw [one_div,←Real.rpow_neg hK0.le,←Real.rpow_mul hK0.le]
      _ ≤ K^(-ε):=Real.rpow_le_rpow_of_exponent_le hK (by linarith)
      _=(δ₀^(-ε))*(δ₀/K)^ε:=by
        rw [Real.div_rpow hδ.le hK0.le,Real.rpow_neg hδ.le,Real.rpow_neg hK0.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ ε)]
      _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hδ.le hK0.le) hρ hε) (Real.rpow_nonneg hδ.le _)

/-- Actual uniform logarithmic absorption into the slope two-ends
budget, with constants fixed before K,S. -/
theorem projection_slope_ends_absorb (C n θ a₀ ε δ₀:ℝ)
    (hC:0 ≤ C)(hθ:0 ≤ θ)(hε:0<ε)(hδ:0<δ₀)
    (hGap:θ<a₀*ε^3):
    ∀ᶠK:ℝ in atTop,∀ S:ℝ,K^a₀/12 ≤ S  → 
      C*(Real.log K)^n*K^θ ≤ (δ₀/S)^(-(ε^3)):=by
  let c:ℝ:=(12*δ₀)^(ε^3)
  have hcp:0<c:=Real.rpow_pos_of_pos (by positivity) _
  have H:=eventual_log_power_lt_rpow (c*C) n (a₀*ε^3-θ) (sub_pos.mpr hGap)
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with K hK hK1 S hS
  have hK0:0<K:=by linarith
  have hS0:0<S:=(div_pos (Real.rpow_pos_of_pos hK0 _) (by norm_num)).trans_le hS
  have h1:C*(Real.log K)^n*K^θ < K^(a₀*ε^3)/c:=by
    apply (lt_div_iff₀ hcp).mpr
    have h2:=mul_lt_mul_of_pos_right hK (Real.rpow_pos_of_pos hK0 θ)
    rw [←Real.rpow_add hK0,sub_add_cancel] at h2
    convert h2 using 1 <;> ring
  have h3:K^(a₀*ε^3)/c ≤ (δ₀/S)^(-(ε^3)):=by
    unfold c
    rw [Real.rpow_neg (div_nonneg hδ.le hS0.le),Real.div_rpow hδ.le hS0.le,
      inv_div,Real.rpow_mul hK0.le,Real.mul_rpow (by norm_num:0 ≤ (12:ℝ)) hδ.le]
    have hB: (K^a₀)^ (ε^3) ≤ (12*S)^(ε^3):=Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) (by linarith only [(div_le_iff₀ (by norm_num:0<(12:ℝ))).mp hS]) (by positivity)
    rw [Real.mul_rpow (by norm_num:0 ≤ (12:ℝ)) hS0.le] at hB
    apply (div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num:0<(12:ℝ)) _) (Real.rpow_pos_of_pos hδ _)) (Real.rpow_pos_of_pos hδ _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hδ.le (ε^3))]
  exact h1.le.trans h3

end R532.CFJLZSelection
