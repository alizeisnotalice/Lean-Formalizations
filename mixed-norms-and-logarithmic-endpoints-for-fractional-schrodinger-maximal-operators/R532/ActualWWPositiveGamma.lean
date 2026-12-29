module
public import R532.ActualWWPositiveKatzTaoReceiver
public import R532.ActualWWSmallCoarseBranch

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 3000000

theorem ww_gamma_exponents (s t:ℝ):
    2*rwFurstenbergExponent s t-t=min s (min t (2-t)):=by
  unfold rwFurstenbergExponent
  by_cases h:t ≤ min ((s+t)/2) 1
  · rw [min_eq_left h, min_eq_left (by linarith [h.trans (min_le_right ((s+t)/2) (1:ℝ))] : t ≤ 2-t),
      min_eq_right (by linarith [h.trans (min_le_left ((s+t)/2) 1)] : t ≤ s)]
    ring
  · rw [min_eq_right (lt_of_not_ge h).le]
    by_cases h1:(s+t)/2 ≤ 1
    · rw [min_eq_left h1]
      have hl:s ≤ t:=by
        have H:t>(s+t)/2:=by rw [min_eq_left h1] at h; exact lt_of_not_ge h
        linarith
      rw [min_eq_left (le_min hl (by linarith : s ≤ 2-t))]
      ring
    · rw [min_eq_right (lt_of_not_ge h1).le]
      have hT:1 ≤ t:=by by_contra! h';exact h (le_min (by linarith) h'.le)
      rw [min_eq_right (by linarith : 2-t ≤ t),min_eq_right (by linarith : 2-t ≤ s)]
      ring

/-- The exact WW3.7 gamma conversion uses a true absolute row
upper mass and the global and fine-scale lower bounds on gamma. -/
theorem ww_actual_gamma_multiplier {δ s t η M Γ:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hη:0 ≤ η)(hM:0 < M)(hΓ:1 ≤ Γ)
    (hRow:M ≤ δ^(-s-η))(hGamma:M*δ^(min t (2-t)) ≤ Γ):
    δ^(η/2)*(M*δ)^(1/2:ℝ)*δ^((t-1)/2)*Γ^(-1/2:ℝ) ≤ 
      δ^(t-rwFurstenbergExponent s t):=by
  let u:=min s (min t (2-t))
  have hΓ0:0 < Γ:=zero_lt_one.trans_le hΓ
  have hRatio:M/Γ ≤ δ^(-u-η):=by
    by_cases h:s ≤ min t (2-t)
    · rw [show u=s by exact min_eq_left h]
      exact (div_le_self hM.le hΓ).trans hRow
    · rw [show u=min t (2-t) by exact min_eq_right (lt_of_not_ge h).le]
      have h0:0 < δ^(min t (2-t)):=Real.rpow_pos_of_pos hδ _
      have H : M/Γ ≤ (δ^(min t (2-t)))⁻¹ := by
        apply (div_le_iff₀ hΓ0).2
        apply (mul_le_mul_iff_of_pos_right h0).1
        calc
          M*δ^(min t (2-t)) ≤ Γ := hGamma
          _ = _ := by field_simp [h0.ne'] <;> ring
      have H' : (δ^(min t (2-t)))⁻¹ ≤ δ^(-min t (2-t)-η) := by
        rw [←Real.rpow_neg hδ.le]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      exact H.trans H'
  have hU: 2*rwFurstenbergExponent s t-t=u:=ww_gamma_exponents s t
  let X:=δ^(η/2)*(M*δ)^(1/2:ℝ)*δ^((t-1)/2)*Γ^(-1/2:ℝ)
  have hX:0 ≤ X:=by dsimp[X];positivity
  have hY:0 ≤ δ^(t-rwFurstenbergExponent s t):=Real.rpow_nonneg hδ.le _
  change X ≤ _
  apply le_of_sq_le_sq _ hY
  have hSq : X^2=δ^(η+t)*(M/Γ) := by
    have h1 : (δ^(η/2))^2=δ^η := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le];congr 1;ring
    have h2 : ((M*δ)^(1/2:ℝ))^2=M*δ := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (mul_nonneg hM.le hδ.le)];norm_num
    have h3 : (δ^((t-1)/2))^2=δ^(t-1) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le];congr 1;ring
    have h4 : (Γ^(-1/2:ℝ))^2=Γ⁻¹ := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hΓ0.le];norm_num [Real.rpow_neg_one]
    dsimp only [X]
    rw [mul_pow,mul_pow,mul_pow,h1,h2,h3,h4]
    have he:δ^η*(M*δ)*δ^(t-1)*Γ⁻¹=(δ^η*δ^(1:ℝ)*δ^(t-1))*(M/Γ):=by rw [Real.rpow_one];ring
    rw [he,←Real.rpow_add hδ,←Real.rpow_add hδ,show η+(1:ℝ)+ (t-1)=η+t by ring]
  calc
    X^2=δ^(η+t)*(M/Γ):=hSq
    _ ≤ δ^(η+t)*δ^(-u-η):=mul_le_mul_of_nonneg_left hRatio (Real.rpow_nonneg hδ.le _)
    _=δ^(t-u):=by rw [←Real.rpow_add hδ,show η+t+(-u-η)=t-u by ring]
    _=(δ^(t-rwFurstenbergExponent s t))^2:=by
      rw [←Real.rpow_natCast,←Real.rpow_mul hδ.le]
      congr 1
      norm_num
      linarith only [hU]

end
end R532.OS29
