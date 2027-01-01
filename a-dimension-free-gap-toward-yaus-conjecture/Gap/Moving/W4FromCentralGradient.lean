module

public import Gap.Moving.ActualCrossingBudget
public import Gap.Moving.ActualW3GradientBudget

@[expose] public noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace YauGap.Moving
open YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 1500000 in
/-- Convert the (sK) bound on the normalized central gradient to the
(K) bound on the original crossing logarithm. -/
theorem actual_W4_from_gradient {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M T : ℝ}
    (B : Band hn pair s ε b M (1/768) (768*2) T)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hBound :
      (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal ((movingPrimitiveEnergy A B.scale (Real.exp w) x+
        ⟪A x (gradS (B.scale (Real.exp w)) x),gradS (B.scale (Real.exp w)) x⟫_ℝ)/s)
        ∂B.law.restrict (centralBand 1 2 s B.scale (Real.exp w))) ≤ ENNReal.ofReal (C*s*K)) :
    ∃ a : ℝ × Amb n → ℝ, Measurable a ∧
      (∀ α x, 0 < a (α,x) →
        α ∈ Icc (1:ℝ) 2 ∧ ‖x‖ = Real.sqrt n ∧ a (α,x) ∈ Ioc 0 T ∧ B.scale (a (α,x)) x = α*s) ∧
      (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
        ∀ t ∈ Ioc 0 T, B.scale t x = α*s → a (α,x) = t) ∧
      (∫⁻ α in Icc (1:ℝ) 2,∫⁻ x,centralCrossingCost A B.scale a (α,x) ∂B.law) ≤
        ENNReal.ofReal (C*K) := by
  have hSmall : 2*(2^52:ℝ)*T^48 ≤ 1 := by
    calc
      _ ≤ (768*2)*Real.exp 1920000*(2^52:ℝ)*T^48 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by
            have h := Real.one_le_exp (show (0:ℝ) ≤ 1920000 by norm_num)
            linarith only [h]) (by norm_num)) (pow_nonneg B.hT.le _)
      _ ≤ _ := B.hsmall
  obtain ⟨a,ha,ha₁,ha₂,hCross⟩ := actual_crossing_budget hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
    B.hq B.hq₀ B.hu B.hT B.hTU hSmall
  refine ⟨a,ha,ha₁,ha₂,hCross.trans ?_⟩
  let Q w x := ⟪A x (gradS (B.scale (Real.exp w)) x),gradS (B.scale (Real.exp w)) x⟫_ℝ
  let P w x := movingPrimitiveEnergy A B.scale (Real.exp w) x
  let σ w := B.law.restrict (centralBand 1 2 s B.scale (Real.exp w))
  have hP (w : ℝ) : ∀ᵐ x ∂σ w, 0 ≤ P w x :=
    (ae_restrict_of_ae (obstacleMeasure_support B.p pair B.u b)).mono fun x hx =>
      (pair.2.2.2 _ hx).2.1.2.2.1 _
  have hBound' : (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal (Q w x) ∂σ w) ≤
        ENNReal.ofReal s*ENNReal.ofReal (C*s*K) := by
    refine le_trans ?_ (mul_le_mul_right hBound _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro w
    change (∫⁻ x,ENNReal.ofReal (Q w x) ∂σ w) ≤ ENNReal.ofReal s*
      (∫⁻ x,ENNReal.ofReal ((P w x+Q w x)/s) ∂σ w)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hP w] with x hx
    rw [← ENNReal.ofReal_mul B.hs.le]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_cancel₀ _ B.hs.ne']
    exact le_add_of_nonneg_left hx
  refine (mul_le_mul_right hBound' _).trans_eq ?_
  rw [← ENNReal.ofReal_mul B.hs.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ (s^2)⁻¹)]
  congr 1
  field_simp [B.hs.ne']

end YauGap.Moving
