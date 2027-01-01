module

public import Gap.Geometry.CommonShapeM18
public import Gap.Geometry.ActualCommonM6Uniform

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM18NormConstant (c C L A₀ : ℝ) :=
  2*commonBandLength c C+8*L^2*A₀+
    (2*commonBandLength c C*(1+C)+8*Components.traceConstant C*(4*L^2*A₀))

theorem commonM18NormConstant_nonneg {c C L A₀ : ℝ}
    (hc : 0 < c) (hcc : c ≤ C) (hA₀ : 0 ≤ A₀) :
    0 ≤ commonM18NormConstant c C L A₀ := by
  have hBL := commonBandLength_nonneg hc hcc
  have hC := (hc.trans_le hcc).le
  have hTr := Components.traceConstant_nonneg hC
  unfold commonM18NormConstant
  positivity

set_option maxHeartbeats 2400000 in
theorem common_m18_budgets_normalized (X : CommonPhysicalSources hn p pair s ι)
    {c C T h L A₀ K₀ : ℝ} (B : Transport.Range X c C T) (hh : h ∈ Ioc 0 1)
    (hA₀ : 0 ≤ A₀) (hK₀ : 0 ≤ K₀)
    (y : ι → RoundDomain n) (D : ι → ℝ) :
    let Γ := commonScaleGradientBudget B
    let E := ∑ i ∈ X.indices,X.c i*(∫ x,componentFisherBase (X.component i) x ∂weighted ρ)
    let G := (∑ i ∈ X.indices,Real.sqrt (X.c i)*Real.sqrt (D i)*
      Real.sqrt (commonComponentGlobalCurlBudget X T y i))^2
    let K := commonM18NormConstant c C L A₀*K₀
    Γ ≤ ENNReal.ofReal (A₀*K₀) → E ≤ K₀ → G ≤ s*K₀ →
    2*ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal E+8*ENNReal.ofReal (L^2)*Γ ≤ ENNReal.ofReal K ∧
    2*commonBandLength c C*(1+C)*G+
      8*Components.traceConstant C*s*h^(49/100:ℝ)*(ENNReal.ofReal (4*L^2)*Γ).toReal ≤ s*K := by
  intro Γ E G K hΓ hE hG
  let P := commonBandLength c C
  let U := Components.traceConstant C
  have hP : 0 ≤ P := commonBandLength_nonneg B.hc B.hcc
  have hC := (B.hc.trans_le B.hcc).le
  have hU : 0 ≤ U := Components.traceConstant_nonneg hC
  have hR : 0 ≤ h^(49/100:ℝ) := Real.rpow_nonneg hh.1.le _
  have hR' : h^(49/100:ℝ) ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  have hs := B.hs
  have hp₁ : 0 ≤ 2*P+8*L^2*A₀ := by positivity
  have hp₂ : 0 ≤ 2*P*(1+C)+8*U*(4*L^2*A₀) := by positivity
  have hσ : 0 ≤ A₀*K₀ := mul_nonneg hA₀ hK₀
  refine ⟨?_,?_⟩
  · refine le_trans (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hE) _)
      (mul_le_mul_right hΓ _)) ?_
    change 2*ENNReal.ofReal P*ENNReal.ofReal K₀+8*ENNReal.ofReal (L^2)*ENNReal.ofReal (A₀*K₀) ≤ _
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*P),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*L^2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold K commonM18NormConstant
    change 2*P*K₀+8*L^2*(A₀*K₀) ≤ _
    nlinarith only [mul_nonneg hp₂ hK₀]
  · have hB : (ENNReal.ofReal (4*L^2)*Γ).toReal ≤ 4*L^2*(A₀*K₀) := by
      have hb := mul_le_mul_right hΓ (ENNReal.ofReal (4*L^2))
      rw [← ENNReal.ofReal_mul (show 0 ≤ 4*L^2 by positivity)] at hb
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      have hz : 0 ≤ (4*L^2)*(A₀*K₀) := mul_nonneg (by positivity) hσ
      rwa [ENNReal.toReal_ofReal hz] at h
    have hPre : 8*U*s*h^(49/100:ℝ) ≤ 8*U*s :=
      mul_le_of_le_one_right (by positivity) hR'
    have hBound := add_le_add (mul_le_mul_of_nonneg_left hG (show 0 ≤ 2*P*(1+C) by positivity))
      (mul_le_mul hPre hB ENNReal.toReal_nonneg (show 0 ≤ 8*U*s by positivity))
    refine hBound.trans ?_
    unfold K commonM18NormConstant
    change 2*P*(1+C)*(s*K₀)+8*U*s*(4*L^2*(A₀*K₀)) ≤ _
    calc
      _ = s*((2*P*(1+C)+8*U*(4*L^2*A₀))*K₀) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        apply mul_le_mul_of_nonneg_right _ hK₀
        exact le_add_of_nonneg_left hp₁

end YauGap.Geometry
