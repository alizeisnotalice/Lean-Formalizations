module

public import Gap.Geometry.CommonM6GradientLog
public import Gap.Moving.ActualMovingAngularFTC
public import Gap.Angular.ActualW16ProfileEnergy

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_m6_profile_plateau (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C t : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t) (htU : 2*t ≤ X.U)
    (hsmall : C*(2^52:ℝ)*t^48 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hB : x ∈ centralBand c C s X.scale t) :
    actualCentralProfile c C (scalePrimitive X.scale t x/s) = 1 := by
  have hC := hc.trans_le hcc
  have ha : c/192 < c/96 := by linarith only [hc]
  have hb₀ : 4*C < 8*C := by linarith only [hC]
  have hv := (X.temporal hs hx ht htU).1
  have hPrim := actual_common_primitive_bounds X hs ht htU hx
  have hCeil : X.scale t x ≤ scaleCeiling s t/(2^52:ℝ) := by
    refine hB.2.trans ?_
    unfold scaleCeiling
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2^52)).2
    apply (le_div_iff₀ (pow_pos ht 48)).2
    have h := mul_le_mul_of_nonneg_right hsmall hs.le
    nlinarith only [h]
  have hL : c/96 ≤ scalePrimitive X.scale t x/s := by
    apply (le_div_iff₀ hs).2
    linarith only [hPrim.2.1,hB.1]
  have hU : scalePrimitive X.scale t x/s ≤ 4*C := by
    apply (div_le_iff₀ hs).2
    linarith only [hPrim.2.2 hCeil,hB.2]
  exact movingCentralProfile_unit ha hb₀ ⟨hL,hU⟩

theorem common_m6_profile_support {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∀ r ∉ Icc (c/192) (8*C),actualCentralProfile c C r = 0 := by
  have hC := hc.trans_le hcc
  intro r hr
  apply movingCentralProfile_zero (by linarith only [hc]) (by linarith only [hC])
  exact (not_and_or.mp hr).imp le_of_not_ge le_of_not_ge

end YauGap.Geometry
