module

public import Gap.Angular.SingleCentralVectorProduct
public import Gap.Angular.ActualCentralWeight
public import Gap.Moving.ActualCentralProfileBand

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The original single-weight primitive cutoff gives the genuine W13
rank-one budget, including the collective derivative with the original
positive quartic law. -/
theorem actual_single_primitive_vector_dual
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    {t c C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : (768*C)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := centralBand (c/768) (768*C) s v t
    let f := actualCentralProfile c C
    let V x := scalePrimitive v t x/s
    let H x := f (V x)
    let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
    let W := obstacleWeight b (weightedH2Value p u)
    let dW := obstacleWeightedGrad b p u
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*768*Real.exp 1935000)
    RankOne.DualBound t (fun x ↦ ρ x • A x (H x • dW x+W x • dH x))
      (Real.sqrt (K*C*s)*
        (Real.sqrt (∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ)+
          Real.sqrt (∫ x in S,W x*⟪A x (dH x),dH x⟫_ℝ ∂weighted ρ))) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand (c/768) (768*C) s v t
  let f := actualCentralProfile c C
  let V x := scalePrimitive v t x/s
  let V' x := s⁻¹ • scalePrimitiveGradient v t x
  let H x := f (V x)
  let dH x := deriv f (V x) • V' x
  have hf : ContDiff ℝ ∞ f := movingCentralProfile_smooth _ _ _ _
  have hC : 0 < C := hc.trans_le hcC
  have ha : c/192 < c/96 := by linarith only [hc]
  have hb' : 4*C < 8*C := by linarith only [hC]
  have hfB (r : ℝ) : f r ∈ Icc 0 1 := movingCentralProfile_bounds _ _ _ _ _
  have hfC : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := c/192) (b := 8*C))
    intro r hr
    by_cases h₁ : r ≤ c/192
    · exact movingCentralProfile_zero ha hb' (Or.inl h₁)
    · exact movingCentralProfile_zero ha hb' (Or.inr (le_of_not_ge fun h₂ ↦ hr ⟨(lt_of_not_ge h₁).le,h₂⟩))
  have hV : VolumeHOne V V' := actual_normalized_primitive_HOne hn p h hs hε hb hM u q hq hq₀ hu ht htU
  have hH : VolumeHOne H dH := volumeHOne_comp_smooth_compact hV hf hfC
  have hHm := hH.1.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul p.weighted_le)
  have hHB (x : Amb n) : |H x| ≤ 1 := by
    change |f (V x)| ≤ 1
    rw [abs_of_nonneg (hfB _).1]
    exact (hfB _).2
  have hsmall₀ : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
    have hExp : 1 ≤ Real.exp (1920000:ℝ) := Real.one_le_exp (by norm_num)
    have hP := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ (768*C)*(2^52:ℝ)*t^48 by positivity)
    exact (by nlinarith only [hP,hsmall] : (768*C)*(2^52:ℝ)*t^48 ≤ 1)
  have hSupp : ∀ᵐ x ∂weighted ρ, x ∉ S → H x = 0 ∧ dH x = 0 := by
    filter_upwards [h.2.2.1.2.1] with x hx hxS
    have hF := (actual_central_profile_band hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall₀ hx).2
    have hZ : H x = 0 := le_antisymm (le_of_not_gt fun hPos ↦ hxS (hF hPos)) (hfB _).1
    have hMin : IsLocalMin f (V x) :=
      Eventually.of_forall (fun r ↦ by change H x ≤ f r; rw [hZ]; exact (hfB r).1)
    change H x = 0 ∧ deriv f (V x) • V' x = 0
    exact ⟨hZ,by rw [hMin.deriv_eq_zero,zero_smul]⟩
  have hc' : 0 < c/768 := by positivity
  have hcc' : c/768 ≤ 768*C := by linarith only [hc,hcC]
  have hR := actual_single_central_vector_product_dual hn p h hs hε hb hM u q hq hq₀ hu ht htU
    hc' hcc' hsmall hH hHm hHB hSupp
  dsimp only

  intro Y hY hTY
  exact (hR Y hY hTY).trans_eq (by congr 3; ring)

end YauGap.Geometry
