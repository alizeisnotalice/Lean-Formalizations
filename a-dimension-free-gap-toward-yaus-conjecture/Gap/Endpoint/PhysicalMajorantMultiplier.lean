module

public import Gap.Endpoint.ActualMajorantTest
public import Gap.Endpoint.WeakCutoffTestCost

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

/-- Multipliers for the actual weak reciprocal and differential
quotient of the response. The constants use only the two cutoff
heat costs. This applies both to (P:17) and (P:20). -/
theorem physical_majorant_cutoff_multiplier {n : ℕ} (hn : 0 < n)
    {ρ ζ Y : Amb n → ℝ} {dζ : Amb n → Amb n} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s t Hmass Hgrad : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
    (a b c : RoundDomain n)
    (hab : weightedH2X p h.1.continuous s a = weightedH2Value p b)
    (hbc : weightedH2X p h.1.continuous s b = weightedH2Value p c)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂weighted ρ, |weightedH2Value p a x| ≤ B)
    (hb : ∀ᵐ x ∂weighted ρ, |weightedH2Value p b x| ≤ B)
    (hc : ∀ᵐ x ∂weighted ρ, |weightedH2Value p c x| ≤ B)
    (hζ : VolumeHOne ζ dζ) (hζB : ∀ᵐ x ∂round n, |ζ x| ≤ 1) (hY : ContDiff ℝ ∞ Y)
    (hρHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(ζ y)^2) x ≤
      ENNReal.ofReal (s*Hmass))
    (hζHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ‖dζ y‖^2) x ≤
      ENNReal.ofReal Hgrad) :
    let β := 1-Real.exp (-1)
    let E := ∫ x, t⁻¹*(Y x)^2+‖gradS Y x‖^2 ∂round n
    let M := actualAmplitudeMajorant hn p h hs a b c
    (∫ x, (ζ x)^2*‖roundH2Gradient M x‖^2/(roundH2Value M x)^2*(Y x)^2 ∂round n) ≤
      (2*Hmass/β+8*(Hgrad/β+1))*E ∧
    (∫ x, (ζ x)^2*‖roundH2Gradient a x‖^2/(roundH2Value M x)^2*(Y x)^2 ∂round n) ≤
      (18*Hmass/β+80*(Hgrad/β+1))*E := by
  let μ := round n
  let q := ζ*Y
  let dq x := Y x • dζ x+ζ x • gradS Y x
  let M := actualAmplitudeMajorant hn p h hs a b c
  let β := 1-Real.exp (-1)
  let E := ∫ x, t⁻¹*(Y x)^2+‖gradS Y x‖^2 ∂μ
  have hρ₀ : ∀ᵐ x ∂μ, 0 ≤ ρ x := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  obtain ⟨hq,⟨N,hN,hqB⟩,hP,hQ⟩ := round_weak_cutoff_test_cost hn h.1.continuous hs ht hMass hGrad
    hρ₀ hζ hζB hY hρHeat hζHeat
  obtain ⟨hm,hf⟩ := actual_majorant_reciprocal_tests hn p h hs a b c hab hbc hB ha hb hc hq hN hqB
  have hEq (g : RoundDomain n) :
      (∫ x, (ζ x)^2*‖roundH2Gradient g x‖^2/(roundH2Value M x)^2*(Y x)^2 ∂μ) =
      ∫ x,q x^2*‖roundH2Gradient g x‖^2/(roundH2Value M x)^2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [q,Pi.mul_apply,mul_pow,div_eq_mul_inv]
    ring
  let G := ∫ x,‖dq x‖^2 ∂μ
  let P := ∫ x,ρ x*q x^2/s ∂μ
  change P ≤ (Hmass/β)*E at hP
  change G ≤ 2*(Hgrad/β+1)*E at hQ
  change _ ≤ 2*P+4*G at hm
  change _ ≤ 18*P+40*G at hf
  change (_ ≤ (2*Hmass/β+8*(Hgrad/β+1))*E) ∧
    (_ ≤ (18*Hmass/β+80*(Hgrad/β+1))*E)
  rw [hEq M,hEq a]
  constructor
  · exact hm.trans ((add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
      (mul_le_mul_of_nonneg_left hQ (by norm_num))).trans_eq (by ring))
  · exact hf.trans ((add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
      (mul_le_mul_of_nonneg_left hQ (by norm_num))).trans_eq (by ring))

end YauGap.Endpoint
