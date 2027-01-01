module
public import Gap.Recovery.RoundSkew

/-! # Lemma 8.1. The two-slot norm of the skew covariant derivative -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Recovery

theorem lemma_8_1 {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {Y : Amb n → Amb n} {piField : Amb n → End n} {q : Amb n → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hPi : ContDiff ℝ ∞ piField) (hq : ContDiff ℝ ∞ q)
    (ht : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    (hp : ∀ x, ‖x‖ = Real.sqrt n → ∀ v, ⟪piField x v,x⟫_ℝ = 0)
    (hr : ∀ x, ‖x‖ = Real.sqrt n → piField x x = 0)
    (hs : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪piField x u,v⟫_ℝ = ⟪u,piField x v⟫_ℝ)
    (he : ∀ x, ‖x‖ = Real.sqrt n →
      LinearMap.trace ℝ (Amb n) (piField x).toLinearMap = q x ∧ q x = -s * divS Y x) :
    let G := fun x => orthonormalMatrix (covD Y x)
    let P := fun x => orthonormalMatrix (piField x)
    let T : Amb n → End n := fun x => q x • proj x - piField x
    s ^ 2 * (∫ x, tensorSq (skewPart (G x)) ∂round n) =
      (∫ x, tensorSq (s • symPart (G x) + P x) ∂round n) +
      (∫ x, q x ^ 2 - tensorSq (P x) ∂round n) +
      s ^ 2 * (∫ x, ‖Y x‖ ^ 2 ∂round n) -
      2 * s * ∫ x, ⟪divTensor T x, Y x⟫_ℝ ∂round n := by
  by_cases h : s = 0
  · subst s
    have eq : (∫ x, q x ^ 2 - tensorSq (orthonormalMatrix (piField x)) ∂round n) =
        -(∫ x, tensorSq (orthonormalMatrix (piField x)) ∂round n) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [round_support n] with z hz
      simp [(he z hz).2]
    simp [eq]
  · exact round_skew_gradient (by omega) s h hY hPi hq ht hp hr hs he

end YauGap.Paper
