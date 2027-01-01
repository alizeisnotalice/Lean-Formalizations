module
public import Gap.Recovery.RoundTwoStress
public import Gap.Core.SmoothResolvent

/-! # Lemma 8.2. Two-stress identity and the resolvent cross term -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Moving YauGap.Selection YauGap.Recovery YauGap.Limit

/-- The last conclusion uses the inverse on the full weighted space. In
particular all smooth G have smooth representatives of P G. -/
theorem lemma_8_2 {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (hs : 0 < s)
    {ρ F L b w p : Amb n → ℝ} {A U : Amb n → End n}
    (h : SmoothPair ρ A) (hU : IsRoundSymmetricTensor U)
    (hF : ContDiff ℝ ∞ F) (hL : ContDiff ℝ ∞ L) (hb : ContDiff ℝ ∞ b)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (hTraceU : ∀ x, ‖x‖ = Real.sqrt n → LinearMap.trace ℝ (Amb n) (U x).toLinearMap = p x)
    (hFcharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * b x = -s * lapS F x)
    (hLcharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * w x - p x = -s * lapS L x) :
    (let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
     let C : Amb n → End n := fun x => roundChargeTensor ρ A w x - U x
     let R := twoStressR ρ A U w p
     let Z := correctedTensor ρ A s F b
     let Zo : Amb n → End n := fun x => s • hessS L x + C x
     let Y : Amb n → Amb n := fun x => F x • gradS L x - L x • gradS F x
     0 = -s⁻¹ * (∫ x, ⟪J (F x • Zo x - L x • Z x), J (Z x)⟫_ℝ ∂round n)
      - s⁻¹ * (∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) *
          (1 - hsSq (complement A x)) ∂round n)
      + s⁻¹ * (∫ x, F x * b x * (p x - ⟪J (complement A x), J (U x)⟫_ℝ) ∂weighted ρ)
      - s * (∫ x, ⟪gradS F x, Y x⟫_ℝ ∂round n)
      + (∫ x, F x * ⟪divTensor R x, gradS F x⟫_ℝ +
          ⟪R x (gradS F x), gradS F x⟫_ℝ ∂round n)
      + ∫ x, ⟪A x (F x • gradS b x - b x • gradS F x), gradS L x⟫_ℝ -
          2 * L x * ⟪A x (gradS b x), gradS F x⟫_ℝ ∂weighted ρ) ∧
    (∃ q : RoundDensityBounds ρ,
      (∀ g : SmoothSphereTests n, ∃ f : SmoothSphereTests n, smoothValue q f =
        weightedPhysicalResolvent (by omega : 0 < n) q h.1.continuous hs (smoothValue q g)) ∧
      ∀ (G : Amb n → ℝ) (hG : ContDiff ℝ ∞ G),
        smoothValue q ⟨F,hF⟩ =
          weightedPhysicalResolvent (by omega : 0 < n) q h.1.continuous hs (smoothValue q ⟨G,hG⟩) →
        ∀ x, ‖x‖ = Real.sqrt n → b x = G x - F x ∧
          F x • gradS b x - b x • gradS F x = F x • gradS G x - G x • gradS F x) := by
  have hn' : 0 < n := by omega
  refine ⟨round_twoStress hn' s hs h hU hF hL hb hw hp hTraceU hFcharge hLcharge,?_⟩
  obtain ⟨q⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  exact ⟨q,smooth_resolvent_exists hn' h q hs,
    fun _ hG => smooth_resolvent_cross hn' h q hs hF hG hb hFcharge⟩

end YauGap.Paper
