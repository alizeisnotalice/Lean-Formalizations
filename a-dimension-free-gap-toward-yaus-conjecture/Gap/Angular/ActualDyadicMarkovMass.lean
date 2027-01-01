module

public import Gap.Angular.MaskAggregateNorm

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weightedPhysicalResolvent_nonnegative (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (a : Lp ℝ 2 (weighted ρ))
    (ha : ∀ᵐ x ∂weighted ρ, 0 ≤ a x) :
    ∀ᵐ x ∂weighted ρ, 0 ≤ weightedPhysicalResolvent hn p h.1.continuous hs a x := by
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  have ha' : ∀ᵐ x ∂weighted ρ, (0 : Lp ℝ 2 (weighted ρ)) x ≤ a x := by
    filter_upwards [ha,Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx h0
    simpa only [h0,Pi.zero_apply] using hx
  have hb := weightedPhysicalResolvent_mono_ae hn p h hs ha'
  change ∀ᵐ x ∂weighted ρ, P 0 x ≤ P a x at hb
  rw [map_zero] at hb
  filter_upwards [hb,Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx h0
  rwa [h0] at hx

theorem weightedPhysicalResolvent_mass_contract (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (a : Lp ℝ 2 (weighted ρ)) :
    ‖weightedPhysicalResolvent hn p h.1.continuous hs a‖ ≤ ‖a‖ := by
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let R := weightedGraphShift hn p h.1.continuous hs
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  have he := weighted_resolvent_quadratic hn h p hs a a
  change ⟪P a,a⟫_ℝ = ⟪P a,P a⟫_ℝ + s*⟪G (R.symm a),G (R.symm a)⟫_ℝ at he
  simp only [real_inner_self_eq_norm_sq] at he
  have hBound := real_inner_le_norm (P a) a
  have hPos := mul_nonneg hs.le (sq_nonneg ‖G (R.symm a)‖)
  change ‖P a‖ ≤ ‖a‖
  by_cases hz : ‖P a‖ = 0
  · simpa only [hz] using norm_nonneg a
  · have hp := lt_of_le_of_ne (norm_nonneg (P a)) (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hBound,he,hPos]

/-- The operator comparison of both symmetric Markov pairings in (5.3)
for the actual weighted resolvent on L². -/
theorem actual_dyadic_markov_pairing (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (a : Lp ℝ 2 (weighted ρ))
    (z : ℤ → Lp ℝ 2 (weighted ρ)) (aS : Lp ℝ 2 (weighted ρ))
    (hZ : ∀ l, z l =ᵐ[weighted ρ] fun x ↦ amplitudeMask χ j l (a x))
    (hA : aS =ᵐ[weighted ρ] fun x ↦ amplitudeMaskAggregate χ j S (a x)) :
    let P := weightedPhysicalResolvent hn p h.1.continuous hs
    let E := (80 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ‖a‖^2
    |(∑ l ∈ S, ⟪z l,P (z l)⟫_ℝ) - ⟪aS,P a⟫_ℝ| ≤ E ∧
    |(∑ l ∈ S, ⟪z l,P (P (z l))⟫_ℝ) - ⟪aS,P (P a)⟫_ℝ| ≤ E := by
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  have := h.2.2.1.1
  have hPos := weightedPhysicalResolvent_nonnegative hn p h hs
  have hSym := weighted_resolvent_symmetric hn h p hs
  have hOne := weighted_resolvent_one hn h p hs
  have hLift (T : Lp ℝ 2 (weighted ρ) →L[ℝ] Lp ℝ 2 (weighted ρ))
      (hPosT : ∀ q, (∀ᵐ x ∂weighted ρ, 0 ≤ q x) → ∀ᵐ x ∂weighted ρ, 0 ≤ T q x)
      (hSymT : T.IsSymmetric) (hOneT : T (lpOne (weighted ρ)) = lpOne (weighted ρ)) :
      |(∑ l ∈ S, ⟪z l,T (z l)⟫_ℝ) - ⟪aS,T a⟫_ℝ| ≤
      (80 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ‖a‖^2 := by
    obtain ⟨w,b,hw,hb,he⟩ := lp_amplitudeMask_markov_error T hPosT hSymT hOneT hχ hL hsupp hj S a
    have eqZ (l : ℤ) : z l = w l := Lp.ext ((hZ l).trans (hw l).symm)
    have eqA : aS = b := Lp.ext (hA.trans hb.symm)
    simpa only [eqZ,eqA] using he
  have hPos₂ (q : Lp ℝ 2 (weighted ρ)) (hq : ∀ᵐ x ∂weighted ρ, 0 ≤ q x) :
      ∀ᵐ x ∂weighted ρ, 0 ≤ (P.comp P) q x :=
    hPos (P q) (hPos q hq)
  have hSym₂ : (P.comp P).IsSymmetric := by
    intro f g
    change ⟪P (P f),g⟫_ℝ = ⟪f,P (P g)⟫_ℝ
    have hp (u v : Lp ℝ 2 (weighted ρ)) : ⟪P u,v⟫_ℝ = ⟪u,P v⟫_ℝ := hSym u v
    rw [hp (P f) g,hp f (P g)]
  have hOne₂ : (P.comp P) (lpOne (weighted ρ)) = lpOne (weighted ρ) := by
    change P (P (lpOne (weighted ρ))) = _
    rw [hOne,hOne]
  exact ⟨hLift P hPos hSym hOne,hLift (P.comp P) hPos₂ hSym₂ hOne₂⟩

theorem actual_dyadic_response_mass_gap (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hBound : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (a : Lp ℝ 2 (weighted ρ))
    (z : ℤ → Lp ℝ 2 (weighted ρ)) (aS : Lp ℝ 2 (weighted ρ))
    (hZ : ∀ l, z l =ᵐ[weighted ρ] fun x ↦ amplitudeMask χ j l (a x))
    (hA : aS =ᵐ[weighted ρ] fun x ↦ amplitudeMaskAggregate χ j S (a x)) :
    let P := weightedPhysicalResolvent hn p h.1.continuous hs
    (∑ l ∈ S, ‖(2 : ℝ) • P (z l)-z l‖^2) ≤
      3*((4*(j : ℝ)+1)*‖a‖)*‖(2 : ℝ) • P a-a‖ +
        8*((80 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ‖a‖^2) := by
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  have hM := amplitudeMasks_mass_pairing a aS z S hA hZ
  have hB := amplitudeMaskAggregate_norm_le a aS hsupp hBound hj S hA
  obtain ⟨hFirst,hSecond⟩ := actual_dyadic_markov_pairing hn p h hs hχ hL hsupp hj S a z aS hZ hA
  have he := dyadic_mass_error_of_pairings P (weighted_resolvent_symmetric hn h p hs)
    (weightedPhysicalResolvent_mass_contract hn p h hs) S z a aS _ hM hFirst hSecond
  refine he.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (norm_nonneg _)

end YauGap.Selection
