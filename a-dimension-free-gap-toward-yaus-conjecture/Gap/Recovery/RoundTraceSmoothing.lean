module

public import Gap.Recovery.RoundHeatWeak
public import Gap.Recovery.RoundPositiveTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Moving YauGap.Limit
open scoped InnerProductSpace ContDiff Topology

theorem shiftedRoundLoad_symmetric_pair {n : ℕ} (hn : 0 < n) (a : ℝ)
    (v w : RoundDomain n) :
    ⟪shiftedRoundLoad a 1 v, roundH2Value w⟫_ℝ =
      ⟪roundH2Value v, shiftedRoundLoad a 1 w⟫_ℝ := by
  simp only [shiftedRoundLoad, one_smul]
  change ⟪a • roundH2Value v + roundH2D n v, roundH2Value w⟫_ℝ =
    ⟪roundH2Value v, a • roundH2Value w + roundH2D n w⟫_ℝ
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    roundH2D_symmetric_pair hn v w]

/-- A self-adjoint smoothing operator commuting with the classical
round Laplacian commutes with the weak shifted equation. The comparison
uses only smooth graph tests and the actual density of these tests. -/
theorem shiftedRoundLoad_after_smoothing {n : ℕ} (hn : 0 < n) (a : ℝ)
    (S : Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n))
    (hSym : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ)
    (hComm : ∀ f : SmoothSphereTests n,
      let v := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
      ∃ w : RoundDomain n, roundH2Value w = S (roundH2Value v) ∧ roundH2D n w = S (roundH2D n v))
    (z w : RoundDomain n) (hW : roundH2Value w = S (roundH2Value z)) :
    shiftedRoundLoad a 1 w = S (shiftedRoundLoad a 1 z) := by
  let T := shiftedRoundLoad (n := n) a 1
  let J := (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n))
  let E : Set (Lp ℝ 2 (round n)) := {v | ⟪T w, v⟫_ℝ = ⟪S (T z), v⟫_ℝ}
  have hClosed : IsClosed E := isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)
  have hDens : DenseRange J := by
    simpa [J, shiftedRoundLoad] using
      denseRange_shiftedRoundLoad (n := n) hn (a := 1) (b := 0) zero_lt_one le_rfl
  have hTests := hDens.comp (smoothRoundH2_denseRange (round_support n)) J.continuous
  have hAll : ∀ u : Lp ℝ 2 (round n), u ∈ E := by
    intro u
    apply closure_minimal _ hClosed (hTests u)
    rintro _ ⟨f, rfl⟩
    let j := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
    obtain ⟨k, hJ, hD⟩ := hComm f
    have hT : T k = S (T j) := by
      simp only [T, shiftedRoundLoad, one_smul]
      change a • roundH2Value k + roundH2D n k =
        S (a • roundH2Value j + roundH2D n j)
      rw [hJ, hD, map_add, map_smul]
    change ⟪T w, roundH2Value j⟫_ℝ = ⟪S (T z), roundH2Value j⟫_ℝ
    rw [shiftedRoundLoad_symmetric_pair hn a w j, hW, hSym, ← hT,
      ← shiftedRoundLoad_symmetric_pair hn a z k, hJ, hSym]
  have hr := hAll (T w - S (T z))
  have hZero : ⟪T w - S (T z), T w - S (T z)⟫_ℝ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact hr
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)

/-- Smooth tests of an arbitrary L² positive shifted equation can use the
uniform positive trace bound. The named smoothing operators act on the
same physical L² space, preserve lower and upper bounds, and agree
with the round generator on smooth tests. -/
theorem round_positive_trace_with_smoothing {n : ℕ} (hn : 0 < n)
    (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (z : RoundDomain n) (f : Lp ℝ 2 (round n))
    (hEq : shiftedRoundLoad a 1 z = f)
    (hFPos : ∀ᵐ x ∂round n, 0 ≤ f x)
    (hZBound : ∀ᵐ x ∂round n, 0 ≤ roundH2Value z x ∧ roundH2Value z x ≤ B)
    {Y : Amb n → ℝ} (hY : ContDiff ℝ ∞ Y)
    (S : ℕ → Lp ℝ 2 (round n) →L[ℝ] Lp ℝ 2 (round n))
    (hSym : ∀ k u v, ⟪S k u, v⟫_ℝ = ⟪u, S k v⟫_ℝ)
    (hComm : ∀ (k : ℕ) (j : SmoothSphereTests n),
      let v := smoothRoundH2 (round n) (round_support n) j.val (SmoothSphereTests.smooth j)
      ∃ w : RoundDomain n, roundH2Value w = S k (roundH2Value v) ∧ roundH2D n w = S k (roundH2D n v))
    (hSmooth : ∀ k v, ∃ F : Amb n → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      S k v = (memLp_roundSupport (round_support n) hF.continuous).toLp F)
    (hPositive : ∀ k v, (∀ᵐ x ∂round n, 0 ≤ v x) → ∀ᵐ x ∂round n, 0 ≤ S k v x)
    (hUpper : ∀ k v, (∀ᵐ x ∂round n, v x ≤ B) → ∀ᵐ x ∂round n, S k v x ≤ B)
    (hLimit : Tendsto (fun k => S k f) atTop (𝓝 f)) :
    (∫ x, f x * Y x ^ 2 ∂round n) ≤
      B * ∫ x, a * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  choose F hF hFRep using fun k => hSmooth k f
  choose U hU hURep using fun k => hSmooth k (roundH2Value z)
  have hFRepAE (k : ℕ) : S k f =ᵐ[round n] F k := by
    rw [hFRep k]
    exact MemLp.coeFn_toLp _
  have hURepAE (k : ℕ) : S k (roundH2Value z) =ᵐ[round n] U k := by
    rw [hURep k]
    exact MemLp.coeFn_toLp _
  apply round_positive_trace_of_shiftedApproximation hn f Y a B hY ha hB F U
    (fun k => (hF k).continuous) hU
  · intro k
    filter_upwards [hPositive k f hFPos, hFRepAE k] with x hx he
    exact he ▸ hx
  · intro k
    filter_upwards [hPositive k (roundH2Value z) (hZBound.mono fun x hx => hx.1),
      hUpper k (roundH2Value z) (hZBound.mono fun x hx => hx.2), hURepAE k] with x hx hy he
    exact he ▸ ⟨hx, hy⟩
  · intro k
    let w := smoothRoundH2 (round n) (round_support n) (U k) (hU k)
    have hW : roundH2Value w = S k (roundH2Value z) := (hURep k).symm
    have hw := shiftedRoundLoad_after_smoothing hn a (S k) (hSym k) (hComm k) z w hW
    rw [hEq] at hw
    have he := shiftedRoundLoad_smooth_ae a 1 (hU k)
    rw [show shiftedRoundLoad a 1 w = S k f from hw] at he
    exact (hFRepAE k).symm.trans (he.mono fun x hx => by simpa only [one_mul] using hx)
  · simpa only [← hFRep] using hLimit

end YauGap.Recovery
