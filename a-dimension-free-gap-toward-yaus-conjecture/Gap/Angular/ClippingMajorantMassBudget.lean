module

public import Gap.Angular.ClippingMajorantBudget

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Endpoint YauGap.Moving YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem sqrt_sum_le_sum_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem absoluteWeighted_norm_sq (f : Lp ℝ 2 (weighted ρ)) :
    ‖absoluteWeighted f‖^2 = ‖f‖^2 := by
  rw [lp_norm_sq_eq_of_ae _ _ (absoluteWeighted_ae f),
    lp_norm_sq_eq_of_ae _ _ (EventuallyEq.rfl : f =ᵐ[weighted ρ] (f : Amb n → ℝ))]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Real.norm_eq_abs,abs_abs])

theorem graphClipNorm_abs_input_no_gradient (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    let w := smoothRoundH2 (round n) (round_support n) f hf
    let a := absoluteWeighted (weightedH2Value p w)
    graphClipNorm p h s ((weightedGraphShift hn p h.1.continuous hs).symm a) ≤
      smoothFormNorm n ρ A 0 f + Real.sqrt (massSq (weighted ρ) f) := by
  dsimp only
  let w := smoothRoundH2 (round n) (round_support n) f hf
  let a := absoluteWeighted (weightedH2Value p w)
  let u := (weightedGraphShift hn p h.1.continuous hs).symm a
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  have hG : s*‖G u‖^2 ≤ ‖a‖^2 := weightedGraphShift_grad_le_mass hn p h hs a
  have hm : ‖a‖^2 = massSq (weighted ρ) f := by
    rw [absoluteWeighted_norm_sq]
    simpa only [massSq,Real.norm_eq_abs,sq_abs] using
      lp_norm_sq_eq_of_ae _ _ (weightedH2Value_smooth_ae p hf)
  have hC : graphClipNorm p h 0 u ≤ smoothFormNorm n ρ A 0 f :=
    (graphClipNorm_absolute_resolvent_of_nonneg hn p h hs le_rfl hf).trans_eq
      (graphClipNorm_smooth hn p h 0 hf)
  have he : graphClipForm p h s u u = graphClipForm p h 0 u u + s*‖G u‖^2 := by
    simp only [graphClipForm_apply,zero_mul,add_zero,real_inner_self_eq_norm_sq,G]
  change Real.sqrt (graphClipForm p h s u u) ≤ _
  rw [he]
  calc
    _ ≤ graphClipNorm p h 0 u + Real.sqrt (s*‖G u‖^2) := by
      exact sqrt_sum_le_sum_sqrt (graphClipForm_nonneg hn p h le_rfl u)
        (mul_nonneg hs.le (sq_nonneg _))
    _ ≤ _ := add_le_add hC (Real.sqrt_le_sqrt (hG.trans_eq hm))

set_option maxHeartbeats 450000 in
/-- A stronger majorant budget. The third charge requires only its
weighted mass and stress form, so no fourth response is needed. -/
theorem actualAmplitudeMajorant_formNorm_massBudget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {a b c : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    let a' := smoothRoundH2 (round n) (round_support n) a ha
    let b' := smoothRoundH2 (round n) (round_support n) b hb
    let c' := smoothRoundH2 (round n) (round_support n) c hc
    graphClipNorm p h s (actualAmplitudeMajorant hn p h hs a' b' c') ≤
      1 + 3*smoothFormNorm n ρ A s a + 2*smoothFormNorm n ρ A s b +
        (smoothFormNorm n ρ A 0 c + Real.sqrt (massSq (weighted ρ) c)) := by
  dsimp only
  have := h.2.2.1.1
  let V := weightedH2Value p
  let R := weightedGraphShift hn p h.1.continuous hs
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let a' := smoothRoundH2 (round n) (round_support n) a ha
  let b' := smoothRoundH2 (round n) (round_support n) b hb
  let c' := smoothRoundH2 (round n) (round_support n) c hc
  let u := R.symm (absoluteWeighted (V a'))
  let v := R.symm (absoluteWeighted (V b'))
  let w := R.symm (absoluteWeighted (V c'))
  let z := R.symm (V u)
  let y := R.symm (V z)
  let N := graphClipNorm p h s
  have hA : N u ≤ smoothFormNorm n ρ A s a :=
    (graphClipNorm_absolute_resolvent hn p h hs ha).trans_eq (graphClipNorm_smooth hn p h s ha)
  have hB : N v ≤ smoothFormNorm n ρ A s b :=
    (graphClipNorm_absolute_resolvent hn p h hs hb).trans_eq (graphClipNorm_smooth hn p h s hb)
  have hC : N w ≤ smoothFormNorm n ρ A 0 c + Real.sqrt (massSq (weighted ρ) c) :=
    graphClipNorm_abs_input_no_gradient hn p h hs hc
  have hZ : N z ≤ N u := graphClipNorm_resolvent hn p h hs u
  have hY : N y ≤ N z := graphClipNorm_resolvent hn p h hs z
  have h1 : R.symm (Lp.const 2 (weighted ρ) (1 : ℝ)) = oneGraph n := by
    have hx : R (oneGraph n) = lpOne (weighted ρ) := by
      rw [weightedGraphShift_apply,weightedValue_oneGraph,weightedX_oneGraph,add_zero]
    change R.symm (lpOne (weighted ρ)) = _
    rw [← hx,R.symm_apply_apply]
  have hEq : actualAmplitudeMajorant hn p h hs a' b' c' =
      oneGraph n + (u + (2 : ℝ) • v + w) + z + y := by
    change R.symm (Lp.const 2 (weighted ρ) 1 +
      (absoluteWeighted (V a') + 2 • absoluteWeighted (V b') + absoluteWeighted (V c')) +
      P (absoluteWeighted (V a')) + P (P (absoluteWeighted (V a')))) = _
    simp only [map_add,map_smul,h1]
    rfl
  rw [hEq]
  exact seminorm_weighted_sum_bound (graphClipSeminorm hn p h hs.le) (oneGraph n) u v w z y
    _ _ _ (graphClipNorm_one hn p h s) hA hB hC hZ hY

end YauGap.Selection
