module

public import Gap.Angular.ClippingGraphNorm

open Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Moving YauGap.Geometry YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem positiveThreshold_lp_close (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε) :
    let w := smoothRoundH2 (round n) (round_support n) f hf
    let u := smoothRoundH2 (round n) (round_support n) (positiveThreshold ε f) (positiveThreshold_smooth hf hε)
    ‖weightedH2Value p u - absoluteWeighted (weightedH2Value p w)‖ ≤ 2*ε := by
  dsimp only
  let τ := weighted ρ
  have hτ := h.2.2.1.1
  let z := weightedH2Value p
    (smoothRoundH2 (round n) (round_support n) (positiveThreshold ε f) (positiveThreshold_smooth hf hε))
  let V := weightedH2Value p (smoothRoundH2 (round n) (round_support n) f hf)
  let W := absoluteWeighted V
  have hz : z =ᵐ[τ] positiveThreshold ε f := weightedH2Value_smooth_ae p (positiveThreshold_smooth hf hε)
  have hV : V =ᵐ[τ] f := weightedH2Value_smooth_ae p hf
  have hW : W =ᵐ[τ] fun x ↦ |f x| := (absoluteWeighted_ae V).trans (hV.mono fun x hx ↦ congrArg abs hx)
  have hZW : z-W =ᵐ[τ] fun x ↦ positiveThreshold ε f x - |f x| := by
    filter_upwards [Lp.coeFn_sub z W, hz,hW] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3]
  change ‖z-W‖ ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [lp_norm_sq_eq_of_ae _ _ hZW]
  have hi : Integrable (fun x ↦ ‖positiveThreshold ε f x - |f x|‖^2) τ :=
    h.2.2.1.integrable (((positiveThreshold_smooth hf hε).continuous.sub hf.continuous.abs).norm.pow 2)
  have hBound : ∀ x : Amb n, ‖positiveThreshold ε f x - |f x|‖^2 ≤ (2*ε)^2 := by
    intro x
    obtain ⟨hL,hU⟩ := positiveThreshold_bounds hε f x
    rw [Real.norm_of_nonneg (by linarith only [hL,hε])]
    exact pow_le_pow_left₀ (by linarith only [hL,hε]) (by linarith only [hU]) 2
  have hh := integral_mono hi (integrable_const ((2*ε)^2)) hBound
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hh

theorem graphClipNorm_absolute_resolvent_of_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    let w := smoothRoundH2 (round n) (round_support n) f hf
    graphClipNorm p h c ((weightedGraphShift hn p h.1.continuous hs).symm
        (absoluteWeighted (weightedH2Value p w))) ≤ graphClipNorm p h c w := by
  dsimp only
  let w := smoothRoundH2 (round n) (round_support n) f hf
  let V := weightedH2Value p
  let R := weightedGraphShift hn p h.1.continuous hs
  let M := absoluteWeighted (V w)
  let ε (j : ℕ) : ℝ := 1/((j : ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  let f' (j : ℕ) := smoothRoundH2 (round n) (round_support n) (positiveThreshold (ε j) f)
    (positiveThreshold_smooth hf (hε j))
  have hT : Tendsto (fun j ↦ ε j) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hN : Tendsto (fun j ↦ V (f' j)) atTop (𝓝 M) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hT.const_mul 2) (fun _ ↦ norm_nonneg _)
      (fun j ↦ positiveThreshold_lp_close p h hf (hε j))
  have hRes := R.symm.continuous.tendsto (x := M) |>.comp hN
  have hNorm := (graphClipNorm_continuous p h c).tendsto (x := R.symm M) |>.comp hRes
  have hBound (j : ℕ) : graphClipNorm p h c (R.symm (V (f' j))) ≤
      graphClipNorm p h c w + 2*ε j := by
    have hC := graphClipNorm_resolvent_of_nonneg hn p h hs hc (f' j)
    apply hC.trans
    rw [graphClipNorm_smooth hn p h c (positiveThreshold_smooth hf (hε j)),
      graphClipNorm_smooth hn p h c hf]
    exact positiveThreshold_formNorm hn h hc hf (hε j)
  exact le_of_tendsto_of_tendsto hNorm
    (by simpa only [mul_zero,add_zero] using (hT.const_mul 2).const_add (graphClipNorm p h c w))
    (Eventually.of_forall hBound)

theorem graphClipNorm_absolute_resolvent (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    let w := smoothRoundH2 (round n) (round_support n) f hf
    graphClipNorm p h s ((weightedGraphShift hn p h.1.continuous hs).symm
        (absoluteWeighted (weightedH2Value p w))) ≤ graphClipNorm p h s w :=
  graphClipNorm_absolute_resolvent_of_nonneg hn p h hs hs.le hf

theorem graphClipNorm_one (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (s : ℝ) : graphClipNorm p h s (oneGraph n) = 1 := by
  have := h.2.2.1.1
  unfold oneGraph
  rw [graphClipNorm_smooth hn p h s contDiff_const]
  simp [smoothFormNorm,massSq,energy,roundGradSq,gradS,gradient,Measure.real]

set_option maxHeartbeats 450000 in
/-- The majorant belongs to the genuine weighted Sobolev graph with its
three-term form norm bounded independently of the density and dimension. -/
theorem actualAmplitudeMajorant_formNorm (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {a b c : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    let a' := smoothRoundH2 (round n) (round_support n) a ha
    let b' := smoothRoundH2 (round n) (round_support n) b hb
    let c' := smoothRoundH2 (round n) (round_support n) c hc
    graphClipNorm p h s (actualAmplitudeMajorant hn p h hs a' b' c') ≤
      1 + 3*smoothFormNorm n ρ A s a + 2*smoothFormNorm n ρ A s b + smoothFormNorm n ρ A s c := by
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
  have hC : N w ≤ smoothFormNorm n ρ A s c :=
    (graphClipNorm_absolute_resolvent hn p h hs hc).trans_eq (graphClipNorm_smooth hn p h s hc)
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
