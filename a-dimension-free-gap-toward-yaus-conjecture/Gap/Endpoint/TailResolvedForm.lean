module

public import Gap.Endpoint.TailPositivePart
public import Gap.Endpoint.TailScalarForm

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry InnerProductSpace YauGap.Limit
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem clippedLp_difference_bound (h : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {c e : ℝ} (_he : 0 ≤ e) (hErr : ∀ x, |φ x-max (x-c) 0| ≤ e/2)
    (u : RoundDomain n) :
    let τ := weighted ρ
    let _ : IsProbabilityMeasure τ := h.2.2.1.1
    let V := weightedH2Value p
    let w := smoothRoundH2 (round n) (round_support n) f hf
    let z := smoothRoundH2 (round n) (round_support n) (φ ∘ f) (hφ.comp hf)
    let G := Lp.posPart (V u - Lp.const 2 τ c)
    ‖V z-G‖^2 ≤ 2*‖V w-V u‖^2+e^2 := by
  dsimp only
  let τ := weighted ρ
  let _ := h.2.2.1.1
  let V := weightedH2Value p
  let w := smoothRoundH2 (round n) (round_support n) f hf
  let z := smoothRoundH2 (round n) (round_support n) (φ ∘ f) (hφ.comp hf)
  let W := V u - Lp.const 2 τ c
  let G := Lp.posPart W
  let d := V w - V u
  let b := V z-G
  have h₀ : ∀ᵐ x ∂τ, |b x| ≤ |d x|+e/2 := by
    filter_upwards [weightedH2Value_smooth_ae p (hφ.comp hf),weightedH2Value_smooth_ae p hf,
      Lp.coeFn_sub (V z) G,Lp.coeFn_sub (V w) (V u),Lp.coeFn_posPart W,
      Lp.coeFn_sub (V u) (Lp.const 2 τ c),Lp.coeFn_const 2 τ c] with x hZ hW hB hD hG hC hc
    change |(V z-G) x| ≤ |(V w-V u) x|+e/2
    rw [hB,hD,Pi.sub_apply,Pi.sub_apply,hZ,hW,hG,hC,Pi.sub_apply,hc]
    have hmax := abs_max_sub_max_le_abs (f x-c) (V u x-c) (0:ℝ)
    rw [sub_sub_sub_cancel_right] at hmax
    calc
      _ ≤ |φ (f x)-max (f x-c) 0|+|max (f x-c) 0-max (V u x-c) 0| := by
        simpa only [Function.comp_apply,Function.const_apply,sub_add_sub_cancel] using
          abs_add_le (φ (f x)-max (f x-c) 0) (max (f x-c) 0-max (V u x-c) 0)
      _ ≤ _ := by linarith only [hErr (f x),hmax]
  have h₁ : ∀ᵐ x ∂τ, ‖b x‖^2 ≤ 2*‖d x‖^2+e^2 := by
    filter_upwards [h₀] with x hx
    simp only [Real.norm_eq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg (b x)) hx 2
    nlinarith only [hsq,sq_nonneg (|d x|-e/2),sq_nonneg e]
  have hb := lp_norm_sq_eq_of_ae b (⇑b) EventuallyEq.rfl
  have hd := lp_norm_sq_eq_of_ae d (⇑d) EventuallyEq.rfl
  have hi : Integrable (fun x => ‖d x‖^2) τ := (Lp.memLp d).integrable_norm_pow (p := 2) (by norm_num)
  change ‖b‖^2 ≤ 2*‖d‖^2+e^2
  rw [hb,hd]
  exact (integral_mono_ae ((Lp.memLp b).integrable_norm_pow (p := 2) (by norm_num))
    ((hi.const_mul 2).add (integrable_const (e^2))) h₁).trans_eq (by
      calc
        _ = (∫ x, 2*‖d x‖^2 ∂τ)+(∫ _ : Amb n, e^2 ∂τ) :=
          integral_add (hi.const_mul 2) (integrable_const (e^2))
        _ = _ := by rw [integral_const_mul,integral_const,probReal_univ,one_smul])

/-- Actual shifted positive part followed by the physical resolvent
contracts the three-term form norm for arbitrary weak H² graph data.
The threshold is nonnegative, and the bound carries no threshold-sized
mass term. -/
theorem graphClipNorm_tail_positive_resolvent (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s r c : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hc : 0 ≤ c)
    (u : RoundDomain n) :
    let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    let P := (weightedGraphShift hn p h.1.continuous hr).symm
    let G := Lp.posPart (weightedH2Value p u - Lp.const 2 (weighted ρ) c)
    graphClipNorm p h s (P G) ≤ graphClipNorm p h s u := by
  dsimp only
  let _ := h.2.2.1.1
  let P := (weightedGraphShift hn p h.1.continuous hr).symm
  let V := weightedH2Value p
  let lift (f : SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) f.val
    (SmoothSphereTests.smooth f)
  let G := Lp.posPart (V u - Lp.const 2 (weighted ρ) c)
  obtain ⟨w,hw,hwLim⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hw
  have hLift : Tendsto (lift ∘ f) atTop (𝓝 u) := hwLim.congr fun j => (hf j).symm
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hεLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφV hφE hφD using fun j => exists_smooth_tail_positive_part (hε j) hc
  let z (j : ℕ) := smoothRoundH2 (round n) (round_support n) (φ j ∘ (f j).val)
    ((hφ j).comp (SmoothSphereTests.smooth (f j)))
  have hN := (V.continuous.continuousAt.tendsto.comp hLift).sub (tendsto_const_nhds (x := V u))
  have hBound (j : ℕ) : ‖V (z j)-G‖^2 ≤ 2*‖V (lift (f j))-V u‖^2+(ε j)^2 :=
    clippedLp_difference_bound h p (SmoothSphereTests.smooth (f j)) (hφ j) (hε j).le (hφE j) u
  have hValue : Tendsto (fun j => V (z j)) atTop (𝓝 G) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hHi : Tendsto (fun j => 2*‖V (lift (f j))-V u‖^2+(ε j)^2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ (0:ℕ)),
        mul_zero,add_zero] using ((hN.norm.pow 2).const_mul 2).add (hεLim.pow 2)
    have hz := squeeze_zero (fun j => sq_nonneg ‖V (z j)-G‖) hBound hHi
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt
  have h₁ := (graphClipNorm_continuous p h s).continuousAt.tendsto.comp
    (P.continuous.continuousAt.tendsto.comp hValue)
  have h₂ : Tendsto (fun j => graphClipNorm p h s (lift (f j))+ε j/2)
      atTop (𝓝 (graphClipNorm p h s u)) := by
    simpa only [Function.comp_apply,zero_div,add_zero] using
      ((graphClipNorm_continuous p h s).continuousAt.tendsto.comp hLift).add (hεLim.div_const 2)
  apply le_of_tendsto_of_tendsto h₁ h₂
  exact Eventually.of_forall fun j => by
    apply (graphClipNorm_resolvent_of_nonneg hn p h hr hs (z j)).trans
    dsimp only [lift]
    rw [graphClipNorm_smooth hn p h s ((hφ j).comp (SmoothSphereTests.smooth (f j))),
      graphClipNorm_smooth hn p h s (SmoothSphereTests.smooth (f j))]
    exact smoothFormNorm_scalar_clipping hn h hs (by positivity) (SmoothSphereTests.smooth (f j)) (hφ j)
      (fun x => by rw [abs_of_nonneg (hφV j x).1]; exact (hφV j x).2) (hφD j)

end YauGap.Endpoint
