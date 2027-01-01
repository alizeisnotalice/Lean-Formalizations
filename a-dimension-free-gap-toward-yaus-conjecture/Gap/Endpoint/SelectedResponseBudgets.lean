module

public import Gap.Endpoint.GraphDefect
public import Gap.Selection.SmoothEndpointSelection
public import Gap.Angular.AngularIntegrals

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry Moving Selection
open scoped ContDiff InnerProductSpace Topology

theorem smooth_half_defect_sq_le {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g / 2) ^ 2 ≤
      defectFormValue (weighted ρ) A f * defectFormValue (weighted ρ) A g := by
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  obtain ⟨p⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let v := smoothRoundH2 (round n) (round_support n) g hg
  have hp := weighted_graph_pairs_smooth hn p h hf hg
  have hff := weighted_graph_pairs_smooth hn p h hf hf
  have hgg := weighted_graph_pairs_smooth hn p h hg hg
  have hc (w : Amb n → ℝ) : stressCovariance (weighted ρ) w w = variance (weighted ρ) w := by
    simp only [stressCovariance,variance, pow_two]
  have hEn (w : Amb n → ℝ) : mixedEnergy (weighted ρ) A w w = energy (weighted ρ) A w := rfl
  have hUV : graphDefectPair p h.2.1.continuous u v =
      mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g / 2 := by
    unfold graphDefectPair
    rw [hp.1,hp.2]
  have hU : graphDefectPair p h.2.1.continuous u u = defectFormValue (weighted ρ) A f := by
    unfold graphDefectPair defectFormValue
    rw [hff.1, hff.2, hc, hEn]
    ring
  have hV : graphDefectPair p h.2.1.continuous v v = defectFormValue (weighted ρ) A g := by
    unfold graphDefectPair defectFormValue
    rw [hgg.1, hgg.2, hc, hEn]
    ring
  rw [← hUV, ← hU, ← hV]
  exact graphDefectPair_sq_le hn p h u v

/-- The normalized joint corrected norm in (N:4) tends to zero for any
real chain with small endpoint defects. This applies to each neighboring
pair selected by the common-test selection. -/
theorem selected_corrected_joint_tendsto
    (I : ℕ → Input)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (f g : (i : ℕ) → Amb (I i).dim → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hX : ∀ i x, ‖x‖ = Real.sqrt (I i).dim →
      Xop (s i) (I i).ρ (f i) x = g i x)
    (hdf : Tendsto (fun i => defectFormValue (weighted (I i).ρ) (I i).A (f i)) atTop (𝓝 0))
    (hdg : Tendsto (fun i => defectFormValue (weighted (I i).ρ) (I i).A (g i)) atTop (𝓝 0)) :
    Tendsto (fun i => ((∫ x, hsSq (correctedTensor (I i).ρ (I i).A (s i) (f i) (g i) x)
        ∂round (I i).dim) + normalDefect (I i).ρ (I i).A (g i)) / s i) atTop (𝓝 0) := by
  let B i := mixedEnergy (weighted (I i).ρ) (I i).A (f i) (g i) -
    stressCovariance (weighted (I i).ρ) (f i) (g i) / 2
  let D (F : (i : ℕ) → Amb (I i).dim → ℝ) i :=
    defectFormValue (weighted (I i).ρ) (I i).A (F i)
  have hDim (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
  have hB (i : ℕ) : |B i| ≤ Real.sqrt (D f i * D g i) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (smooth_half_defect_sq_le (hDim i) (I i).pair (hf i) (hg i))
  have hzero : Tendsto B atTop (𝓝 0) := by
    have hprod : Tendsto (fun i => D f i * D g i) atTop (𝓝 0) := by
      simpa only [zero_mul] using hdf.mul hdg
    have hpow : Tendsto (fun i => Real.sqrt (D f i * D g i)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hprod
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hpow.eventually_lt_const hε] with i hi
    rw [Real.dist_eq, sub_zero]
    exact (hB i).trans_lt hi
  have heq (i : ℕ) :
      ((∫ x, hsSq (correctedTensor (I i).ρ (I i).A (s i) (f i) (g i) x)
        ∂round (I i).dim) + normalDefect (I i).ρ (I i).A (g i)) / s i = 2 * B i := by
    have hchain (x : Amb (I i).dim) (hx : ‖x‖ = Real.sqrt (I i).dim) :
        (I i).ρ x * g i x = -(s i) * lapS (f i) x := by
      have hp := ((I i).pair.2.2.2 x hx).1.ne'
      have H := hX i x hx
      unfold Xop at H
      rw [mul_comm]
      simpa only [neg_mul] using ((div_eq_iff hp).mp H).symm
    rw [corrected_square (hDim i) (I i).pair (hs i) (hf i) (hg i) hchain]
    change 2 * s i * B i / s i = _
    field_simp [(hs i).ne']
  simp_rw [heq]
  simpa only [mul_zero] using hzero.const_mul 2

/-- The normalized central volume gradient of the actual selected
responses converges to one, as used at the start of the activation. -/
theorem selected_central_gradient_tendsto (I : ℕ → Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    Tendsto (fun i => r.s i * ∫ x, ‖gradS (r.a i) x‖ ^ 2 ∂round (I i).dim)
      atTop (𝓝 1) := by
  let τ i := weighted (I i).ρ
  let a := r.a
  let b := r.b
  have hEnergy (i : ℕ) : 0 ≤ energy (τ i) (I i).A (a i - b i) :=
    (I i).pair.2.2.1.energy_nonneg (a i - b i)
  have hNormDiff : Tendsto (fun i => massSq (τ i) (a i - b i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.difference
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun i => le_add_of_nonneg_right (hEnergy i))
  have hAsqrt : Tendsto (fun i => Real.sqrt (massSq (τ i) (a i - b i))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hNormDiff
  have heq (i : ℕ) : r.s i * (∫ x, ‖gradS (a i) x‖ ^ 2 ∂round (I i).dim) - 1 =
      ∫ x, a i x * (b i x - a i x) ∂τ i := by
    have hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
    have Ha := (r.smooth i).2.1
    have Hb := (r.smooth i).2.2.1
    have hchain (x : Amb (I i).dim) (hx : ‖x‖ = Real.sqrt (I i).dim) :
        (I i).ρ x * b i x = -(r.s i) * lapS (a i) x := by
      have hp := ((I i).pair.2.2.2 x hx).1.ne'
      have H := (r.chain i x hx).2.1
      unfold Xop at H
      rw [mul_comm]
      simpa only [neg_mul] using ((div_eq_iff hp).mp H).symm
    rw [← chargeCovariance_eq_gradient hn (I i).pair Ha Hb hchain, stressCovariance,
      (r.centered i).2.1, (r.centered i).2.2.1]
    simp only [sub_zero, mul_sub]
    have hi : Integrable (fun x => a i x * b i x) (τ i) :=
      (I i).pair.2.2.1.integrable (Ha.continuous.mul Hb.continuous)
    have hj : Integrable (fun x => a i x * a i x) (τ i) :=
      (I i).pair.2.2.1.integrable (Ha.continuous.mul Ha.continuous)
    change (∫ x, a i x * b i x ∂τ i) - 1 = ∫ x, a i x * b i x - a i x * a i x ∂τ i
    rw [integral_sub hi hj, ← r.unit_mass i]
    change _ - (∫ x, a i x ^ 2 ∂τ i) = _
    simp only [pow_two]
  have hBound (i : ℕ) : |∫ x, a i x * (b i x - a i x) ∂τ i| ≤
      Real.sqrt (massSq (τ i) (a i - b i)) := by
    let _ : IsProbabilityMeasure (τ i) := (I i).pair.2.2.1.1
    have hτ := (I i).pair.2.2.1.2.1
    have ha : MemLp (a i) 2 (τ i) := memLp_roundSupport hτ (r.smooth i).2.1.continuous
    have hb : MemLp (b i) 2 (τ i) := memLp_roundSupport hτ (r.smooth i).2.2.1.continuous
    have H := integral_abs_mul_le_sqrt_mul_sqrt ha (hb.sub ha)
    have h₁ : (∫ x, (a i x) ^ 2 ∂τ i) = 1 := r.unit_mass i
    have h₂ : (∫ x, ((b i-a i) x) ^ 2 ∂τ i) = massSq (τ i) (a i - b i) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
    rw [h₁, h₂, Real.sqrt_one, one_mul] at H
    refine ((norm_integral_le_integral_norm (μ := τ i) (fun x => a i x * (b i x - a i x))).trans ?_)
    simpa only [Real.norm_eq_abs,abs_mul,Pi.sub_apply] using H
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hAsqrt.eventually_lt_const hε] with i hi
  rw [Real.dist_eq, heq]
  exact (hBound i).trans_lt hi

theorem selected_response_defects_tendsto (I : ℕ → Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    let D (f : (i : ℕ) → Amb (I i).dim → ℝ) i :=
      defectFormValue (weighted (I i).ρ) (I i).A (f i)
    Tendsto (D r.y) atTop (𝓝 0) ∧ Tendsto (D r.a) atTop (𝓝 0) ∧
      Tendsto (D r.b) atTop (𝓝 0) ∧ Tendsto (D r.c₂) atTop (𝓝 0) := by
  let D (f : (i : ℕ) → Amb (I i).dim → ℝ) i :=
    defectFormValue (weighted (I i).ρ) (I i).A (f i)
  have hD (f : (i : ℕ) → Amb (I i).dim → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : ℕ) :
      0 ≤ D f i := by
    have H := regularHalfBound (I i).dim (I i).dim_ge (I i).ρ (I i).A (I i).pair (f i) (hf i)
    exact sub_nonneg.mpr (by simpa only [add_zero] using H)
  have hy := hD r.y (fun i => (r.smooth i).1)
  have ha := hD r.a (fun i => (r.smooth i).2.1)
  have hb := hD r.b (fun i => (r.smooth i).2.2.1)
  have hc := hD r.c₂ (fun i => (r.smooth i).2.2.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.defects
      (by first | exact hy | exact ha | exact hb | exact hc) ?_
    intro i
    change _ ≤ D r.y i + D r.a i + D r.b i + D r.c₂ i
    linarith only [hy i, ha i, hb i, hc i]

/-- The real corrected norms of the three adjacent selected responses
vanish at the normalized scale used in §10. -/
theorem selected_response_corrected_tendsto (I : ℕ → Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    let J (f g : (i : ℕ) → Amb (I i).dim → ℝ) i :=
      ((∫ x, hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (f i) (g i) x) ∂round (I i).dim) +
        normalDefect (I i).ρ (I i).A (g i)) / r.s i
    Tendsto (J r.y r.a) atTop (𝓝 0) ∧ Tendsto (J r.a r.b) atTop (𝓝 0) ∧
      Tendsto (J r.b r.c₂) atTop (𝓝 0) := by
  obtain ⟨hy, ha, hb, hc⟩ := selected_response_defects_tendsto I r
  exact ⟨selected_corrected_joint_tendsto I r.s r.scale_pos r.y r.a
    (fun i => (r.smooth i).1) (fun i => (r.smooth i).2.1)
    (fun i x hx => (r.chain i x hx).1) hy ha,
    selected_corrected_joint_tendsto I r.s r.scale_pos r.a r.b
      (fun i => (r.smooth i).2.1) (fun i => (r.smooth i).2.2.1)
      (fun i x hx => (r.chain i x hx).2.1) ha hb,
    selected_corrected_joint_tendsto I r.s r.scale_pos r.b r.c₂
      (fun i => (r.smooth i).2.2.1) (fun i => (r.smooth i).2.2.2)
      (fun i x hx => (r.chain i x hx).2.2) hb hc⟩

/-- A uniform bound on the scaled volume-gradient energy of a selected
response, using the actual next response and its same-law mass bound. -/
theorem scaled_volume_gradient_le_of_chain {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {s C : ℝ} (hC : 0 ≤ C) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ f x = g x)
    (hg0 : (∫ x, g x ∂weighted ρ) = 0) (hf0 : (∫ x, f x ∂weighted ρ) = 0)
    (hfM : massSq (weighted ρ) f ≤ C) (hgM : massSq (weighted ρ) g ≤ C) :
    s * (∫ x, ‖gradS f x‖ ^ 2 ∂round n) ≤ C := by
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hcharge (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ρ x * g x = -s * lapS f x := by
    have hx' := hX x hx
    unfold Xop at hx'
    rw [mul_comm]
    simpa only [neg_mul] using ((div_eq_iff (h.2.2.2 x hx).1.ne').mp hx').symm
  rw [← chargeCovariance_eq_gradient hn h hf hg hcharge, stressCovariance, hg0, hf0]
  simp only [sub_zero]
  have hF := memLp_roundSupport h.2.2.1.2.1 hf.continuous
  have hG := memLp_roundSupport h.2.2.1.2.1 hg.continuous
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hF hG
  have hAbs := norm_integral_le_integral_norm (μ := weighted ρ) (fun x => f x * g x)
  have hprod : Real.sqrt (massSq (weighted ρ) f) * Real.sqrt (massSq (weighted ρ) g) ≤ C := by
    refine (mul_le_mul (Real.sqrt_le_sqrt hfM) (Real.sqrt_le_sqrt hgM) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.mul_self_sqrt hC]
  have hAbs' : |∫ x, f x * g x ∂weighted ρ| ≤ ∫ x, |f x| * |g x| ∂weighted ρ := by
    simpa only [Real.norm_eq_abs, abs_mul] using hAbs
  exact (le_abs_self _).trans (hAbs'.trans (hCS.trans hprod))

theorem selected_y_volume_gradient_le (I : ℕ → Input) {C : ℝ}
    (r : CommonTestResponses I C) (i : ℕ) :
    r.s i * (∫ x, ‖gradS (r.y i) x‖ ^ 2 ∂round (I i).dim) ≤ C := by
  have hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
  let τ := weighted (I i).ρ
  have hY := massSq_nonneg τ (r.y i)
  have hA := massSq_nonneg τ (r.a i)
  have hB := massSq_nonneg τ (r.b i)
  have hC := massSq_nonneg τ (r.c₂ i)
  have hMass := r.mass_bound i
  exact scaled_volume_gradient_le_of_chain hn (I i).pair
    (by linarith only [hY,hA,hB,hC,hMass]) (r.smooth i).1 (r.smooth i).2.1
    (fun x hx => (r.chain i x hx).1) (r.centered i).2.1 (r.centered i).1
    (by linarith only [hA,hB,hC,hMass]) (by linarith only [hY,hB,hC,hMass])

end YauGap.Endpoint
