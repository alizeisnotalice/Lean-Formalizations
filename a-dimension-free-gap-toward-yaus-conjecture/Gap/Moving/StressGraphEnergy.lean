module

public import Gap.Moving.StressCoercivity

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem component_pair_LX (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg_eq : ∀ x, ‖x‖ = Real.sqrt n → ρ x * g x = -s * lapS f x) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    ⟪weightedH2L p A h.2.1.continuous u, weightedH2X p h.1.continuous s u⟫_ℝ =
      ∫ x, g x * Lop A f x ∂weighted ρ := by
  dsimp only
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,
    weightedH2X_smooth_ae p h.1.continuous s hf, h.2.2.1.2.1] with x hx hy hrad
  rw [hx, hy]
  change Xop s ρ f x * Lop A f x = _
  rw [Xop, ← neg_mul, ← hg_eq x hrad, mul_comm (ρ x), mul_div_cancel_right₀ _ (h.2.2.2 x hrad).1.ne']

private theorem norm_D_smooth (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖roundH2D n (smoothRoundH2 (round n) (round_support n) f hf)‖^2 =
      ∫ x, lapS f x^2 ∂round n := by
  let w := roundH2D n (smoothRoundH2 (round n) (round_support n) f hf)
  let hLap := memLp_roundSupport (round_support n) (YauGap.Moving.contDiff_lapS hf).continuous.neg
  have he : w = hLap.toLp (fun x => -lapS f x) :=
    Lp.ext ((roundH2D_smooth_ae hf).trans hLap.coeFn_toLp.symm)
  change ‖w‖^2 = _
  rw [he, norm_sq_toLp]
  simp [Real.norm_eq_abs, sq_abs]

/-- Strict cross coercivity, from the defect term in the corrected Hessian
identity. The coefficient may depend on the fixed smooth positive pair. -/
theorem weighted_cross_coercive (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) :
    ∃ c > 0, ∀ u : RoundDomain n,
      c * ‖roundH2D n u‖^2 ≤
        ⟪weightedH2L p A h.2.1.continuous u, weightedH2X p h.1.continuous s u⟫_ℝ := by
  obtain ⟨δ, hδ, hδx⟩ := uniform_normalDefect_lower hn h
  refine ⟨δ * s / 2, by positivity, fun u => ?_⟩
  let K : Set (RoundDomain n) := {v |
    (δ * s / 2) * ‖roundH2D n v‖^2 ≤
      ⟪weightedH2L p A h.2.1.continuous v, weightedH2X p h.1.continuous s v⟫_ℝ}
  have hclosed : IsClosed K := isClosed_le
    (((roundH2D n).continuous.norm.pow 2).const_mul (δ * s / 2))
    ((weightedH2L p A h.2.1.continuous).continuous.inner (weightedH2X p h.1.continuous s).continuous)
  change u ∈ K
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro u' ⟨f, rfl⟩
  have hf := SmoothSphereTests.smooth f
  obtain ⟨g, hg, hG⟩ := exists_smooth_charge h s hf
  change δ * s / 2 * ‖roundH2D n (smoothRoundH2 (round n) (round_support n) f.val hf)‖^2 ≤ _
  rw [norm_D_smooth f.val hf, component_pair_LX p h hf hG,
    ← mixedEnergy_eq_integral_Lop_of_continuous hn h.2.2.1 h.2.1.continuous hf hg]
  have hB := corrected_square hn h hs hf hg hG
  have hC := chargeCovariance_eq_gradient hn h hf hg hG
  rw [hC] at hB
  have hDef : δ * s^2 * (∫ x, lapS f.val x^2 ∂round n) ≤ normalDefect ρ A g := by
    rw [normalDefect, ← integral_const_mul]
    have hcomp : Continuous (complement A) := continuous_proj.sub h.2.1.continuous
    have hH : Continuous (fun x => hsSq (complement A x)) :=
      ((LinearMap.continuous_of_finiteDimensional tensorCoordinates).comp hcomp).norm.pow 2
    have hρg : Continuous (fun x => ρ x * g x) := h.1.continuous.mul hg.continuous
    have hprod : Continuous (fun x => (ρ x * g x)^2 * (1 - hsSq (complement A x))) :=
      (hρg.pow 2).mul (continuous_const.sub hH)
    apply integral_mono_ae
      ((memLp_roundSupport (round_support n) (((YauGap.Moving.contDiff_lapS hf).continuous.pow 2).const_mul
        (δ * s^2))).integrable (by norm_num))
      ((memLp_roundSupport (round_support n) hprod).integrable (by norm_num))
    filter_upwards [round_support n] with x hx
    change δ * s^2 * lapS f.val x^2 ≤ (ρ x * g x)^2 * (1 - hsSq (complement A x))
    rw [hG x hx]
    have hm := mul_le_mul_of_nonneg_left (hδx x hx) (sq_nonneg (s * lapS f.val x))
    nlinarith only [hm]
  have hH : 0 ≤ ∫ x, hsSq (correctedTensor ρ A s f.val g x) ∂round n :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hgrad : 0 ≤ ∫ x, ‖gradS f.val x‖^2 ∂round n := integral_nonneg (fun _ => sq_nonneg _)
  have hgrad' := mul_nonneg hs.le hgrad
  have hineq : 2 * s * (δ * s / 2 * ∫ x, lapS f.val x^2 ∂round n) ≤
      2 * s * mixedEnergy (weighted ρ) A f.val g := by
    nlinarith only [hB, hDef, hH, mul_nonneg hs.le hgrad']
  exact le_of_mul_le_mul_left hineq (by positivity)

/-- Lower-order positivity of both actual round operators on the common graph. -/
theorem weighted_value_pair_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (u : RoundDomain n) :
    0 ≤ ⟪weightedH2Value p u, weightedH2L p A h.2.1.continuous u⟫_ℝ ∧
    0 ≤ ⟪weightedH2Value p u, weightedH2X p h.1.continuous s u⟫_ℝ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let K : Set (RoundDomain n) := {v | 0 ≤ ⟪V v, L v⟫_ℝ ∧ 0 ≤ ⟪V v, X v⟫_ℝ}
  change u ∈ K
  have hL : IsClosed {v : RoundDomain n | 0 ≤ ⟪V v, L v⟫_ℝ} :=
    isClosed_le continuous_const (V.continuous.inner L.continuous)
  have hX : IsClosed {v : RoundDomain n | 0 ≤ ⟪V v, X v⟫_ℝ} :=
    isClosed_le continuous_const (V.continuous.inner X.continuous)
  have hclosed : IsClosed K := hL.inter hX
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f, rfl⟩
  have hf := SmoothSphereTests.smooth f
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  change 0 ≤ ⟪V z, L z⟫_ℝ ∧ 0 ≤ ⟪V z, X z⟫_ℝ
  constructor
  · have he : ⟪V z, L z⟫_ℝ = ∫ x, f.val x * Lop A f.val x ∂weighted ρ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [weightedH2Value_smooth_ae p hf, weightedH2L_smooth_ae p h.2.1.continuous hf]
        with x hx hy
      change ⟪V z x, L z x⟫_ℝ = _
      rw [show V z x = f.val x from hx, show L z x = Lop A f.val x from hy]
      change Lop A f.val x * f.val x = _
      exact mul_comm _ _
    rw [he, ← mixedEnergy_eq_integral_Lop_of_continuous hn h.2.2.1 h.2.1.continuous hf hf]
    apply integral_nonneg_of_ae
    exact h.2.2.1.2.2.2.1.mono fun x hx => hx.2.2.1 _
  · have he : ⟪V z, X z⟫_ℝ = ∫ x, f.val x * Xop s ρ f.val x ∂weighted ρ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [weightedH2Value_smooth_ae p hf, weightedH2X_smooth_ae p h.1.continuous s hf]
        with x hx hy
      change ⟪V z x, X z x⟫_ℝ = _
      rw [show V z x = f.val x from hx, show X z x = Xop s ρ f.val x from hy]
      change Xop s ρ f.val x * f.val x = _
      exact mul_comm _ _
    have heg : (∫ x, f.val x * Xop s ρ f.val x ∂weighted ρ) =
        -(s * ∫ x, f.val x * lapS f.val x ∂round n) := by
      rw [weighted_integral_eq_mul h, ← integral_const_mul, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      change ρ x * (f.val x * Xop s ρ f.val x) = -(s * (f.val x * lapS f.val x))
      unfold Xop
      have hr : ρ x ≠ 0 := (h.2.2.2 x hx).1.ne'
      field_simp
      <;> ring
    rw [he, heg, mul_comm s, ← neg_mul, ← round_green hn hf hf]
    exact mul_nonneg (integral_nonneg fun _ => real_inner_self_nonneg) hs

end YauGap.Moving
