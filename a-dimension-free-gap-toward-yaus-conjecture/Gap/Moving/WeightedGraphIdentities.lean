module

public import Gap.Moving.StressGraphEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weighted_value_X_eq (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) (u : RoundDomain n) :
    ⟪weightedH2Value p u, weightedH2X p h.1.continuous s u⟫_ℝ = s * ‖u.val.2.1‖^2 := by
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let K : Set (RoundDomain n) := {v | ⟪V v, X v⟫_ℝ = s * ‖v.val.2.1‖^2}
  change u ∈ K
  have hclosed : IsClosed K := isClosed_eq (V.continuous.inner X.continuous)
    ((continuous_subtypeVal.snd.fst.norm.pow 2).const_mul s)
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f, rfl⟩
  have hf := SmoothSphereTests.smooth f
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  change ⟪V z, X z⟫_ℝ = s * ‖(memLp_roundSupport (round_support n)
    (contDiff_roundGrad hf).continuous).toLp (gradS f.val)‖^2
  rw [norm_sq_toLp]
  have he : ⟪V z, X z⟫_ℝ = ∫ x, f.val x * Xop s ρ f.val x ∂weighted ρ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedH2Value_smooth_ae p hf, weightedH2X_smooth_ae p h.1.continuous s hf]
      with x hx hy
    change ⟪V z x, X z x⟫_ℝ = _
    rw [show V z x = f.val x from hx, show X z x = Xop s ρ f.val x from hy]
    change Xop s ρ f.val x * f.val x = _
    exact mul_comm _ _
  rw [he, weighted_integral_eq_mul h]
  have heg : (∫ x, ρ x * (f.val x * Xop s ρ f.val x) ∂round n) =
      s * -(∫ x, f.val x * lapS f.val x ∂round n) := by
    rw [← integral_neg, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change ρ x * (f.val x * Xop s ρ f.val x) = s * -(f.val x * lapS f.val x)
    unfold Xop
    have hr : ρ x ≠ 0 := (h.2.2.2 x hx).1.ne'
    field_simp
  rw [heg, ← round_green hn hf hf]
  simp only [real_inner_self_eq_norm_sq]

/-- Extension of the corrected mixed half-bound to the whole physical H²
graph, with no spectral or positivity assumptions beyond the smooth pair. -/
theorem weighted_cross_ge_half (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    ⟪weightedH2Value p u, weightedH2X p h.1.continuous s u⟫_ℝ / 2 ≤
      ⟪weightedH2L p A h.2.1.continuous u, weightedH2X p h.1.continuous s u⟫_ℝ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let K : Set (RoundDomain n) := {v | ⟪V v, X v⟫_ℝ / 2 ≤ ⟪L v, X v⟫_ℝ}
  change u ∈ K
  have hclosed : IsClosed K :=
    isClosed_le ((V.continuous.inner X.continuous).div_const _) (L.continuous.inner X.continuous)
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f, rfl⟩
  have hf := SmoothSphereTests.smooth f
  obtain ⟨g, hg, hG⟩ := exists_smooth_charge h s hf
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  change ⟪V z, X z⟫_ℝ / 2 ≤ ⟪L z, X z⟫_ℝ
  have hL : ⟪L z, X z⟫_ℝ = mixedEnergy (weighted ρ) A f.val g := by
    rw [mixedEnergy_eq_integral_Lop_of_continuous hn h.2.2.1 h.2.1.continuous hf hg, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,
      weightedH2X_smooth_ae p h.1.continuous s hf, h.2.2.1.2.1] with x hx hy hrad
    change X z x * L z x = _
    rw [show L z x = Lop A f.val x from hx, show X z x = Xop s ρ f.val x from hy]
    rw [Xop, ← neg_mul, ← hG x hrad, mul_comm (ρ x),
      mul_div_cancel_right₀ _ (h.2.2.2 x hrad).1.ne']
  have hV : ⟪V z, X z⟫_ℝ = stressCovariance (weighted ρ) f.val g := by
    rw [chargeCovariance_eq_gradient hn h hf hg hG, weighted_value_X_eq hn p h s z]
    change s * ‖(memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).toLp
      (gradS f.val)‖^2 = _
    rw [norm_sq_toLp]
  rw [hL, hV]
  have hcs := corrected_square hn h hs hf hg hG
  have hpos : 0 ≤ ∫ x, hsSq (correctedTensor ρ A s f.val g x) ∂round n :=
    integral_nonneg fun _ => sq_nonneg _
  have hpos' := normalDefect_nonneg hn h g
  have hmul : 0 ≤ 2 * s *
      (mixedEnergy (weighted ρ) A f.val g - stressCovariance (weighted ρ) f.val g / 2) :=
    hcs ▸ add_nonneg hpos hpos'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 2 * s))

end YauGap.Moving
