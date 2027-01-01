module

public import Gap.Moving.SmoothGraph
public import Gap.Moving.RoundBochner
public import Gap.Geometry.RoundGreen
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Limit YauGap.Geometry

variable {n : ℕ}

theorem norm_sq_toLp {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

abbrev RoundDomain (n : ℕ) := roundH2 (round n) (round_support n)

/-- The positive volume Laplacian on the physical round second-order domain. -/
def roundH2D (n : ℕ) : RoundDomain n →L[ℝ] Lp ℝ 2 (round n) :=
  roundH2X 1 (fun _ => 1) continuous_const (fun _ _ => zero_lt_one)

theorem roundH2D_smooth_ae {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundH2D n (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[round n] fun x => -lapS f x := by
  apply (roundH2X_smooth_ae hf 1 continuous_const (fun _ _ => zero_lt_one)).trans
  exact Eventually.of_forall (fun x => by simp [Xop])

private abbrev scalarOf {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :=
  (memLp_roundSupport (round_support n) hf.continuous).toLp f

private abbrev lapOf {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :=
  (memLp_roundSupport (round_support n) (contDiff_lapS hf).continuous.neg).toLp
    (fun x => -lapS f x)

private theorem roundH2D_smooth {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundH2D n (smoothRoundH2 (round n) (round_support n) f hf) = lapOf hf := by
  apply Lp.ext
  exact (roundH2D_smooth_ae hf).trans (MemLp.coeFn_toLp _).symm

private theorem physical_jet_components_le_smooth (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    ‖u.val.2.1‖ ≤ ‖roundH2D n u‖ ∧ ‖u.val.2.2‖ ≤ ‖roundH2D n u‖ := by
  dsimp only
  rw [roundH2D_smooth hf]
  change ‖(memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).toLp (gradS f)‖ ≤
    ‖lapOf hf‖ ∧
    ‖(memLp_roundSupport (round_support n) (contDiff_roundHess hf).continuous).toLp (hessS f)‖ ≤
    ‖lapOf hf‖
  have hB := round_bochner_identity hn hf
  have hpos : 0 ≤ ∫ x, Hodge.tensorNormSquared (hessS f x) ∂round n :=
    integral_nonneg fun _ => Hodge.tensorNormSquared_nonneg _
  have hposG : 0 ≤ ∫ x, ‖gradS f x‖^2 ∂round n :=
    integral_nonneg fun _ => sq_nonneg _
  have hcmp : (∫ x, ‖hessS f x‖^2 ∂round n) ≤
      ∫ x, Hodge.tensorNormSquared (hessS f x) ∂round n := by
    have hnorm : Continuous (fun x => ‖hessS f x‖^2) :=
      (contDiff_roundHess hf).continuous.norm.pow 2
    have hhs := continuous_tensorNormSquared (contDiff_roundHess hf).continuous
    apply integral_mono
      ((memLp_roundSupport (round_support n) hnorm).integrable (by norm_num))
      ((memLp_roundSupport (round_support n) hhs).integrable (by norm_num))
    exact fun x => norm_sq_le_tensorNormSquared (hessS f x)
  have hLapSq : ‖lapOf hf‖^2 = ∫ x, lapS f x ^ 2 ∂round n := by
    rw [norm_sq_toLp]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_toLp, hLapSq]
    linarith only [hB, hpos]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_toLp, hLapSq]
    linarith only [hB, hposG, hcmp]

/-- The actual weak second-order and first-order components are both
controlled by the physical (L^2) Laplacian. -/
theorem physical_jet_components_le (hn : 0 < n) (u : RoundDomain n) :
    ‖u.val.2.1‖ ≤ ‖roundH2D n u‖ ∧ ‖u.val.2.2‖ ≤ ‖roundH2D n u‖ := by
  let S : Set (RoundDomain n) :=
    {v | ‖v.val.2.1‖ ≤ ‖roundH2D n v‖ ∧ ‖v.val.2.2‖ ≤ ‖roundH2D n v‖}
  have hclosed : IsClosed S :=
    (isClosed_le continuous_subtypeVal.snd.fst.norm (roundH2D n).continuous.norm).inter
      (isClosed_le continuous_subtypeVal.snd.snd.norm (roundH2D n).continuous.norm)
  change u ∈ S
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro u' ⟨f, rfl⟩
  exact physical_jet_components_le_smooth hn (SmoothSphereTests.smooth f)

private theorem roundH2D_pair_nonneg_smooth (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    0 ≤ ⟪roundH2Value u, roundH2D n u⟫_ℝ := by
  dsimp only
  rw [roundH2D_smooth hf]
  change 0 ≤ ⟪scalarOf hf, lapOf hf⟫_ℝ
  rw [L2.inner_def]
  have he : (∫ x, ⟪scalarOf hf x, lapOf hf x⟫_ℝ ∂round n) =
      -(∫ x, f x * lapS f x ∂round n) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [(memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp,
      (memLp_roundSupport (round_support n) (contDiff_lapS hf).continuous.neg).coeFn_toLp]
      with x hx hy
    have hy' : lapOf hf x = -lapS f x := hy
    rw [hx, hy']
    change (-lapS f x) * f x = -(f x * lapS f x)
    ring
  rw [he, ← round_green hn hf hf]
  exact integral_nonneg fun _ => real_inner_self_nonneg

/-- Positivity of the volume Laplacian on its whole weak graph. -/
theorem roundH2D_pair_nonneg (hn : 0 < n) (u : RoundDomain n) :
    0 ≤ ⟪roundH2Value u, roundH2D n u⟫_ℝ := by
  let S : Set (RoundDomain n) := {v | 0 ≤ ⟪roundH2Value v, roundH2D n v⟫_ℝ}
  have hclosed : IsClosed S :=
    isClosed_le continuous_const (roundH2Value.continuous.inner (roundH2D n).continuous)
  change u ∈ S
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro u' ⟨f, rfl⟩
  exact roundH2D_pair_nonneg_smooth hn (SmoothSphereTests.smooth f)

end YauGap.Moving
