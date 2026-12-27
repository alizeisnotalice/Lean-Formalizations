module

public import Mathlib
public import R356.ActualSphereNet

/-! Continuity of a fixed truncation on L² and identification off the support. -/

@[expose] public section
noncomputable section
namespace R356.Actual.PV
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff InnerProductSpace
set_option maxHeartbeats 2600000

variable {d k : ℕ} {P : Space d → ℝ} {f : Space d → ℂ}

/-- A positive radial weight supported outside a ball. -/
def tailWeight (m : ℕ) (x : Space d) (r : ℝ) (z : Space d) : ℝ :=
  (Ioi r).indicator (fun t => (t ^ m)⁻¹) ‖x - z‖

lemma weight_nonneg (m : ℕ) (x z : Space d) (r : ℝ) :
    0 ≤ tailWeight m x r z := by
  unfold tailWeight
  by_cases h : ‖x - z‖ ∈ Ioi r
  · rw [indicator_of_mem h]; positivity
  · simp only [indicator_of_notMem h, le_refl]

/-- The polar Jacobian leaves an integrable power at infinity. -/
lemma weight_mem (hd : 0 < d) {m : ℕ} (hm : d ≤ m) (x : Space d) {r : ℝ} (hr : 0 < r) :
    MemLp (tailWeight m x r) 2 volume := by
  let g := (Ioi r).indicator (fun t : ℝ => (t ^ (m * 2))⁻¹)
  have hi : Integrable (fun z : Space d => g ‖z‖) := by
    apply radial_integrable hd (g := g) (((measurable_id.pow_const _).inv).indicator measurableSet_Ioi)
    have hpow : (↑(d - 1) : ℝ) - ↑(m * 2) < -1 := by
      rw [Nat.cast_sub hd]
      push_cast
      have hm' : (d : ℝ) ≤ m := by exact_mod_cast hm
      have hd' : (0 : ℝ) < d := by positivity
      linarith
    have hI : IntegrableOn ((Ioi r).indicator
        (fun t : ℝ => t ^ ((↑(d - 1) : ℝ) - ↑(m * 2)))) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi, indicator_indicator,
        inter_eq_right.mpr (Ioi_subset_Ioi hr.le), integrable_indicator_iff measurableSet_Ioi]
      exact integrableOn_Ioi_rpow_of_lt hpow hr
    apply hI.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t ∈ Ioi r
    · simp only [g, indicator_of_mem h, Real.rpow_sub (show 0 < t from ht),
        Real.rpow_natCast, div_eq_mul_inv]
    · simp [g, indicator_of_notMem h]
  have hmeas : Measurable (tailWeight m x r) :=
    (((measurable_id.pow_const m).inv).indicator measurableSet_Ioi).comp
      (measurable_const.sub measurable_id).norm
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  apply (hi.comp_sub_left x).congr
  filter_upwards with z
  by_cases h : ‖x - z‖ ∈ Ioi r
  · simp only [g, tailWeight, indicator_of_mem h, Real.norm_eq_abs, sq_abs, pow_mul, inv_pow]
  · simp only [g, tailWeight, indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]

/-- The translated kernel used to pair with the input. -/
def cut (k : ℕ) (P : Space d → ℝ) (x : Space d) (r : ℝ) (z : Space d) : ℂ :=
  truncKernelScalar k P r (x - z)

lemma cut_mem (hd : 0 < d) (hk : 0 < k) (hP : SphereHom k P)
    (x : Space d) {r : ℝ} (hr : 0 < r) : MemLp (cut k P x r) 2 volume := by
  obtain ⟨C, _, hC⟩ := kernelScalar_bound hd hk hP
  apply ((weight_mem hd le_rfl x hr).const_mul C).mono'
    ((truncKernel_measurable k hP.smooth.continuous r).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  filter_upwards with z
  by_cases hz : r < ‖x - z‖
  · simpa [cut, truncKernelScalar, hz, tailWeight, div_eq_mul_inv] using hC (x - z)
  · simp [cut, truncKernelScalar, hz, tailWeight]

lemma trunc_eq (k : ℕ) (P : Space d → ℝ) (f : Space d → ℂ) (x : Space d) (r : ℝ) :
    physicalScalarTrunc k P f r x = ∫ z, cut k P x r z * f z := by
  unfold physicalScalarTrunc
  simpa [cut] using (integral_sub_left_eq_self
    (fun z => truncKernelScalar k P r z * f (x - z)) volume x).symm

lemma trunc_inner {x : Space d} {r : ℝ} (hc : MemLp (cut k P x r) 2 volume)
    (hf : MemLp f 2 volume) :
    physicalScalarTrunc k P f r x = inner ℂ (hc.toLp _) (hf.toLp _) := by
  rw [trunc_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hc.coeFn_toLp, hf.coeFn_toLp] with z hz hz'
  rw [hz, hz', RCLike.inner_apply]
  by_cases h : r < ‖x - z‖ <;> simp [cut, truncKernelScalar, kernelScalar, h, mul_comm]

/-- A single sequence can be used both for the input and its image. -/
lemma approximate (hf : MemLp f 2 volume) :
    ∃ g : ℕ → Space d → ℂ, ∃ hg : ∀ n, MemLp (g n) 2 volume,
      Tendsto (fun n => (hg n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
      ∀ n, ContDiff ℝ 1 (g n) ∧ Integrable (g n) ∧ ∃ C : ℝ, ∀ y, ‖g n y‖ ≤ C := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp
    (R493.actualSchwartz_dense (n := d) (hf.toLp _))
  change ∀ n, ∃ b : SchwartzMap (Space d) ℂ, b.toLp 2 volume = a n at ha
  choose b hb using ha
  refine ⟨fun n => b n, fun n => (b n).memLp 2 two_ne_zero volume, ?_,
    fun n => ⟨(b n).smooth 1, (b n).integrable, _, SchwartzMap.norm_le_seminorm ℝ (b n)⟩⟩
  exact hlim.congr fun n => (hb n).symm.trans ((b n).toLp_of_ne_zero (μ := volume) two_ne_zero)

/-- For an input vanishing on the half ball, the subtracted integral is an ordinary
truncation throughout the quarter ball. -/
lemma pv_cut {x y : Space d} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ closedBall x (r / 4)) (hzero : ∀ z ∈ closedBall x (r / 2), f z = 0) :
    physicalScalarPV k P f y = physicalScalarTrunc k P f (r / 4) y := by
  have hy' := mem_closedBall.mp hy
  have hfy := hzero y (mem_closedBall.mpr (by linarith))
  unfold physicalScalarPV physicalScalarTrunc
  apply integral_congr_ae
  filter_upwards with z
  have hsub : pvSub f y z = f (y - z) := by
    by_cases h : z ∈ closedBall (0 : Space d) 1 <;> simp [pvSub, h, hfy]
  rw [hsub]
  by_cases hz : r / 4 < ‖z‖
  · simp [truncKernelScalar, hz]
  · have h : f (y - z) = 0 := hzero _ (mem_closedBall.mpr (by
      have he : dist (y - z) y = ‖z‖ := by rw [dist_eq_norm, sub_right_comm, sub_self,
        zero_sub, norm_neg]
      linarith [dist_triangle (y - z) y x]))
    simp [h]

/-- If the input vanishes on a ball, the multiplier agrees almost everywhere
on the concentric quarter ball with the truncation at a quarter of the radius. -/
theorem off_ball (hd : 0 < d) (hk : 0 < k) (hP : SphereHarmonic k P)
    (hbd : ∀ z, ‖harmonicMultiplier k P z‖ ≤ 1)
    (hf : MemLp f 2 volume) (x : Space d) {r : ℝ} (hr : 0 < r)
    (hz : ∀ z ∈ closedBall x r, f z = 0) :
    ∀ᵐ y ∂(volume : Measure (Space d)), y ∈ closedBall x (r / 4) →
      higherScalarCLM k P hP.1.smooth.continuous hbd (hf.toLp f) y =
        physicalScalarTrunc k P f (r / 4) y := by
  let T := higherScalarCLM k P hP.1.smooth.continuous hbd
  let φ : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let w (z : Space d) : ℂ := ((1 - φ z : ℝ) : ℂ)
  have hw : ContDiff ℝ 1 w := by
    have hw' : ContDiff ℝ 1 (fun z => 1 - φ z) := contDiff_const.sub φ.contDiff
    exact Complex.ofRealCLM.contDiff.comp hw'
  have hw1 (z) : ‖w z‖ ≤ 1 := by
    rw [show w z = ((1 - φ z : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr φ.le_one)]
    exact sub_le_self _ φ.nonneg
  have hwf (z) : w z * f z = f z := by
    by_cases h : z ∈ closedBall x r
    · simp [hz z h]
    · have h' : r ≤ dist z x := (lt_of_not_ge (mt mem_closedBall.mpr h)).le
      simp [w, φ.zero_of_le_dist h']
  obtain ⟨g, hg, hgL, hgS⟩ := approximate hf
  let a (n : ℕ) (z : Space d) := w z * g n z
  have haS (n) : ContDiff ℝ 1 (a n) := hw.mul (hgS n).1
  have haB (n z) : ‖a n z‖ ≤ ‖g n z‖ := by
    unfold a
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 z)
  have ha (n) : MemLp (a n) 2 volume :=
    (hg n).of_le (haS n).continuous.aestronglyMeasurable (.of_forall (haB n))
  have haL : Tendsto (fun n => (ha n).toLp _) atTop (𝓝 (hf.toLp f)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hgL)
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [((ha n).sub hf).coeFn_toLp, ((hg n).sub hf).coeFn_toLp] with z h1 h2
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply,
      show a n z - f z = w z * (g n z - f z) by unfold a; rw [mul_sub, hwf], norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 z)
  have hE (n) : (T ((ha n).toLp _) : Space d → ℂ) =ᵐ[volume] physicalScalarPV k P (a n) := by
    obtain ⟨C, hC⟩ := (hgS n).2.2
    exact physicalPV_eq_actualL2 hd hk hP hbd (haS n)
      ((hgS n).2.1.mono (haS n).continuous.aestronglyMeasurable (.of_forall (haB n)))
      (ha n) ⟨C, fun z => (haB n z).trans (hC z)⟩
  have hTL : Tendsto (fun n => T ((ha n).toLp _)) atTop (𝓝 (T (hf.toLp _))) :=
    (T.continuous.tendsto _).comp haL
  obtain ⟨b, hb, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hTL).exists_seq_tendsto_ae
  have hAll : ∀ᵐ y ∂(volume : Measure (Space d)), ∀ n,
      T ((ha n).toLp _) y = physicalScalarPV k P (a n) y := ae_all_iff.mpr hE
  filter_upwards [hpt, hAll] with y hy he
  intro hyB
  have hc := cut_mem hd hk hP.1 y (show 0 < r / 4 by positivity)
  have hv : Tendsto (fun n => T ((ha (b n)).toLp _) y) atTop
      (𝓝 (physicalScalarTrunc k P f (r / 4) y)) := by
    rw [trunc_inner hc hf]
    have hconst : Tendsto (fun _ : ℕ => hc.toLp _) atTop (𝓝 (hc.toLp _)) := tendsto_const_nhds
    refine (hconst.inner (𝕜 := ℂ) (haL.comp hb.tendsto_atTop)).congr fun n => ?_
    change inner ℂ (hc.toLp _) ((ha (b n)).toLp _) = T ((ha (b n)).toLp _) y
    rw [he (b n), pv_cut hr hyB (f := a (b n)) (fun z hz' => by
      simp [a, w, φ.one_of_mem_closedBall hz']), trunc_inner hc (ha (b n))]
  exact tendsto_nhds_unique hy hv

end R356.Actual.PV
end
