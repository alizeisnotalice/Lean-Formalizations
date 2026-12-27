module

public import Mathlib
public import R245.ActualPaperAudit
public import R245.ActualHeatScale

@[expose] public section

/-!
# Exact L² energy for arbitrary inputs

The heat-pair identity on finite positive time windows first gives equality
for continuous compactly supported data. The vector of spatial derivatives
on time-space is a bounded linear map in L². Passing to the closure gives
the reverse inequality on arbitrary inputs without reversing Fatou's lemma.
-/

noncomputable section

open MeasureTheory Filter Set _root_.R245
open scoped ENNReal Topology

namespace PTZ.R245.ExactTwo

set_option maxHeartbeats 2000000

/-- Scale a positive-time convolution to the time-one Gaussian. -/
private lemma scaled {d : ℕ} {t : ℝ} (ht : 0 < t) (f : HeatSpace d → ℂ) (x : HeatSpace d) :
    heatP t f x = ∫ z : HeatSpace d, heatKernel d 1 0 z • f (x + Real.sqrt t • z) := by
  let c := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.mpr ht
  have hk (z : HeatSpace d) : heatKernel d 1 0 z = c^d * heatKernel d t 0 (c • z) := by
    have e := heatKernel_dilate 1 c zero_lt_one hc z
    rwa [show c ^ 2 = t from Real.sq_sqrt ht.le, mul_one] at e
  let H (y : HeatSpace d) := heatKernel d t 0 y • f (x+y)
  have e : heatP t f x = ∫ y, H y := by
    rw [heatP, ite_eq_right ht.ne',
      ← integral_add_left_eq_self (f := fun y => (heatKernel d t x y : ℂ) * f y) (μ := volume) x]
    apply integral_congr_ae
    filter_upwards with z
    have h : heatKernel d t x (x+z) = heatKernel d t 0 z := by
      simpa only [zero_add, add_comm z x] using heatKernel_translate t (0 : HeatSpace d) z x
    simp only [H, h, Complex.real_smul]
  rw [e]
  simp_rw [hk, mul_smul]
  change (∫ y, H y) = ∫ y, c ^ d • H (c • y)
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume H c (hR := hc.le),
    Module.finrank_pi]
  simp only [Fintype.card_fin, smul_smul, mul_inv_cancel₀ (pow_pos hc d).ne', one_smul]

/-- The time-zero endpoint for continuous compactly supported data. -/
private lemma small_time {d : ℕ} {f : HeatSpace d → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : HeatSpace d) :
    Tendsto (fun n : ℕ => heatP (1/((n:ℝ)+1)) f x) atTop (𝓝 (f x)) := by
  obtain ⟨M,hM⟩ := hfc.exists_bound_of_continuous hf
  let k := heatKernel d 1 (0 : HeatSpace d)
  have hi : Integrable k volume := heatKernel_integrable _ _ zero_lt_one
  let A (n : ℕ) := 1/((n:ℝ)+1)
  let H (n : ℕ) (z : HeatSpace d) := k z • f (x + Real.sqrt (A n) • z)
  have hA : Tendsto A atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : Tendsto (fun n => Real.sqrt (A n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hA.sqrt
  have hlim (z : HeatSpace d) : Tendsto (fun n => H n z) atTop (𝓝 (k z • f x)) := by
    have hz : Tendsto (fun n => x + Real.sqrt (A n) • z) atTop (𝓝 x) := by
      simpa using! (tendsto_const_nhds (x := x)).add (hS.smul (tendsto_const_nhds (x := z)))
    exact tendsto_const_nhds.smul (hf.continuousAt.tendsto.comp hz)
  have hm (n : ℕ) : AEStronglyMeasurable (H n) volume :=
    hi.aestronglyMeasurable.smul
      (hf.comp (by fun_prop : Continuous (fun z : HeatSpace d => x + Real.sqrt (A n) • z))).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ z ∂volume, ‖H n z‖ ≤ ‖k z‖ * M := by
    filter_upwards with z
    simp only [H, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have h := tendsto_integral_of_dominated_convergence (F := H) (f := fun z => k z • f x)
    _ hm (hi.norm.mul_const M) hdom (Eventually.of_forall hlim)
  rw [integral_smul_const, show (∫ z, k z) = 1 from heatKernel_mass _ _ zero_lt_one, one_smul] at h
  exact h.congr' (Eventually.of_forall fun n => (scaled (by positivity : 0 < 1/((n:ℝ)+1)) f x).symm)

/-- The heat pair vanishes at infinity since the Gaussian prefactor tends to zero. -/
private lemma large_time {d : ℕ} (hd : 0 < d) {f : HeatSpace d → ℂ} (hi : Integrable f) (hm : Measurable f) :
    Tendsto (fun t => (heatPair t f).re) atTop (𝓝 0) := by
  let M := ∫ y, ‖heatPairData f y‖ ∂heatPairMeasure d
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : Tendsto (fun t : ℝ => 4*Real.pi*(2*t)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_mul_atTop (by positivity)
  have hh : Tendsto (fun t => heatPref d (2*t)) atTop (𝓝 0) := by
    simpa only [heatPref, Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < (d:ℝ)/2)).comp ht
  have hb : Tendsto (fun t => heatPref d (2*t) * M) atTop (𝓝 0) := by
    simpa using hh.mul_const M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    exact heat_pair_nonneg t ht' hi hm
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    refine (Complex.re_le_norm _).trans ?_
    unfold heatPair
    refine (norm_integral_le_of_norm_le
      ((heatPairData_integrable hi).norm.const_mul (heatPref d (2*t))) ?_).trans_eq ?_
    · filter_upwards with yz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (heatKernel_upper _ (by positivity) _ _) (norm_nonneg _)
    · rw [integral_const_mul]

/-- Integrating from any positive starting time controls half the smoothed L² energy. -/
private lemma lower_at {d : ℕ} (hd : 0 < d) {f : HeatSpace d → ℂ}
    (hi : Integrable f) (hm : Measurable f) {lam a : ℝ} (hl : 0 ≤ lam) (ha : 0 < a) :
    (1/2 : ℝ≥0∞) * (∫⁻ x, ‖heatP a f x‖ₑ ^ 2) ≤ squareOutputEnergy 2 lam f := by
  rw [← heat_pair_energy_ofReal a ha hi hm, aperture_energy_equal lam hl hm]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := (heatPair a f).re)).sub (large_time hd hi hm)).div_const 2)
  have hc : ENNReal.ofReal (((heatPair a f).re-0)/2) =
      (1/2 : ℝ≥0∞) * ENNReal.ofReal (heatPair a f).re := by
    rw [sub_zero, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
      div_eq_mul_inv, one_div, mul_comm]
  rw [hc] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop a] with b hab
  change ENNReal.ofReal (((heatPair a f).re-(heatPair b f).re)/2) ≤ _
  rw [← heat_grad_interval_ENNReal ha hab hi hm]
  exact lintegral_mono' (Measure.restrict_mono (show Ioc a b ⊆ Ioi (0 : ℝ) from fun _ ht => ha.trans ht.1) le_rfl) le_rfl

/-- Equality on continuous compactly supported functions, by the two endpoint limits. -/
private lemma compact_eq {d : ℕ} (hd : 0 < d) {f : HeatSpace d → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {lam : ℝ} (hl : 0 ≤ lam) :
    squareOutputEnergy 2 lam f = (1/2 : ℝ≥0∞) * complexInputEnergy 2 f := by
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  apply le_antisymm (heat_l2_upper_l1 lam hl hi hf.measurable)
  let A (n : ℕ) := 1/((n:ℝ)+1)
  let W (n : ℕ) (x : HeatSpace d) := (1/2 : ℝ≥0∞) * ‖heatP (A n) f x‖ₑ ^ (2:ℝ)
  have hm (n : ℕ) : Measurable (W n) := by
    have hpair : Measurable (fun x : HeatSpace d => (A n, x)) := measurable_const.prodMk measurable_id
    have hp : Measurable (heatP (A n) f) := (heatP_joint_measurable hf.measurable).comp hpair
    exact measurable_const.mul (hp.eNorm.pow_const _)
  have hlim (x : HeatSpace d) : Tendsto (fun n => W n x) atTop
      (𝓝 ((1/2 : ℝ≥0∞) * ‖f x‖ₑ ^ (2:ℝ))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp
      (small_time hf hfc x).eNorm) (Or.inr (by norm_num))
  unfold complexInputEnergy
  rw [← lintegral_const_mul' _ _ (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞)]
  calc
    _ = ∫⁻ x, liminf (fun n => W n x) atTop := lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, W n x) atTop := lintegral_liminf_le hm
    _ ≤ squareOutputEnergy 2 lam f := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards with n
      have ha : 0 < A n := by unfold A; positivity
      simp only [W, ENNReal.rpow_two]
      rw [lintegral_const_mul' _ _ (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞)]
      exact lower_at hd hi hf.measurable hl ha

/-- The time-space measure restricted to strictly positive times. -/
private def μ (d : ℕ) : Measure (ℝ × HeatSpace d) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

/-- The linear vector of spatial derivatives whose L² norm equals the square-function norm. -/
private def V {d : ℕ} (f : HeatSpace d → ℂ) (z : ℝ × HeatSpace d) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i => heatGrad z.1 f i z.2)

/-- The L² norm of the vector derivative on time-space. -/
private def N {d : ℕ} (f : HeatSpace d → ℂ) := eLpNorm (V f) 2 (μ d)

/-- The square of the extended L² norm, including vector-valued functions. -/
private lemma square_norm {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [ENorm Y]
    {ν : Measure X} {g : X → Y} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂ν := by
  rw [← ENNReal.rpow_two, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (by norm_num) hg, ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0)]

/-- Tonelli makes the derivative norm independent of the aperture. -/
private lemma vector_energy {d : ℕ} {f : HeatSpace d → ℂ} (hm : Measurable f)
    {lam : ℝ} (hl : 0 ≤ lam) : N f ^ 2 = squareOutputEnergy 2 lam f := by
  have hv : Measurable (V f) := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => heatGrad_joint_measurable i hm)
  have he (z : ℝ × HeatSpace d) :
      ‖V f z‖ₑ ^ (2:ℝ) = ENNReal.ofReal (heatGradSq z.1 f z.2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      EuclideanSpace.norm_sq_eq] <;> rfl
  rw [N, square_norm hv.aestronglyMeasurable, aperture_energy_equal lam hl hm]
  simp_rw [he]
  unfold μ
  exact lintegral_prod _ (heatGradSq_joint_measurable hm).ennreal_ofReal.aemeasurable

/-- The input energy is finite for each L² representative. -/
private lemma finite_input {d : ℕ} {f : HeatSpace d → ℂ} (hf : MemLp f 2 volume) :
    complexInputEnergy 2 f < ∞ := by
  rw [complexInputEnergy, ← square_norm hf.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hf.eLpNorm_lt_top

/-- The derivative vector respects subtraction almost everywhere on time-space. -/
private lemma sub_vector {d : ℕ} {f g : HeatSpace d → ℂ} (hm : Measurable f)
    (hn : Measurable g) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    V (f-g) =ᵐ[μ d] V f - V g := by
  have ha : ∀ᵐ z ∂μ d, 0 < z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0:ℝ)))
      (ν := (volume : Measure (HeatSpace d)))).ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ha] with z hz
  ext i : 1
  have h₁ := heatDK_times_L2_integrable _ hz i z.2 hm (finite_input hf)
  have h₂ := heatDK_times_L2_integrable _ hz i z.2 hn (finite_input hg)
  change (∫ y, (heatDK z.1 i z.2 y : ℂ) * (f y - g y)) =
    (∫ y, (heatDK z.1 i z.2 y : ℂ) * f y) - ∫ y, (heatDK z.1 i z.2 y : ℂ) * g y
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂]

/-- The exact scaling of the L² norm. -/
private def K : ℝ≥0∞ := ENNReal.ofReal (1 / Real.sqrt 2)

private lemma K_sq : K ^ 2 = 1/2 := by
  rw [K, ← ENNReal.ofReal_pow (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), one_pow, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma sq_iff {x y : ℝ≥0∞} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y := by
  simpa only [ENNReal.rpow_two] using
    (ENNReal.rpow_le_rpow_iff (x := x) (y := y) (by norm_num : (0:ℝ) < 2))

/-- The established upper estimate gives continuity of the derivative map. -/
private lemma norm_upper {d : ℕ} {f : HeatSpace d → ℂ} (hm : Measurable f)
    (hf : MemLp f 2 volume) : N f ≤ K * eLpNorm f 2 volume := by
  apply sq_iff.mp
  rw [vector_energy hm (le_refl (0:ℝ)), mul_pow, K_sq, square_norm hf.aestronglyMeasurable]
  exact heat_l2_upper_measurable 0 le_rfl hm (finite_input hf)

/-- On continuous compactly supported inputs the reverse inequality follows from the endpoints. -/
private lemma norm_lower_compact {d : ℕ} (hd : 0 < d) {g : HeatSpace d → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) : K * eLpNorm g 2 volume ≤ N g := by
  apply sq_iff.mp
  rw [vector_energy hg.measurable (le_refl (0:ℝ)), compact_eq hd hg hgc le_rfl,
    mul_pow, K_sq, square_norm hg.aestronglyMeasurable] <;> exact le_rfl

/-- Approximation by compactly supported continuous functions proves the reverse estimate. -/
private lemma norm_lower {d : ℕ} (hd : 0 < d) {f : HeatSpace d → ℂ}
    (hm : Measurable f) (hf : MemLp f 2 volume) : K * eLpNorm f 2 volume ≤ N f := by
  let ε (n : ℕ) := ENNReal.ofReal (1 / ((n:ℝ)+1))
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ε] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hk : Tendsto (fun n => K * ε n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := K) he (Or.inr ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun n => N f + K * ε n + K * ε n) atTop (𝓝 (N f)) := by
    simpa using! ((tendsto_const_nhds (x := N f)).add hk).add hk
  apply ge_of_tendsto hlim
  filter_upwards with n
  have hε : ε n ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1/((n:ℝ)+1))).ne'
  obtain ⟨g,hgc,hdist,hg,hgL⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε
  have htri : eLpNorm f 2 volume ≤ eLpNorm g 2 volume + eLpNorm (f-g) 2 volume := by
    have h := eLpNorm_add_le (μ := volume) (f := g) (g := f-g) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rwa [show g + (f-g) = f by abel] at h
  have hout : N g ≤ N f + N (f-g) := by
    unfold N
    rw [eLpNorm_congr_ae (sub_vector hm hg.measurable hf hgL)]
    have h := eLpNorm_sub_le (μ := μ d) (f := V f) (g := V f - V g) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rwa [show V f - (V f - V g) = V g by abel] at h
  have hE := (norm_upper (hm.sub hg.measurable) (hf.sub hgL)).trans (mul_le_mul_right hdist K)
  calc
    _ ≤ K * (eLpNorm g 2 volume + eLpNorm (f-g) 2 volume) := mul_le_mul_right htri _
    _ = K * eLpNorm g 2 volume + K * eLpNorm (f-g) 2 volume := mul_add _ _ _
    _ ≤ N g + K * ε n := add_le_add (norm_lower_compact hd hg hgc) (mul_le_mul_right hdist _)
    _ ≤ _ := add_le_add (hout.trans (add_le_add le_rfl hE)) le_rfl

/-- Sharp L² identity for every complex L² input and every nonnegative aperture. -/
theorem exact_energy {d : ℕ} (hd : 0 < d) {lam : ℝ} (hl : 0 ≤ lam)
    {f : HeatSpace d → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (actualSquare lam f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 / 2 := by
  let g := hf.aestronglyMeasurable.mk f
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := MemLp.ae_eq he hf
  have hE := le_antisymm (norm_upper hm hg) (norm_lower hd hm hg)
  have hsq : actualSquare lam f = actualSquare lam g := funext (actualSquare_ae_congr lam he)
  rw [hsq, eLpNorm_congr_ae he, square_norm (actualSquare_measurable lam hm).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  change squareOutputEnergy 2 lam g = _
  rw [← vector_energy hm hl, hE, mul_pow, K_sq, one_div, div_eq_mul_inv, mul_comm]

end PTZ.R245.ExactTwo
end
