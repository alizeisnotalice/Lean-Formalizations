module

public import Gap.Core.Heat
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory Set Metric
open scoped Topology BoundedContinuousFunction

@[expose] public section

namespace YauGap.Heat

open YauGap.Geometry

variable {n : ℕ}

noncomputable def zoneApproximation (n : ℕ) (j : ℕ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ y, power n j (coord x y) * f y ∂round n

theorem zonePower_mass (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (j : ℕ) :
    (∫ y, power n j (coord x y) ∂round n) = 1 := by
  simpa only [moment,powerJet_zero] using round_moment hn hx j

theorem zonePower_displacement (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (j : ℕ) :
    (∫ y, power n j (coord x y) * dist x y ^ 2 ∂round n) =
      2 * (n : ℝ) * ((n : ℝ)+1) / ((n : ℝ)+(j : ℝ)+1) := by
  let p := power n j ∘ coord x
  have hp : Continuous p := (power_smooth n j).continuous.comp (coord_smooth x).continuous
  have hi₁ := (isotropic_round_stress hn).integrable hp
  have hi₂ : Integrable (fun y ↦ p y * coord x y) (round n) :=
    (isotropic_round_stress hn).integrable (hp.mul (coord_smooth x).continuous)
  calc
    _ = ∫ y, (4*(n : ℝ)) * (p y - p y * coord x y) ∂round n := by
      apply integral_congr_ae
      filter_upwards [round_support n] with y hy
      rw [coord_dist hn hx hy]
      change p y * (4 * (n : ℝ) * (1 - coord x y)) = _
      ring
    _ = _ := by
      rw [integral_const_mul,integral_sub hi₁ hi₂]
      change 4*(n : ℝ) * ((∫ y, power n j (coord x y) ∂round n) -
        (∫ y, power n j (coord x y) * coord x y ∂round n)) = _
      have hSecond := moment_times_coord hn hx j
      simp only [powerJet_zero] at hSecond
      rw [zonePower_mass hn hx, hSecond, scale_succ]
      field_simp [(scale_pos n j).ne']
      ring

theorem zoneApproximation_error
    (hn : 0 < n) (f : Amb n →ᵇ ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (j : ℕ)
    (hfδ : ∀ x y : Amb n, ‖x‖ = Real.sqrt n → ‖y‖ = Real.sqrt n → dist x y < δ →
      |f y - f x| ≤ ε)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |zoneApproximation n j f x - f x| ≤
      ε + (2 * ‖f‖ / δ^2) * (2 * (n : ℝ) * ((n : ℝ)+1) / ((n : ℝ)+(j : ℝ)+1)) := by
  let p := power n j ∘ coord x
  have hp : Continuous p := (power_smooth n j).continuous.comp (coord_smooth x).continuous
  have I {u : Amb n → ℝ} (hu : Continuous u) : Integrable u (round n) :=
    (isotropic_round_stress hn).integrable hu
  have he : zoneApproximation n j f x - f x = ∫ y, p y * (f y - f x) ∂round n := by
    simp_rw [mul_sub]
    have hif : Integrable (fun y ↦ p y * f y) (round n) := I (hp.mul f.continuous)
    have hic : Integrable (fun y ↦ p y * f x) (round n) := I (hp.mul continuous_const)
    rw [integral_sub hif hic, integral_mul_const]
    change _ = _ - (∫ y, power n j (coord x y) ∂round n) * f x
    rw [zonePower_mass hn hx, one_mul]
    rfl
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun y ↦ |p y * (f y - f x)|) (round n) :=
    I ((hp.mul (f.continuous.sub continuous_const)).abs)
  have hU : Continuous (fun y ↦ ε * p y + (2 * ‖f‖ / δ^2) * (p y * dist x y^2)) :=
    (hp.const_mul ε).add ((hp.mul ((continuous_const.dist continuous_id).pow 2)).const_mul _)
  refine (integral_mono_ae hi (I hU) ?_).trans_eq ?_
  · filter_upwards [round_support n] with y hy
    have hp0 : 0 ≤ p y := power_nonneg n j (coord_range hn hx hy).1
    have hd0 : 0 ≤ 2 * ‖f‖ / δ^2 * dist x y^2 := by positivity
    have hb : |f y - f x| ≤ ε + (2 * ‖f‖ / δ^2) * dist x y^2 := by
      by_cases h : dist x y < δ
      · linarith only [hfδ x y hx hy h,hd0]
      · have hSq : δ^2 ≤ dist x y^2 := pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
        have hbd : |f y - f x| ≤ 2 * ‖f‖ := by
          calc
            _ ≤ |f y| + |f x| := abs_sub _ _
            _ ≤ ‖f‖ + ‖f‖ := by simpa only [← Real.norm_eq_abs] using
              (add_le_add (f.norm_coe_le_norm y) (f.norm_coe_le_norm x))
            _ = _ := by ring
        have hpoly := mul_le_mul_of_nonneg_left hSq
          (show 0 ≤ 2 * ‖f‖ / δ^2 by positivity)
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')] at hpoly
        linarith
    rw [abs_mul, abs_of_nonneg hp0]
    calc
      _ ≤ p y * (ε + (2 * ‖f‖ / δ^2) * dist x y^2) := mul_le_mul_of_nonneg_left hb hp0
      _ = _ := by ring
  · have he1 : Integrable (fun y ↦ ε * p y) (round n) := I (hp.const_mul ε)
    have he2 : Integrable (fun y ↦ (2 * ‖f‖ / δ^2) * (p y * dist x y^2)) (round n) :=
      I ((hp.mul ((continuous_const.dist continuous_id).pow 2)).const_mul _)
    rw [integral_add he1 he2, integral_const_mul, integral_const_mul]
    change ε * (∫ y, power n j (coord x y) ∂round n) +
      _ * (∫ y, power n j (coord x y) * dist x y^2 ∂round n) = _
    rw [zonePower_mass hn hx, zonePower_displacement hn hx,mul_one]

theorem zoneApproximation_fubini
    (hn : 0 < n) (μ : Measure (Amb n)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (f : Amb n →ᵇ ℝ) (j : ℕ) :
    (∫ x, zoneApproximation n j f x ∂μ) =
      ∫ y, f y * (∫ x, power n j (coord y x) ∂μ) ∂round n := by
  let F (p : Amb n × Amb n) := power n j (coord p.1 p.2) * f p.2
  have hFC : Continuous F :=
    ((power_smooth n j).continuous.comp (coord_pair_smooth n).continuous).mul
      (f.continuous.comp continuous_snd)
  have hS : ∀ᵐ p ∂μ.prod (round n), ‖p.1‖ = Real.sqrt n ∧ ‖p.2‖ = Real.sqrt n := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    filter_upwards [hμ] with x hx
    exact (round_support n).mono (fun _ hy ↦ ⟨hx, hy⟩)
  have hFi : Integrable F (μ.prod (round n)) := by
    refine Integrable.of_bound hFC.aestronglyMeasurable (scale n j * ‖f‖) ?_
    filter_upwards [hS] with z hz
    have hr := coord_range hn hz.1 hz.2
    dsimp only [F]
    rw [norm_mul,power,Real.norm_of_nonneg (mul_nonneg (scale_pos n j).le (pow_nonneg hr.1 _))]
    apply mul_le_mul _ (f.norm_coe_le_norm z.2) (norm_nonneg _) (scale_pos n j).le
    exact mul_le_of_le_one_right (scale_pos n j).le (pow_le_one₀ hr.1 hr.2)
  have h := integral_integral_swap (f := fun x y ↦ F (x,y)) hFi
  change (∫ x, zoneApproximation n j f x ∂μ) =
    (∫ y, ∫ x, power n j (coord x y) * f y ∂μ ∂round n) at h
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    change (∫ x, power n j (coord x y) * f y ∂μ) = _
    rw [integral_mul_const,mul_comm]
    simp_rw [coord_comm _ y]

/-- Moments of the normalized zonal powers determine a probability on the
sphere. The proof uses their dimension-fixed approximation of the identity. -/
theorem measure_eq_of_zonePower_moments (hn : 0 < n)
    (μ ν : Measure (Amb n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    (hm : ∀ x : Amb n, ‖x‖ = Real.sqrt n → ∀ j : ℕ,
      (∫ y, power n j (coord x y) ∂μ) = ∫ y, power n j (coord x y) ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hAe (j : ℕ) : (∫ x, zoneApproximation n j f x ∂μ) =
      ∫ x, zoneApproximation n j f x ∂ν := by
    rw [zoneApproximation_fubini hn μ hμ,zoneApproximation_fubini hn ν hν]
    exact integral_congr_ae ((round_support n).mono (fun z hz ↦ congrArg (f z * ·) (hm z hz j)))
  have hUC := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  have hh (ε : ℝ) (hε : 0 < ε) : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 4*ε := by
    obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    let C := (2 * ‖f‖ / δ^2) * (2 * (n : ℝ) * ((n : ℝ)+1))
    obtain ⟨j,hj⟩ := exists_nat_gt (C / ε)
    have he : (2 * ‖f‖ / δ^2) * (2 * (n : ℝ) * ((n : ℝ)+1) / ((n : ℝ)+(j : ℝ)+1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact ((div_lt_iff₀ hε).mp hj).le.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hδ' (x y : Amb n) (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n)
        (hd : dist x y < δ) : |f y - f x| ≤ ε := by
      have hh' := hδf x (by simpa [mem_sphere_iff_norm] using hx)
        y (by simpa [mem_sphere_iff_norm] using hy) hd
      simpa [Real.dist_eq, abs_sub_comm] using hh'.le
    have hB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
        |zoneApproximation n j f x - f x| ≤ 2*ε := by
      have h := zoneApproximation_error hn f hε hδ j hδ' hx
      linarith only [h,he]
    have hI (σ : Measure (Amb n)) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) :
        |(∫ x, zoneApproximation n j f x ∂σ) - ∫ x, f x ∂σ| ≤ 2*ε := by
      have hc : Continuous (zoneApproximation n j f) := by
        let G (p : Amb n × Amb n) := power n j (coord p.1 p.2) * f p.2
        have hG : Continuous G := ((power_smooth n j).continuous.comp
          (coord_pair_smooth n).continuous).mul (f.continuous.comp continuous_snd)
        exact (Smoothing.round_param n).continuous_integral hG
      have hib : Integrable (fun x ↦ zoneApproximation n j f x - f x) σ :=
        Integrable.of_bound (hc.sub f.continuous).aestronglyMeasurable (2*ε)
          (hσ.mono (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x hx))
      have hif : Integrable f σ := f.integrable (μ := σ)
      have hsum : Integrable (zoneApproximation n j f) σ := by
        convert hib.add hif using 1
        funext x
        exact (sub_add_cancel _ _).symm
      rw [← integral_sub hsum hif, ← Real.norm_eq_abs]
      have hb : ∀ᵐ x ∂σ, ‖zoneApproximation n j f x - f x‖ ≤ 2*ε :=
        hσ.mono (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x hx)
      exact (norm_integral_le_of_norm_le_const hb).trans_eq (by simp)
    have hL := hI μ hμ
    have hR := hI ν hν
    rw [hAe j] at hL
    rw [abs_le]
    constructor <;>
      linarith only [(abs_le.mp hL).1,(abs_le.mp hL).2,(abs_le.mp hR).1,(abs_le.mp hR).2]
  have hz : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 0 := by
    by_contra! hpos
    linarith [hh (_/8) (div_pos hpos (by norm_num))]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end YauGap.Heat
