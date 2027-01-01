module

public import Gap.Recovery.RoundAngleContinuity
public import Gap.Angular.SobolevClipping
public import Gap.Endpoint.ChargeDomination

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace ENNReal Interval

variable {n : ℕ}

theorem round_bounded_lone_of_ltwo {F : ℕ → Amb n → ℝ} {f : Amb n → ℝ}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hf : MemLp f 2 (round n))
    (hM : Tendsto (fun j => ∫ x, (F j x-f x)^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |F j x-f x| ∂round n) atTop (𝓝 0) :=
  Endpoint.tendsto_integral_abs_of_tendsto_integral_sq (fun _ => round n) (fun j x => F j x-f x)
    (by norm_num : 0 ≤ (1:ℝ)) (fun _ => by rw [measure_univ,ENNReal.toReal_one])
    (fun j => (((hF j).sub hf).integrable (by norm_num)).abs)
    (fun j => ((hF j).sub hf).integrable_sq) hM

theorem weak_weighted_integral_convergence {ρ f : Amb n → ℝ}
    (D : RoundDensityBounds ρ) {F : ℕ → Amb n → ℝ}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hf : MemLp f 2 (round n))
    (hM : Tendsto (fun j => ∫ x, (F j x-f x)^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x,F j x ∂weighted ρ) atTop (𝓝 (∫ x,f x ∂weighted ρ)) := by
  let μ := weighted ρ
  let : IsFiniteMeasure (weighted ρ) :=
    ⟨(D.weighted_le univ).trans_lt (by rw [smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.ofReal_lt_top)⟩
  have hF' (j : ℕ) : Integrable (F j) μ :=
    ((hF j).of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le).integrable (by norm_num)
  have hf' : Integrable f μ :=
    (hf.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le).integrable (by norm_num)
  have hL := round_bounded_lone_of_ltwo hF hf hM
  have hLim := hL.const_mul (ENNReal.ofReal D.upper).toReal
  simp only [mul_zero] at hLim
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ => norm_nonneg _) (fun j => ?_)
  rw [Real.norm_eq_abs,← integral_sub (hF' j) hf']
  have hi : Integrable (fun x => |F j x-f x|) (round n) :=
    (((hF j).sub hf).integrable (by norm_num)).abs
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_measure D.weighted_le (ae_of_all _ fun _ => abs_nonneg _)
      (hi.smul_measure ENNReal.ofReal_ne_top)).trans_eq (integral_smul_measure _ _))

theorem weak_stress_gradient_energy_convergence {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (D : RoundDensityBounds ρ)
    {F : ℕ → Amb n → Amb n} {f : Amb n → Amb n}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hf : MemLp f 2 (round n))
    (hM : Tendsto (fun j => ∫ x, ‖F j x-f x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ⟪A x (F j x),F j x⟫_ℝ ∂weighted ρ) atTop
      (𝓝 (∫ x,⟪A x (f x),f x⟫_ℝ ∂weighted ρ)) := by
  have hA := h.2.1.continuous.aestronglyMeasurable (μ := weighted ρ)
  have hAB : ∀ᵐ x ∂weighted ρ, ‖A x‖ ≤ 1 := h.2.2.1.2.2.2.1.mono
    fun _ hx => Smoothing.admissible_norm_le hx
  exact tendsto_boundedOperator_quadratic hA hAB
    (fun j => (hF j).of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le)
    (hf.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le)
    (sq_integral_tendsto_weighted D hF hf hM)

/-- Uniform-in-time angular continuity passes through the actual
averaged angle interval at every fixed annulus. -/
theorem weak_annulus_angle_convergence (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {F : ℕ → Amb n → ℝ} {f : Amb n → ℝ}
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hf : Measurable f)
    (hB : ∀ j x, ‖x‖ = Real.sqrt n → |F j x| ≤ M)
    (hb : ∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ M)
    (hL : Tendsto (fun j => ∫ x, |F j x-f x| ∂round n) atTop (𝓝 0)) :
    let H := fun w t => RoundNormal.angularI n hn ρ A t (w ∘ radial n) (w ∘ radial n)
    Tendsto (fun j => ∫ t in l/2..l,H (F j) t) atTop (𝓝 (∫ t in l/2..l, H f t)) := by
  intro H
  obtain ⟨C,hC,hLip⟩ := round_angular_boundedLone_lipschitz hn h hM
  let area := Rotation.sphericalProbability (Amb n)
  let a := RoundNormal.rotationTangentAngle n hn A
  have ha := rotationTangentAngle_continuous hn h
  have hCont (j : ℕ) : Continuous (H (F j)) := by
    let g := ρ*F j
    have hg : Continuous g := h.1.continuous.mul (hF j).continuous
    have hEq : H (F j) = fun t => ∫ x, g (radial n x)*annulusRotationRow hn g a t x ∂area :=
      funext (fun t => annulus_pair_disintegrate hn h (hF j).continuous ha t)
    rw [hEq]
    let B := fun t x => g (radial n x)*annulusRotationRow hn g a t x
    have hB : Continuous (Function.uncurry B) :=
      ((hg.comp (continuous_radial n)).comp continuous_snd).mul
        (annulusRotationRow_joint_continuous hn hg ha)
    simpa only [B,Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := area) hB (isCompact_univ : IsCompact (univ : Set (UnitRound n)))
  have hJ : ∀ t, Tendsto (fun j => H (F j) t) atTop (𝓝 (H f t)) := by
    intro t
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hUp := hL.const_mul C
    rw [mul_zero] at hUp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun _ => norm_nonneg _) (fun j => by
        rw [Real.norm_eq_abs]
        exact hLip t (hF j).continuous.measurable hf (hB j) hb)
  have hFm : Measurable (H f) :=
    measurable_of_tendsto_metrizable (fun j => (hCont j).measurable) (tendsto_pi_nhds.mpr hJ)
  let μ := volume.restrict (Ioc (l/2) l)
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  have hTol0 : ∀ᶠ j in atTop, C*(∫ x, |F j x-f x| ∂round n) < 1 := by
    have hUp := hL.const_mul C
    rw [mul_zero] at hUp
    exact hUp.eventually_lt_const (by norm_num)
  obtain ⟨j,hj⟩ := hTol0.exists
  have hDom : ∀ t, ‖H f t‖ ≤ ‖H (F j) t‖+1 := by
    intro t
    have he : H f t = (H f t-H (F j) t)+H (F j) t := by ring
    rw [he]
    have hNear := (hLip t (hF j).continuous.measurable hf (hB j) hb).trans hj.le
    rw [← Real.norm_eq_abs,norm_sub_rev] at hNear
    have hh := (norm_add_le (H f t-H (F j) t) (H (F j) t)).trans
      (add_le_add hNear (le_refl ‖H (F j) t‖))
    exact hh.trans_eq (add_comm _ _)
  have hRef : Integrable (H (F j)) μ := ((hCont j).continuousOn (s := Icc (l/2) l)).integrableOn_compact
    isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hi : Integrable (H f) μ := (hRef.norm.add (integrable_const 1)).mono' hFm.aestronglyMeasurable
    (ae_of_all _ hDom)
  have ht : l/2 ≤ l := by linarith
  simp only [intervalIntegral.integral_of_le ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖H f t‖+1)
  · exact Eventually.of_forall fun j => (hCont j).aestronglyMeasurable
  · filter_upwards [hTol0] with j hj
    apply ae_of_all
    intro t
    have he : H (F j) t = (H (F j) t-H f t)+H f t := by ring
    rw [he]
    have hNear := (hLip t (hF j).continuous.measurable hf (hB j) hb).trans hj.le
    rw [← Real.norm_eq_abs] at hNear
    exact (norm_add_le _ _).trans ((add_le_add hNear le_rfl).trans_eq (add_comm _ _))
  · exact hi.norm.add (integrable_const 1)
  · exact ae_of_all _ hJ

end YauGap.Recovery
