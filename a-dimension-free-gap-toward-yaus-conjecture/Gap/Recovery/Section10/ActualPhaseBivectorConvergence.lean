module
public import Gap.Recovery.Section10.ActualPhaseBivectorContinuity
public import Gap.Recovery.AnnulusWeakConvergence

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace ENNReal Interval
variable {n:ℕ}
/-- Uniform-in-time angular continuity passes through the actual
averaged angle interval at every fixed annulus. -/
theorem weak_annulus_bivector_angle_convergence (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {F : ℕ → Amb n → ℝ} {f : Amb n → ℝ}
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (hf : Measurable f)
    (hB : ∀ j x, ‖x‖ = Real.sqrt n → |F j x| ≤ M)
    (hb : ∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ M)
    (hL : Tendsto (fun j => ∫ x, |F j x-f x| ∂round n) atTop (𝓝 0)) :
    let H := fun w t => RoundNormal.angularIHat n hn ρ A t (w ∘ radial n) (w ∘ radial n)
    Tendsto (fun j => ∫ t in l/2..l,H (F j) t) atTop (𝓝 (∫ t in l/2..l, H f t)) := by
  intro H
  obtain ⟨C,hC,hLip⟩ := round_bivector_angular_boundedLone_lipschitz hn h hM
  let area := Rotation.sphericalProbability (Amb n)
  let a := RoundNormal.rotationBivectorAngle n hn A
  have ha := rotationBivectorAngle_continuous hn h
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
