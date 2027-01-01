module

public import Gap.Moving.WeakHeatInitial
public import Gap.Moving.PotentialTestGreen
public import Gap.Moving.TruncatedPotentialLaplacian
public import Gap.Recovery.RoundJointHeat

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Endpoint YauGap.Recovery

set_option maxRecDepth 1500 in
set_option maxHeartbeats 850000 in
/-- The actual weak central initial layer, with the exact obstacle measure. -/
theorem actual_early_potential_weak_test {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₀ : ∀ᵐ x ∂round n, 0 ≤ ψ x) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let H := actualMovingDensity hn p pair hε b u q
    let W := obstacleWeight b (weightedH2Value p u)
    (∀ᵐ x ∂round n, scaleCeiling s t/(2^52:ℝ) < v t x → ψ x = 0) →
      Integrable (fun x => (∫ l in 0..t, H l x)*(-lapS ψ x)) (round n) ∧
      (∫ x, (∫ l in 0..t, H l x)*(-lapS ψ x) ∂round n) ≤
        (∫ x, ψ x*W x ∂weighted ρ)+((3/2)/t)*(∫ x, v t x*ψ x ∂round n) := by
  let μ := round n
  let U := ε^2/32
  let H := actualMovingDensity hn p pair hε b u q
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let W := obstacleWeight b (weightedH2Value p u)
  let P := fun a x => ∫ l in a..t, H l x
  let D := fun x => -lapS ψ x
  let I := Ioc 0 t
  change (∀ᵐ x ∂μ, scaleCeiling s t/(2^52:ℝ) < v t x → ψ x = 0) →
    Integrable (fun x => P 0 x*D x) μ ∧
     (∫ x, P 0 x*D x ∂μ) ≤ (∫ x, ψ x*W x ∂weighted ρ)+((3/2)/t)*(∫ x, v t x*ψ x ∂μ)
  intro hOut
  have hU : 0 < U := by unfold U; positivity
  have htU' : t < U := by unfold U; linarith only [ht,htU]
  obtain ⟨B,hB,hBound⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  have hAbs (l : ℝ) (hl : l ∈ Ioc 0 U) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |H l x| ≤ B := by
    rw [abs_of_nonneg (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl.1 hx).le]
    rw [← actualScaleInput_eq hn p pair hε b u q hl]
    exact hBound l hl x hx
  have hJets (a : ℝ) (ha : 0 < a) := actual_moving_heat_jets hn p pair (b := b) hs.le hε hM u q hq hu ha
  have hSmooth (l : ℝ) (hl : 0 < l) : ContDiff ℝ ∞ (H l) :=
    actual_moving_density_smooth hn p pair (b := b) hs.le hε u q hq hu hl
  have hD : Continuous D := (YauGap.Geometry.contDiff_lapS hψ).continuous.neg
  have hTest := isotropic_round_stress hn
  have hDi : Integrable D μ := hTest.integrable hD
  have hvC : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU'.le
      (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hvi : Integrable (fun x => v t x*ψ x) μ := hTest.integrable (hvC.mul hψ.continuous)
  have hHj : ContinuousOn (fun r : Amb n × ℝ => H r.2 r.1) (univ ×ˢ I) := by
    intro r hr
    have hr' : 0 < r.2 ∧ r.2 < U := ⟨hr.2.1,hr.2.2.trans_lt htU'⟩
    have hn' : univ ×ˢ Icc (r.2/2) U ∈ 𝓝 r :=
      prod_mem_nhds univ_mem (Icc_mem_nhds (half_lt_self hr'.1) hr'.2)
    exact (((hJets (r.2/2) (half_pos hr'.1)).1 r
      ⟨mem_univ _,(half_lt_self hr'.1).le,hr'.2.le⟩).continuousAt hn').continuousWithinAt
  let H₀ := (univ ×ˢ I : Set (Amb n × ℝ)).piecewise (fun r => H r.2 r.1) (fun _ => 0)
  have hHm : Measurable H₀ :=
    hHj.measurable_piecewise continuous_const.continuousOn (MeasurableSet.univ.prod measurableSet_Ioc)
  have hH₀ (x : Amb n) : (fun l => H₀ (x,l)) =ᵐ[volume.restrict I] fun l => H l x :=
    (ae_restrict_mem measurableSet_Ioc).mono fun l hl => piecewise_eq_of_mem _ _ _ ⟨mem_univ x,hl⟩
  have hHb (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : IntegrableOn (fun l => H l x) (Ioc 0 t) := by
    have hI : IntegrableOn (fun _ : ℝ => B) (Ioc 0 t) := integrableOn_const measure_Ioc_lt_top.ne
    have he := ((hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr (hH₀ x)
    apply hI.mono' he
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    exact hAbs l ⟨hl.1,hl.2.trans htU'.le⟩ x hx
  have hPi : Integrable (fun x => P 0 x*D x) μ := by
    have hPm : AEStronglyMeasurable (P 0) μ := by
      have hP' := (hHm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict I)).aestronglyMeasurable (μ := μ)
      apply hP'.congr
      exact ae_of_all _ fun x => by
        change (∫ l in I, H₀ (x,l)) = P 0 x
        rw [show P 0 x = ∫ l in I, H l x from intervalIntegral.integral_of_le ht.le]
        exact integral_congr_ae (hH₀ x)
    apply (hDi.norm.const_mul (B*t)).mono' (hPm.mul hD.aestronglyMeasurable)
    filter_upwards [round_support n] with x hx
    have hBound₀ := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t)
      (f := fun l => H l x) (C := B) (fun l hl => by
        rw [uIoc_of_le ht.le] at hl
        exact hAbs l ⟨hl.1,hl.2.trans htU'.le⟩ x hx)
    rw [sub_zero,abs_of_nonneg ht.le] at hBound₀
    change ‖P 0 x*D x‖ ≤ B*t*‖D x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hBound₀ (norm_nonneg _)
  have hEarly (a : ℝ) (ha : a ∈ Ioc 0 t) :
      (∫ x, P a x*D x ∂μ) ≤
        (∫ x, H a x*ψ x ∂μ)+((3/2)/t)*(∫ x, v t x*ψ x ∂μ) := by
    have hj (r : Amb n × ℝ) (hr : r ∈ (univ : Set (Amb n)) ×ˢ Icc a t) :
        r ∈ (univ : Set (Amb n)) ×ˢ Icc a U := ⟨hr.1,hr.2.1,hr.2.2.trans htU'.le⟩
    have hf₀ := (hJets a ha.1).1.mono hj
    have hw : ContinuousOn (fun r : Amb n × ℝ => fderiv ℝ (gradS (H r.2)) r.1)
        (univ ×ˢ Icc a U) := (hJets a ha.1).2.2
    have hΔ := (round_lap_joint_continuous (H := H) hw).mono hj
    rw [round_interval_laplacian_test hn ha.2 (fun l hl => hSmooth l (ha.1.trans_le hl.1)) hf₀ hΔ hψ]
    have r₁ : Integrable (fun x => (-(∫ l in a..t, lapS (H l) x))*ψ x) μ := by
      obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hψ.continuous.continuousOn
      exact (round_interval_integrable ha.2 hΔ).neg.mul_bdd hψ.continuous.aestronglyMeasurable hK
    have r₂ : Integrable (fun x => H a x*ψ x) μ :=
      hTest.integrable ((hSmooth a ha.1).continuous.mul hψ.continuous)
    have r₃ : Integrable (fun x => ((3/2:ℝ)/t)*(v t x*ψ x)) μ := hvi.const_mul _
    have he : (∫ x, H a x*ψ x ∂μ)+((3/2)/t)*(∫ x, v t x*ψ x ∂μ) =
      ∫ x, H a x*ψ x+((3/2)/t)*(v t x*ψ x) ∂μ := by
      rw [integral_add r₂ r₃,integral_const_mul]
    rw [he]
    apply integral_mono_ae r₁ (r₂.add r₃)
    filter_upwards [round_support n,hψ₀,hOut] with x hx hxψ hxOut
    change (-(∫ l in a..t, lapS (H l) x))*ψ x ≤ H a x*ψ x+((3/2:ℝ)/t)*(v t x*ψ x)
    by_cases heq : v t x ≤ scaleCeiling s t/(2^52:ℝ)
    · have h := actual_truncated_early_potential_laplacian hn p pair hs hε hb hM u q hq hq₀ hu ha.1 ha.2 htU hx heq
      have h' := mul_le_mul_of_nonneg_right h hxψ
      exact h'.trans_eq (by ring)
    · simp only [hxOut (lt_of_not_ge heq),mul_zero,add_zero,le_refl]
  have hEarlyLimit : (∫ x, P 0 x*D x ∂μ) ≤
      (∫ x, ψ x*W x ∂weighted ρ)+((3/2)/t)*(∫ x, v t x*ψ x ∂μ) := by
    let L := fun a => ∫ x, P a x*D x ∂μ
    let R := fun a => (∫ x, H a x*ψ x ∂μ)+((3/2)/t)*(∫ x, v t x*ψ x ∂μ)
    have haev : ∀ᶠ a in 𝓝[>] (0:ℝ), a < t :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht)
    have hLR : L ≤ᶠ[𝓝[>] (0:ℝ)] R := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),haev]
        with a ha ha'
      exact hEarly a ⟨ha,ha'.le⟩
    let C := ((3/2:ℝ)/t)*(∫ x, v t x*ψ x ∂μ)
    have hConst : Tendsto (fun _ : ℝ => C) (𝓝[>] (0:ℝ)) (𝓝 C) := tendsto_const_nhds
    have hRt := (actual_moving_density_weak_initial hn p pair (b := b) hs hε hM u q hq hu hψ).add hConst
    have hLt : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 (L 0)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => (B*t)*‖D x‖)
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),haev]
          with a ha ha'
        have hi := round_interval_integrable ha'.le ((hJets a ha).1.mono (fun _ hr =>
          ⟨hr.1,hr.2.1,hr.2.2.trans htU'.le⟩))
        exact hi.aestronglyMeasurable.mul hD.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),haev]
          with a ha ha'
        filter_upwards [round_support n] with x hx
        have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
          (f := fun l => H l x) (C := B) (fun l hl => by
            rw [uIoc_of_le ha'.le] at hl
            exact hAbs l ⟨ha.trans hl.1,hl.2.trans htU'.le⟩ x hx)
        rw [abs_of_nonneg (sub_nonneg.mpr ha'.le)] at hh
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
          (sub_le_self _ ha.le) hB)) (norm_nonneg _)
      · exact hDi.norm.const_mul _
      · filter_upwards [round_support n] with x hx
        have hL' : Tendsto (fun a => P a x) (𝓝[>] (0:ℝ)) (𝓝 (P 0 x)) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
          have hBz : Tendsto (fun a : ℝ => B*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
            have hh : Continuous (fun a : ℝ => B*a) := by fun_prop
            simpa only [mul_zero] using
              (hh.continuousAt (x := (0:ℝ))).tendsto.mono_left
                (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
          apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBz
          filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),haev]
            with a ha ha'
          have hi₀ : IntervalIntegrable (fun l => H l x) volume 0 a :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr ((hHb x hx).mono_set
              (fun _ hl => ⟨hl.1,hl.2.trans ha'.le⟩))
          have hi₁ : IntervalIntegrable (fun l => H l x) volume a t :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'.le).mpr ((hHb x hx).mono_set
              (fun _ hl => ⟨ha.trans hl.1,hl.2⟩))
          have hh := intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁
          have hEq : P a x-P 0 x = -(∫ l in 0..a, H l x) := by dsimp only [P]; linarith only [hh]
          rw [hEq,norm_neg]
          have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := a)
            (f := fun l => H l x) (C := B) (fun l hl => by
              rw [uIoc_of_le ha.le] at hl
              exact hAbs l ⟨hl.1,hl.2.trans (ha'.le.trans htU'.le)⟩ x hx)
          simpa only [sub_zero,abs_of_nonneg ha.le] using he
        exact hL'.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hLt hRt hLR
  exact ⟨hPi,hEarlyLimit⟩

end YauGap.Moving
