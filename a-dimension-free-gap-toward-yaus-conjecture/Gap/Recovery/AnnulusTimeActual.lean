module

public import Gap.Recovery.AnnulusTime
public import Gap.Recovery.AnnulusNormalSource
public import Gap.Recovery.TracePrimitive
public import Gap.Endpoint.ActualRoundHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Moving Endpoint
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem heatKernel_gradS_zonal (hn : 0 < n) {t : ℝ} (ht : 0 < t) (x y : Amb n) :
    gradS (kernel n t x) y = series n 0 1 t (coord x y) • gradS (coord x) y := by
  have hD : Differentiable ℝ (profile n t) := (series_smooth hn 0 0 ht).differentiable (by simp)
  rw [show kernel n t x = profile n t ∘ coord x from rfl, gradS,
    gradient_coord_comp hD, map_smul, profile,
    (series_deriv_r hn 0 0 ht _).deriv]
  rw [gradS, coord_grad]

theorem measurable_weighted_annulusNormalScore (hn : 0 < n) {ρ e : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (he : Continuous e) (x : Amb n)
    {a b : ℝ} (ha : 0 < a) :
    AEStronglyMeasurable (fun t => ∫ y, normalScoreEnergy n A x t y * e y ^ 2 ∂weighted ρ)
      (volume.restrict (Ioc a b)) := by
  have : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let K : ℝ × Amb n → ℝ := fun p => kernel n p.1 x p.2
  let G : ℝ × Amb n → Amb n := fun p => series n 0 1 p.1 (coord x p.2) • gradS (coord x) p.2
  let N : ℝ × Amb n → ℝ := fun p =>
    (⟪complement A p.2 (G p), G p⟫_ℝ / K p) * e p.2 ^ 2
  have hK : Measurable K := (measurable_round_kernel n).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hSeries : Measurable (fun p : ℝ × Amb n => series n 0 1 p.1 (coord x p.2)) := by
    unfold series
    exact Measurable.tsum fun k => (term_continuous n 0 1 k).measurable.comp
      (measurable_fst.prodMk ((coord_smooth x).continuous.measurable.comp measurable_snd))
  have hGrad := (contDiff_gradS (coord_smooth x)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ × Amb n → Amb n))
  have hG : Measurable G := hSeries.smul hGrad
  have hC : Measurable (fun p : ℝ × Amb n => complement A p.2) :=
    (continuous_complement h.2.1.continuous).measurable.comp measurable_snd
  have hN : Measurable N := by
    unfold N
    have hc : Continuous (fun q : End n × Amb n => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have heval := hc.measurable.comp (hC.prodMk hG)
    have hi : Continuous (fun q : Amb n × Amb n => ⟪q.1,q.2⟫_ℝ) := continuous_fst.inner continuous_snd
    exact ((hi.measurable.comp (heval.prodMk hG)).div hK).mul ((he.pow 2).measurable.comp measurable_snd)
  have hi : StronglyMeasurable (fun t => ∫ y, N (t,y) ∂weighted ρ) :=
    hN.stronglyMeasurable.integral_prod_right'
  refine hi.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : 0 < t := ha.trans ht.1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [N, G, K, normalScoreEnergy, heatKernel_gradS_zonal hn ht' x y]

theorem stressHeatApply_eq_round_heatApply_weight (_hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A)
    (u : Amb n → ℝ) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    stressHeatApply (weighted ρ) u t x = heatApply (kernel n) t (fun y => ρ y * u y) x := by
  rw [stressHeatApply, weighted_integral_eq_mul h, heatApply, ite_eq_right ht.ne']
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem roundHeat_fixed_point_continuousOn (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ContinuousOn (fun t => heatApply (kernel n) t f x) (Ici 0) :=
  (heat_continuous hn hf).comp (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo (fun r : ℝ => (r,x)) (Ici 0)
      (Ici 0 ×ˢ {y | ‖y‖ = Real.sqrt n}) from fun _ hr => ⟨hr,hx⟩)

/-- Integrating the actual normal score on the annulus requires only
the scalar integrated heat and the signed divergence response,
with one numerical constant independent of dimension and time. -/
theorem actual_annulus_normalScore_time :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (hn : 0 < n) {ρ e : Amb n → ℝ} {A : Amb n → End n}
      (h : SmoothPair ρ A) (he : ContDiff ℝ ∞ e) {l : ℝ} (hl : 0 < l)
      {x : Amb n} (hx : ‖x‖ = Real.sqrt n),
      let H := fun t => heatApply (kernel n) t (fun y => ρ y * e y ^ 2) x
      let R := fun t => heatApply (kernel n) t (divS (chargeCurrent ρ A (fun y => e y ^ 2))) x
      (∫ t in l/2..l, ∫ y, normalScoreEnergy n A x t y * e y ^ 2 ∂weighted ρ) ≤
      C/l * (∫ t in 0..2*l, H t) + |∫ t in l/4..2*l, annulusTimeWeight l t * R t| := by
  obtain ⟨C,hC,hCut⟩ := annulus_cutoff_score_bound
  refine ⟨C,hC,?_⟩
  intro n hn ρ e A h he l hl x hx
  let f : Amb n → ℝ := fun y => ρ y * e y^2
  let d := divS (chargeCurrent ρ A (fun y => e y ^ 2))
  let H := fun t => heatApply (kernel n) t f x
  let HD := fun t => heatApply (kernel n) t (lapS f) x
  let R := fun t => heatApply (kernel n) t d x
  let N := fun t => ∫ y, normalScoreEnergy n A x t y * e y ^ 2 ∂weighted ρ
  let a := l/4
  let b := 2*l
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hf : ContDiff ℝ ∞ f := h.1.mul (he.pow 2)
  have hd : ContDiff ℝ ∞ d := contDiff_divS (chargeCurrent_smooth h (he.pow 2))
  have hHc : ContinuousOn H (Ici 0) := roundHeat_fixed_point_continuousOn hn hf hx
  have hHDc : ContinuousOn HD (Ici 0) := roundHeat_fixed_point_continuousOn hn (Geometry.contDiff_lapS hf) hx
  have hRc : ContinuousOn R (Ici 0) := roundHeat_fixed_point_continuousOn hn hd hx
  have hH (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ H t :=
    round_heatKernel_apply_nonneg (actual_heat_kernel hn)
      (fun y hy => mul_nonneg (h.2.2.2 y hy).1.le (sq_nonneg _)) ht.1 hx
  have hN (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ N t := by
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1, h.2.2.1.2.2.2.1] with y hy hyA
    unfold normalScoreEnergy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hyA _)
      (kernel_positive hn (ha.trans_le ht.1) hx hy).le) (sq_nonneg _)
  have hDer (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt H (HD t) t :=
    roundHeat_derivative_source hn (ha.trans_le ht.1) hx hf
  have hIneq (t : ℝ) (ht : t ∈ Icc a b) : N t ≤ HD t + H t / (2*t) - R t := by
    have ht' : 0 < t := ha.trans_le ht.1
    have hh := annulus_weighted_normalScore_le hn h he ht' hx
    have hEq : (fun r => stressHeatApply (weighted ρ) (fun y => e y^2) r x) =ᶠ[𝓝 t] H :=
      (show ∀ᶠ r : ℝ in 𝓝 t, r ∈ Ioi 0 from Ioi_mem_nhds ht').mono
        fun _ hr => stressHeatApply_eq_round_heatApply_weight hn h (fun y => e y^2) hr x
    rw [hEq.deriv_eq, (hDer t ht).deriv, hEq.eq_of_nhds] at hh
    exact hh
  have hHI : IntervalIntegrable H volume 0 b := (hHc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
  have hSub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht => ha.le.trans ht.1
  have hHDI : IntervalIntegrable HD volume a b :=
    (hHDc.mono hSub).intervalIntegrable_of_Icc hab
  have hRI : IntervalIntegrable R volume a b :=
    (hRc.mono hSub).intervalIntegrable_of_Icc hab
  have hHDiv : ContinuousOn (fun t => H t/(2*t)) (Icc a b) :=
    (hHc.mono hSub).div ((continuous_const.mul continuous_id).continuousOn)
      (fun t ht => mul_ne_zero two_ne_zero (ha.trans_le ht.1).ne')
  have hNI : IntervalIntegrable N volume a b := by
    have hBound : IntervalIntegrable (fun t => HD t + H t/(2*t) - R t) volume a b :=
      (hHDI.add (hHDiv.intervalIntegrable_of_Icc hab)).sub hRI
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    apply hBound.1.mono' (measurable_weighted_annulusNormalScore hn h he.continuous x ha)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
    rw [Real.norm_of_nonneg (hN t ht')]
    exact hIneq t ht'
  exact hCut l hl N H HD R hH hN hIneq hDer hNI hHI hHDI hRI

end YauGap.Recovery
