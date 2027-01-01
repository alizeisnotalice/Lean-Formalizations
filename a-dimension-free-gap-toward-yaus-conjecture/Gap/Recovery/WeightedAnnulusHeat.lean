module

public import Gap.Recovery.AnnulusDivergenceSmoothing
public import Gap.Recovery.VectorPrimitiveDual
public import Gap.Recovery.PotentialHeatBand
public import Gap.Moving.MovingHeatJets

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving Metric
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

variable {n : ℕ}

def weightedAnnulusHeat (n : ℕ) (a b : ℝ) (θ : ℝ → ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ t in a..b, θ t * heatApply (Heat.kernel n) t f x

theorem weightedAnnulusHeat_smooth (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (weightedAnnulusHeat n a b θ f) := by
  let time := volume.restrict (Ioc a b)
  let area := round n
  let μ := time.prod area
  let K := Icc a b ×ˢ sphere (0 : Amb n) (Real.sqrt n)
  let J := fun (x : Amb n) (z : ℝ × Amb n) => θ z.1*(Heat.kernel n z.1 x z.2*f z.2)
  let _ : IsFiniteMeasure time := Real.isFiniteMeasure_restrict_Ioc _ _
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hSupp : ∀ᵐ z ∂μ, z ∈ K :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod isClosed_sphere.measurableSet)).2
      (((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Ioc_subset_Icc_self ht).mono
        fun t ht => (round_support n).mono fun y hy => show (t,y) ∈ K from
          ⟨ht,mem_sphere_zero_iff_norm.mpr hy⟩)
  have hD : ContDiffOn ℝ ∞ (Function.uncurry J) ((univ : Set (Amb n)) ×ˢ K) := by
    apply ((hθ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.mul
      ((kernel_spatial_joint_smooth hn).mul (hf.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)).mono
    intro p hp
    exact ⟨mem_univ _,ha.trans_le hp.2.1.1,mem_univ _⟩
  have h := hD.parametric_integral (μ := μ) isOpen_univ hK Subset.rfl (measure_ne_top _ _)
  rw [Measure.restrict_eq_self_of_ae_mem hSupp] at h
  apply contDiffOn_univ.mp
  refine h.congr fun x _ => ?_
  have hxD : ContinuousOn (J x) K := hD.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨mem_univ _,hz⟩)
  have hi := hxD.integrableOn_compact (μ := μ) hK
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hSupp] at hi
  unfold weightedAnnulusHeat
  rw [intervalIntegral.integral_of_le hab,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc a b)] with t ht
  rw [heatApply,ite_eq_right (ha.trans ht.1).ne',← integral_const_mul]

theorem weightedAnnulusHeat_grad (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {θ : ℝ → ℝ} (hθ : Continuous θ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    gradS (weightedAnnulusHeat n a b θ f) x =
      ∫ t in a..b, θ t • gradS (heatApply (Heat.kernel n) t f) x := by
  let P := heatApply (Heat.kernel n)
  let g := fun t x => θ t * P t f x
  have hGrad (t : ℝ) (ht : t ∈ Icc a b) (y : Amb n) :
      gradS (g t) y = θ t • gradS (P t f) y := by
    have hd := ((heat_solves hn hf).2.1 t (ha.trans_le ht.1)).differentiable (by simp) y
    rw [gradS,gradient,show fderiv ℝ (g t) y = θ t • fderiv ℝ (P t f) y
      from (hd.hasFDerivAt.const_mul (θ t)).fderiv, map_smul,map_smul]
    rfl
  have hJ := actual_heat_spatial_jets_on (b := b) hn ha hf.continuous
  have h := roundGrad_time_integral hab (g := g)
    (fun t ht => by
      intro y
      have hd := ((heat_solves hn hf).2.1 t (ha.trans_le ht.1)).differentiable (by simp) y
      exact (hd.hasFDerivAt.const_mul (θ t)).differentiableAt)
    ((hθ.comp continuous_snd).continuousOn.mul hJ.1) (by
      apply ((hθ.comp continuous_snd).continuousOn.smul hJ.2).congr
      intro p hp
      exact (((heat_solves hn hf).2.1 p.2 (ha.trans_le hp.2.1)).differentiable
        (by simp) p.1).hasFDerivAt.const_mul (θ p.2) |>.fderiv)
    x
  change gradS (fun y => ∫ t in a..b, g t y) x = _
  rw [h]
  exact intervalIntegral.integral_congr fun t ht => hGrad t (by rwa [uIcc_of_le hab] at ht) x

/-- Bochner time integration over a compact interval with an L² spatial
slice bound. The result uses the actual spherical probability area and
the squared interval length. -/
theorem round_timeIntegral_sq_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G]
    {a b : ℝ} (hab : a < b) {g : Amb n → ℝ → G}
    (hg : ContinuousOn (Function.uncurry g) ((univ : Set (Amb n)) ×ˢ Icc a b)) {M : ℝ}
    (hM : ∀ t ∈ Icc a b, (∫ x, ‖g x t‖^2 ∂round n) ≤ M) :
    (∫ x, ‖∫ t in a..b,g x t‖^2 ∂round n) ≤ (b-a)^2*M := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let c := fun t : ℝ => max a (min b t)
  let G₀ := fun p : Amb n × ℝ => g p.1 (c p.2)
  let H := fun p : Amb n × ℝ => ‖G₀ p‖^2
  let area := round n
  let time := volume.restrict (Ioc a b)
  let _ : IsFiniteMeasure time := Real.isFiniteMeasure_restrict_Ioc _ _
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hGc : Continuous G₀ := continuousOn_univ.mp <|
    hg.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (fun p _ => ⟨mem_univ _,le_max_left _ _,max_le hab.le (min_le_left _ _)⟩)
  have he (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    dsimp [c]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hEq (x : Amb n) : (∫ t in a..b, g x t) = ∫ t in a..b, G₀ (x,t) :=
    intervalIntegral.integral_congr (by
      intro t ht
      rw [uIcc_of_le hab.le] at ht
      change g x t = g x (c t)
      rw [he t ht])
  have hJ (x : Amb n) :
      ‖∫ t in a..b, G₀ (x,t)‖^2 ≤ (b-a)*(∫ t in a..b, H (x,t)) := by
    let F := fun t : ℝ => G₀ (x,t+a)
    have hF : Continuous F := hGc.comp (continuous_const.prodMk (continuous_id.add continuous_const))
    have h := interval_normSq_integral_le (sub_pos.mpr hab) hF
    have he₁ := intervalIntegral.integral_comp_add_right (fun t => G₀ (x,t))
      (a := 0) (b := b-a) (d := a)
    have he₂ := intervalIntegral.integral_comp_add_right (fun t => H (x,t))
      (a := 0) (b := b-a) (d := a)
    simp only [zero_add,sub_add_cancel] at he₁ he₂
    dsimp only [F] at h
    rw [he₁] at h
    exact h.trans_eq (congrArg ((b-a)*·) he₂)
  have hTime : Smoothing.CompactParam time (fun t => t) :=
    ⟨aestronglyMeasurable_id,Icc a b,isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht⟩
  have hI : Integrable H (area.prod time) :=
    ((Smoothing.round_param n).prod hTime).integrable (hGc.norm.pow 2)
  have hRight : Integrable (fun x => ∫ t,H (x,t) ∂time) area := hI.integral_prod_left
  have hMeas := hGc.measurable.stronglyMeasurable.integral_prod_right' (ν := time)
  have hGi : Integrable (fun x => ‖∫ t,G₀ (x,t) ∂time‖^2) area := by
    apply (hRight.const_mul (b-a)).mono' (hMeas.norm.pow 2).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖‖∫ t, G₀ (x,t) ∂time‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [intervalIntegral.integral_of_le hab.le] using hJ x
  have hB := integral_mono hGi (hRight.const_mul (b-a))
    (fun x => by simpa only [intervalIntegral.integral_of_le hab.le] using hJ x)
  change _ ≤ ∫ x,(b-a)*(∫ t,H (x,t) ∂time) ∂area at hB
  rw [integral_const_mul,integral_integral_swap hI] at hB
  have hQ := integral_mono_ae hI.integral_prod_right (integrable_const M)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      change (∫ x,‖g x (c t)‖^2 ∂area) ≤ M
      rw [he t (Ioc_subset_Icc_self ht)]
      exact hM t (Ioc_subset_Icc_self ht))
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hab.le] at hQ
  simp_rw [hEq,intervalIntegral.integral_of_le hab.le]
  exact hB.trans ((mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hab.le)).trans_eq (by ring))

end YauGap.Recovery
