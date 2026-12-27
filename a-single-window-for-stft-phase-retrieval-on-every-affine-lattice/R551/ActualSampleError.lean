module
public import R551.ActualTranslationEstimate
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

theorem conjLp_isometry {d : ℕ} : Isometry (conjLp (d:=d)) :=
  (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.isometry_compLpL
    (μ:=volume) (p:=2) Complex.conjLIE.isometry)

theorem supportedSample_time_bound {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (u : SchwartzMap (Space d) ℂ) (x y ξ : Space d) :
    ‖supportedSample K w (Lp.memLp w) (x,ξ)-supportedSample K w (Lp.memLp w) (y,ξ)‖≤
      2*‖w-u.toLp 2 volume‖+‖x-y‖*gradientL2 u := by
  rw [supportedSample_restrict,supportedSample_restrict,←map_sub]
  apply (norm_Lp_toLp_restrict_le K _).trans
  simp_rw [sampleLp,←sampleLp_eq]
  rw [←dist_eq_norm,conjLp_isometry.dist_eq,(modLp_isometry ξ).dist_eq,dist_eq_norm]
  exact shiftLp_approx_bound w u x y

theorem supportedSample_freq_bound {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    {R : ℝ} (hR : 0≤R) (hK : ∀ t∈K, ‖t‖≤R) (x ξ η : Space d) :
    ‖supportedSample K w (Lp.memLp w) (x,ξ)-supportedSample K w (Lp.memLp w) (x,η)‖≤
      ‖ξ-η‖*R*‖w‖ := by
  let μ := volume.restrict K
  let f := actualSampleFunction w (x,ξ)
  let g := actualSampleFunction w (x,η)
  let W (t : Space d) := w (t-x)
  let c := ‖ξ-η‖*R
  have hc : 0≤c := mul_nonneg (norm_nonneg _) hR
  have hw : MemLp W 2 volume := memLp_translated (Lp.memLp w) x
  have hf : MemLp f 2 μ := (sample_memLp (Lp.memLp w) (x,ξ)).restrict K
  have hg : MemLp g 2 μ := (sample_memLp (Lp.memLp w) (x,η)).restrict K
  have hKV : ∀ᵐ t ∂μ, ‖t‖≤R := by
    -- even if K is not Borel, containment in the measurable closed ball suffices
    rw [ae_iff]
    have he : {t : Space d | ¬‖t‖≤R}∩K=∅ := by ext t; simp only [mem_inter_iff,mem_setOf_eq,mem_empty_iff_false]; exact ⟨fun h=>h.1 (hK t h.2),False.elim⟩
    have hs : MeasurableSet {t : Space d | ¬‖t‖≤R} := (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [Measure.restrict_apply hs,he,measure_empty]
  have hpt : ∀ᵐ t ∂μ, ‖(f-g) t‖≤‖((c:ℂ) • W) t‖ := by
    filter_upwards [hKV] with t ht
    change ‖star (W t*angularModulation ξ t)-star (W t*angularModulation η t)‖≤‖(c:ℂ)*W t‖
    rw [←star_sub,norm_star,←mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    calc
      _ ≤ ‖W t‖*(‖ξ-η‖*‖t‖) := mul_le_mul_of_nonneg_left (angularModulation_lipschitz ξ η t) (norm_nonneg _)
      _ ≤ _ := by dsimp [c]; nlinarith [norm_nonneg (W t),norm_nonneg (ξ-η),mul_nonneg (norm_nonneg (W t)) (norm_nonneg (ξ-η))]
  have hnorm := eLpNorm_mono_ae (p:=2) (hf.sub hg).aestronglyMeasurable hpt
  have hnorm' : eLpNorm (f-g) 2 μ≤ENNReal.ofReal c*eL2 W volume := by
    rw [eLpNorm_const_smul,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at hnorm
    exact hnorm.trans (mul_le_mul_right (eLpNorm_mono_measure W Measure.restrict_le_self) _)
  have he : ‖supportedSample K w (Lp.memLp w) (x,ξ)-supportedSample K w (Lp.memLp w) (x,η)‖ =
      (eLpNorm (f-g) 2 μ).toReal := by
    change ‖hf.toLp f-hg.toLp g‖=_
    rw [←MemLp.toLp_sub hf hg,Lp.norm_toLp]
  rw [he]
  have hfin : ENNReal.ofReal c*eL2 W volume≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.eLpNorm_ne_top
  have h := ENNReal.toReal_mono hfin hnorm'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,eL2_shift (Lp.memLp w).aestronglyMeasurable] at h
  exact h

theorem actual_supported_sample_error {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d)
    (u : SchwartzMap (Space d) ℂ) {R : ℝ} (hR : 0≤R) (hK : ∀ t∈K,‖t‖≤R)
    (z z' : Space d×Space d) :
    ‖supportedSample K w (Lp.memLp w) z-supportedSample K w (Lp.memLp w) z'‖≤
      2*‖w-u.toLp 2 volume‖+‖z-z'‖*(gradientL2 u+R*‖w‖) := by
  let q := (z'.1,z.2)
  let S := supportedSample K w (Lp.memLp w)
  have ht : ‖S z-S q‖≤2*‖w-u.toLp 2 volume‖+‖z.1-z'.1‖*gradientL2 u :=
    supportedSample_time_bound K w u z.1 z'.1 z.2
  have hf : ‖S q-S z'‖≤‖z.2-z'.2‖*R*‖w‖ :=
    supportedSample_freq_bound K w hR hK z'.1 z.2 z'.2
  have h1 : ‖z.1-z'.1‖≤‖z-z'‖ := le_max_left _ _
  have h2 : ‖z.2-z'.2‖≤‖z-z'‖ := le_max_right _ _
  calc
    _ ≤ ‖S z-S q‖+‖S q-S z'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := (add_le_add ht hf).trans (by
      have ha := mul_le_mul_of_nonneg_right h1 (gradientL2_nonneg u)
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hR) (norm_nonneg w)
      linarith)

end R551
