module
public import R551.ActualGramSemicontinuity
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff

def gradientSq {d : ℕ} (u : SchwartzMap (Space d) ℂ) (t : Space d) : ℝ :=
  ∑ i, ‖fderiv ℝ u t (stdOrthonormalBasis ℝ (Space d) i)‖^2

def gradientL2 {d : ℕ} (u : SchwartzMap (Space d) ℂ) : ℝ :=
  Real.sqrt (∫ t,gradientSq u t)

theorem gradientSq_nonneg {d : ℕ} (u : SchwartzMap (Space d) ℂ) (t : Space d) :
    0≤gradientSq u t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gradientSq_continuous {d : ℕ} (u : SchwartzMap (Space d) ℂ) : Continuous (gradientSq u) := by
  unfold gradientSq
  apply continuous_finsetSum
  intro i hi
  have h := (u.smooth 1).continuous_fderiv (by norm_num)
  exact (h.clm_apply continuous_const).norm.pow 2

theorem gradient_direction_bound {d : ℕ} (u : SchwartzMap (Space d) ℂ) (t h : Space d) :
    ‖fderiv ℝ u t h‖≤‖h‖*Real.sqrt (gradientSq u t) := by
  let e := stdOrthonormalBasis ℝ (Space d)
  let D := fderiv ℝ u t
  have he : D h=∑ i, e.repr h i • D (e i) := by
    calc D h = D (∑ i, e.repr h i • e i) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum,map_smul]
  have hn : ∑ i, ‖e.repr h i‖^2=‖h‖^2 := by
    rw [←e.repr.norm_map h,PiLp.norm_sq_eq_of_L2]
  change ‖D h‖≤_
  rw [he]
  calc
    _ ≤ ∑ i, ‖e.repr h i • D (e i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖e.repr h i‖*‖D (e i)‖ := by simp [norm_smul]
    _ ≤ Real.sqrt (∑ i,‖e.repr h i‖^2)*Real.sqrt (∑ i,‖D (e i)‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [hn,Real.sqrt_sq (norm_nonneg _)]; rfl

theorem gradientSq_integrable {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    Integrable (gradientSq u) := by
  let M := SchwartzMap.seminorm ℝ 0 1 u
  have hi := u.integrable_pow_mul_iteratedFDeriv volume 0 1
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_one] at hi
  have hbound (t : Space d) : ‖fderiv ℝ u t‖≤M := by
    have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u 1 t
    simpa [M,norm_iteratedFDeriv_one] using h
  apply Integrable.mono' (hi.const_mul ((Module.finrank ℝ (Space d):ℝ)*M)) (gradientSq_continuous u).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (gradientSq_nonneg u t)]
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ (Space d)), ‖fderiv ℝ u t‖ * M := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (fderiv ℝ u t).le_opNorm (stdOrthonormalBasis ℝ (Space d) i)
      rw [(stdOrthonormalBasis ℝ (Space d)).orthonormal.norm_eq_one i,mul_one] at h
      rw [pow_two]
      exact mul_le_mul h (h.trans (hbound t)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem gradientL2_nonneg {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    0≤gradientL2 u := Real.sqrt_nonneg _

theorem gradientL2_sq {d : ℕ} (u : SchwartzMap (Space d) ℂ) :
    gradientL2 u ^ 2=∫ t,gradientSq u t := Real.sq_sqrt (integral_nonneg (gradientSq_nonneg u))

theorem schwartz_line_integral {d : ℕ} (u : SchwartzMap (Space d) ℂ) (t h : Space d) :
    u (t+h)-u t=∫ r in (0:ℝ)..1, fderiv ℝ u (t+r • h) h := by
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ=>u (t+r • h)) (fderiv ℝ u (t+r • h) h) r := by
    have hF := ((u.smooth ⊤).differentiable (by simp) (t+r • h)).hasFDerivAt
    have hline := (hasDerivAt_const r t).add ((hasDerivAt_id r).smul_const h)
    simpa [Function.comp_def,Pi.add_apply] using HasFDerivAt.comp_hasDerivAt r hF hline
  have hc : Continuous (fun r : ℝ=>fderiv ℝ u (t+r • h) h) := by
    have h := (u.smooth 1).continuous_fderiv (by norm_num)
    exact (h.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have he := intervalIntegral.integral_deriv_eq_sub' (a:=0) (b:=1) (fun r : ℝ=>u (t+r • h))
    (funext fun r=>(hd r).deriv) (fun r _=>(hd r).differentiableAt) hc.continuousOn
  simpa [zero_smul,one_smul] using he.symm

theorem schwartz_translation_point_sq {d : ℕ} (u : SchwartzMap (Space d) ℂ) (t h : Space d) :
    ‖u (t+h)-u t‖^2≤‖h‖^2*∫ r in Ioc (0:ℝ) 1, gradientSq u (t+r • h) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (r : ℝ) := fderiv ℝ u (t+r • h) h
  have hF : Continuous F := by
    have hd := (u.smooth 1).continuous_fderiv (by norm_num)
    exact (hd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hμ : μ univ=1 := by simp [μ,Real.volume_Ioc]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ]; norm_num⟩
  have hf : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    exact (hF.norm.pow 2).integrableOn_Ioc
  have hg : MemLp (fun _ : ℝ => (1:ℂ)) 2 μ := memLp_const _
  rw [schwartz_line_integral,intervalIntegral.integral_of_le (by norm_num)]
  have hCS := eL2_norm_integral_mul hf hg
  simp only [mul_one] at hCS
  have he : (eL2 (fun _ : ℝ=>(1:ℂ)) μ).toReal=1 := by
    unfold eL2
    rw [eLpNorm_const _ (by norm_num) (by intro hz; rw [hz] at hμ; simp at hμ)]
    simp [hμ]
  rw [he,mul_one] at hCS
  have hs : ‖∫ r,F r ∂μ‖^2≤ ((eL2 F μ).toReal)^2 := by gcongr
  have hnorm : ((eL2 F μ).toReal)^2=∫ r,‖F r‖^2 ∂μ := by
    change (lpNorm F 2 μ)^2=_
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
    norm_num
    rw [←Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
  rw [hnorm] at hs
  apply hs.trans
  have hG : Continuous (fun r : ℝ=>gradientSq u (t+r • h)) :=
    (gradientSq_continuous u).comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [←integral_const_mul]
  apply integral_mono_ae (by exact hF.norm.pow 2 |>.integrableOn_Ioc)
    ((hG.const_mul _).integrableOn_Ioc) (ae_of_all _ (fun r=>?_))
  calc
    _ ≤ (‖h‖*Real.sqrt (gradientSq u (t+r • h)))^2 := by
      gcongr
      exact gradient_direction_bound u _ _
    _ = _ := by rw [mul_pow,Real.sq_sqrt (gradientSq_nonneg u _)]

end R551
