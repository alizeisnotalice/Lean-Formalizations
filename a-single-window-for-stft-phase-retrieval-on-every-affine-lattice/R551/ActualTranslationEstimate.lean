module
public import R551.ActualSchwartzGradient
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

theorem schwartz_translation_integral_sq {d : ℕ} (u : SchwartzMap (Space d) ℂ) (h : Space d) :
    (∫ t,‖u (t+h)-u t‖^2)≤‖h‖^2*(∫ t,gradientSq u t) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hν : ν univ=1 := by simp [ν,Real.volume_Ioc]
  haveI : IsFiniteMeasure ν := ⟨by rw [hν]; norm_num⟩
  let F (t : Space d) (r : ℝ) := gradientSq u (t+r • h)
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hcont : Continuous (Function.uncurry F) := by
      unfold F Function.uncurry
      exact (gradientSq_continuous u).comp (continuous_fst.add (continuous_snd.smul continuous_const))
    apply (integrable_prod_iff' hcont.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun r=>?_ ),?_⟩
    · exact (measurePreserving_add_right volume (r • h)).integrable_comp_of_integrable (gradientSq_integrable u)
    · have he : (fun r=>∫ t,‖F t r‖)=fun _ : ℝ=>∫ t,gradientSq u t := by
        funext r
        simp_rw [F,Real.norm_eq_abs,abs_of_nonneg (gradientSq_nonneg u _)]
        exact integral_add_right_eq_self _ _
      change Integrable (fun r=>∫ t,‖F t r‖) ν
      rw [he]
      exact integrable_const _
  have hswap : (∫ t,∫ r,F t r ∂ν)=∫ t,gradientSq u t := by
    rw [integral_integral_swap hF]
    have he (r : ℝ) : (∫ t,F t r)=∫ t,gradientSq u t := integral_add_right_eq_self (μ:=volume) (gradientSq u) (r • h)
    simp_rw [he]
    simp [hν,Measure.real]
  have hu := (u.memLp 2 (by norm_num))
  have hshift : MemLp (fun t=>u (t+h)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume h)
  have hdiff : MemLp (fun t=>u (t+h)-u t) 2 volume := hshift.sub hu
  rw [←hswap,←integral_const_mul]
  apply integral_mono_ae (hdiff.integrable_norm_pow (p:=2) (by norm_num))
    (hF.integral_prod_left.const_mul _) (ae_of_all _ (schwartz_translation_point_sq u · h))

theorem schwartz_translation_norm {d : ℕ} (u : SchwartzMap (Space d) ℂ) (h : Space d) :
    (eL2 (fun t=>u (t+h)-u t) volume).toReal ≤ ‖h‖*gradientL2 u := by
  have hu := u.memLp 2 (by norm_num)
  have hshift : MemLp (fun t=>u (t+h)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume h)
  have hm : MemLp (fun t=>u (t+h)-u t) 2 volume := hshift.sub hu
  change lpNorm (fun t=>u (t+h)-u t) 2 volume≤_
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  norm_num
  rw [←Real.sqrt_eq_rpow,gradientL2,←Real.sqrt_sq (norm_nonneg h),←Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (schwartz_translation_integral_sq u h)

theorem angularModulation_lipschitz {d : ℕ} (ξ η t : Space d) :
    ‖angularModulation ξ t-angularModulation η t‖≤‖ξ-η‖*‖t‖ := by
  have he : angularModulation ξ t-angularModulation η t =
      angularModulation η t*(angularModulation (ξ-η) t-1) := by
    unfold angularModulation
    rw [mul_sub,←Complex.exp_add,inner_sub_left]
    simp only [mul_one]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,angularModulation_norm,one_mul]
  calc
    _ ≤ ‖⟪ξ-η,t⟫‖ := by
      unfold angularModulation
      rw [show -(⟪ξ-η,t⟫:ℂ)*Complex.I=Complex.I*((-⟪ξ-η,t⟫:ℝ):ℂ) by push_cast; ring]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (norm_neg _)
    _ ≤ _ := norm_inner_le_norm _ _

theorem shiftLp_isometry {d : ℕ} (x : Space d) : Isometry (fun w : ComplexL2 d=>shiftLp w x) :=
  Lp.isometry_compMeasurePreserving (shiftMap_preserving x)

theorem shiftLp_schwartz_bound {d : ℕ} (u : SchwartzMap (Space d) ℂ) (x y : Space d) :
    ‖shiftLp (u.toLp 2 volume) x-shiftLp (u.toLp 2 volume) y‖≤‖x-y‖*gradientL2 u := by
  let v := u.toLp 2 volume
  have hu : (v:Space d→ℂ)=ᵐ[volume] u := u.coeFn_toLp (by norm_num) volume
  have h1 : (shiftLp v x:Space d→ℂ)=ᵐ[volume] fun t=>u (t-x) := by
    refine (shiftLp_coe v x).trans ?_
    simpa [shiftMap,Function.comp_def,sub_eq_add_neg] using
      (shiftMap_preserving x).quasiMeasurePreserving.ae_eq_comp hu
  have h2 : (shiftLp v y:Space d→ℂ)=ᵐ[volume] fun t=>u (t-y) := by
    refine (shiftLp_coe v y).trans ?_
    simpa [shiftMap,Function.comp_def,sub_eq_add_neg] using
      (shiftMap_preserving y).quasiMeasurePreserving.ae_eq_comp hu
  rw [Lp.norm_def,eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (h1.sub h2))]
  let H (t : Space d) := u (t+(y-x))-u t
  have hH : MemLp H 2 volume :=
    ((u.memLp 2 (by norm_num)).comp_measurePreserving (measurePreserving_add_right volume (y-x))).sub
      (u.memLp 2 (by norm_num))
  have he : (fun t=>u (t-x)-u (t-y))=fun t=>H (t-y) := by
    funext t
    dsimp [H]
    congr 2
    abel
  change (eLpNorm (fun t=>u (t-x)-u (t-y)) 2 volume).toReal≤_
  rw [he]
  change (eL2 (fun t=>H (t-y)) volume).toReal≤_
  rw [eL2_shift hH.aestronglyMeasurable,norm_sub_rev]
  exact schwartz_translation_norm u (y-x)

theorem shiftLp_approx_bound {d : ℕ} (w : ComplexL2 d) (u : SchwartzMap (Space d) ℂ)
    (x y : Space d) :
    ‖shiftLp w x-shiftLp w y‖≤2*‖w-u.toLp 2 volume‖+‖x-y‖*gradientL2 u := by
  let U := u.toLp 2 volume
  have h1 : ‖shiftLp w x-shiftLp U x‖=‖w-U‖ := by
    simpa [dist_eq_norm] using (shiftLp_isometry x).dist_eq w U
  have h2 : ‖shiftLp U y-shiftLp w y‖=‖w-U‖ := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using (shiftLp_isometry y).dist_eq w U
  calc
    _ ≤ ‖shiftLp w x-shiftLp U x‖+‖shiftLp U x-shiftLp U y‖+
          ‖shiftLp U y-shiftLp w y‖ := by
      have ht := norm_add_le (shiftLp w x-shiftLp U x + (shiftLp U x-shiftLp U y))
        (shiftLp U y-shiftLp w y)
      have he : shiftLp w x-shiftLp U x+(shiftLp U x-shiftLp U y)+(shiftLp U y-shiftLp w y)=
        shiftLp w x-shiftLp w y := by abel
      rw [he] at ht
      exact ht.trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by rw [h1,h2]; linarith [shiftLp_schwartz_bound u x y]

end R551
