module
public import R532.ActualCFJLZPositiveKernel

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

def l1Plane (z:Plane):ℝ:=|z 0|+|z 1|

theorem l1Plane_nonneg (z:Plane):0 ≤ l1Plane z:=add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem tubeKernel_positive_apply (v A:ℝ)(hA:0 < A)(x:Plane):
    tubeKernel positiveKernel v A hA x=(↑((A^3)⁻¹*(positiveKernel
      (upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne') x)).re):ℂ):=by
  rw [tubeKernel_apply]
  conv_lhs => rw [positiveKernel_real]
  push_cast
  ring

def tubeKernelReal (v A:ℝ)(hA:0 < A)(z:Plane):ℝ:=(tubeKernel positiveKernel v A hA z).re

theorem tubeKernelReal_apply (v A:ℝ)(hA:0 < A)(x:Plane):
    tubeKernelReal v A hA x=(A^3)⁻¹*(positiveKernel
      (upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne') x)).re:=by
  unfold tubeKernelReal
  rw [tubeKernel_positive_apply,Complex.ofReal_re]

theorem tubeKernelReal_nonneg (v A:ℝ)(hA:0 < A)(x:Plane):0 ≤ tubeKernelReal v A hA x:=by
  rw [tubeKernelReal_apply]
  exact mul_nonneg (by positivity) (positiveKernel_re_nonneg _)

theorem tubeKernelReal_integral (v A:ℝ)(hA:0 < A):
    (∫x,tubeKernelReal v A hA x)=1:=by
  have h:=tubeKernel_integral positiveKernel v A hA
  rw [positiveKernel_integral] at h
  have hh:=congrArg Complex.re h
  change (∫x,tubeKernel positiveKernel v A hA x).re=1 at hh
  have he:=integral_re (𝕜:=ℂ) (μ:=volume) (tubeKernel positiveKernel v A hA).integrable
  exact he.trans hh

theorem tubeKernelReal_integrable (v A:ℝ)(hA:0 < A):
    Integrable (tubeKernelReal v A hA) volume:=
  (tubeKernel positiveKernel v A hA).integrable.re

def actualCutoff (v A:ℝ)(hA:0 < A)(E:Set Plane)(x:Plane):ℂ:=
  indicatorConvolution (tubeKernel positiveKernel v A hA) E x

theorem actualCutoff_real (v A:ℝ)(hA:0 < A)(E:Set Plane)(x:Plane):
    actualCutoff v A hA E x=(↑(∫y in E,tubeKernelReal v A hA (x-y)):ℂ):=by
  unfold actualCutoff indicatorConvolution
  have h:=integral_complex_ofReal (μ:=volume.restrict E) (f:=fun y:Plane=>tubeKernelReal v A hA (x-y))
  rw [←h]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [tubeKernel_positive_apply,tubeKernelReal_apply]

theorem actualCutoff_norm (v A:ℝ)(hA:0 < A)(E:Set Plane)(x:Plane):
    ‖actualCutoff v A hA E x‖=∫y in E,tubeKernelReal v A hA (x-y):=by
  rw [actualCutoff_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (integral_nonneg (fun y=>tubeKernelReal_nonneg v A hA _))]

theorem actualCutoff_norm_le_one (v A:ℝ)(hA:0 < A)(E:Set Plane)(x:Plane):
    ‖actualCutoff v A hA E x‖ ≤ 1:=by
  rw [actualCutoff_norm]
  have hi:=((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable
    (tubeKernelReal_integrable v A hA)
  exact (setIntegral_le_integral hi (ae_of_all _ fun y=>tubeKernelReal_nonneg v A hA _)).trans_eq
    ((plane_integral_sub_left x (tubeKernelReal v A hA)).trans (tubeKernelReal_integral v A hA))

theorem actualCutoff_compl (v A:ℝ)(hA:0 < A){E:Set Plane}(hE:MeasurableSet E)(x:Plane):
    actualCutoff v A hA Eᶜ x=1-actualCutoff v A hA E x:=by
  unfold actualCutoff indicatorConvolution
  have hi:Integrable (fun y:Plane=>tubeKernel positiveKernel v A hA (x-y)) volume:=
    ((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable (tubeKernel positiveKernel v A hA).integrable
  rw [setIntegral_compl hE hi]
  rw [plane_integral_sub_left x (tubeKernel positiveKernel v A hA),tubeKernel_integral,positiveKernel_integral]

def positiveKernelMoment (k:ℕ):ℝ:=∫z,l1Plane z^k*(positiveKernel z).re

theorem positiveKernelMoment_integrable (k:ℕ):
    Integrable (fun z=>l1Plane z^k*(positiveKernel z).re) volume:=by
  have hi:Integrable (fun z:Plane=>(2:ℝ)^k*(‖z‖^k*‖positiveKernel z‖)) volume:=
    (positiveKernel.integrable_pow_mul volume k).const_mul _
  have hm:Continuous (fun z:Plane=>l1Plane z^k*(positiveKernel z).re):=by unfold l1Plane; fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  have h₀:|z 0| ≤ ‖z‖:=PiLp.norm_apply_le z 0
  have h₁:|z 1| ≤ ‖z‖:=PiLp.norm_apply_le z 1
  have h:l1Plane z ≤ 2*‖z‖:=by unfold l1Plane; linarith
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (l1Plane_nonneg _) _) (positiveKernel_re_nonneg _))]
  calc
    _ ≤ (2*‖z‖)^k*‖positiveKernel z‖:=mul_le_mul (pow_le_pow_left₀ (l1Plane_nonneg _) h _)
      (Complex.re_le_norm _) (positiveKernel_re_nonneg _) (by positivity)
    _ = _:=by rw [mul_pow,mul_assoc]

theorem positiveKernelMoment_nonneg (k:ℕ):0 ≤ positiveKernelMoment k:=
  integral_nonneg fun z=>mul_nonneg (pow_nonneg (l1Plane_nonneg _) _) (positiveKernel_re_nonneg _)

theorem tubeKernel_shearDistance (v A:ℝ)(hA:0 < A)(z:Plane):
    shearDistance v A z=A*l1Plane (upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne') z):=by
  have h:=localizationMap_distance v A 1 hA (by norm_num) z
  simpa [l1Plane,localizationMap] using h

/-- Actual χ tail, valid for every set of arbitrary measure; the
cutoff only samples points whose normalized anisotropic distance is
at least R. -/
theorem actualCutoff_shear_tail (v A:ℝ)(hA:0 < A){E:Set Plane}(hE:MeasurableSet E)(x:Plane)
    {R:ℝ}(hR:0 < R)(k:ℕ)(hfar:∀y∈E,A*R ≤ shearDistance v A (x-y)):
    ‖actualCutoff v A hA E x‖ ≤ positiveKernelMoment k/R^k:=by
  let D:=upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne')
  let G:=fun z:Plane=>(A^3)⁻¹*(l1Plane z^k*(positiveKernel z).re/R^k)
  have hG:Integrable G volume:=((positiveKernelMoment_integrable k).div_const _).const_mul _
  have hGd:Integrable (fun z:Plane=>G (D z)) volume:=by
    change Integrable (G ∘ D.toHomeomorph) volume
    apply D.toHomeomorph.measurableEmbedding.integrable_map_iff.mp
    change Integrable G (Measure.map D volume)
    rw [planeFactor_map]
    exact hG.smul_measure (by simp)
  have hGt:Integrable (fun y:Plane=>G (D (x-y))) volume:=
    ((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable hGd
  have hi:Integrable (fun y:Plane=>tubeKernelReal v A hA (x-y)) volume:=
    ((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable
      (tubeKernelReal_integrable v A hA)
  have hle(y:Plane)(hy:y∈E):tubeKernelReal v A hA (x-y) ≤ G (D (x-y)):=by
    have hh:=hfar y hy
    rw [tubeKernel_shearDistance v A hA] at hh
    have ht:R ≤ l1Plane (D (x-y)):=le_of_mul_le_mul_left hh hA
    have hp:=pow_le_pow_left₀ hR.le ht k
    unfold G
    rw [tubeKernelReal_apply]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (pow_pos hR k)]
    nlinarith [mul_le_mul_of_nonneg_right hp (positiveKernel_re_nonneg (D (x-y)))]
  rw [actualCutoff_norm]
  calc
    _ ≤ ∫y in E,G (D (x-y)):=setIntegral_mono_on hi.integrableOn hGt.integrableOn hE hle
    _ ≤ ∫y,G (D (x-y)):=setIntegral_le_integral hGt (ae_of_all _ fun y=>by
      unfold G; exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (pow_nonneg (l1Plane_nonneg _) _) (positiveKernel_re_nonneg _)) (by positivity)))
    _ = _:=by
      rw [plane_integral_sub_left x (fun z=>G (D z)),plane_integral_comp D G]
      unfold G positiveKernelMoment
      rw [integral_const_mul,integral_div,upperShear_planeFactor v A (A^2) hA (pow_pos hA _)]
      simp only [smul_eq_mul]
      field_simp [hA.ne']

end
end R532.Decoupling
