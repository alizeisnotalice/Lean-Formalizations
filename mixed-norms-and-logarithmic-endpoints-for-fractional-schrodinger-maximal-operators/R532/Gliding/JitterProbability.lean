module
public import R532.Gliding.JitterMoments
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideJitterLaw:Measure ℝ:=(8:ℝ≥0∞) • volume.restrict glideJitterInterval

instance glideJitterLaw_probability:IsProbabilityMeasure glideJitterLaw:=by
  constructor
  rw [glideJitterLaw,Measure.smul_apply,Measure.restrict_apply_univ,glideJitterInterval,Real.volume_Icc]
  simp only [smul_eq_mul]
  norm_num [show (1/16:ℝ)-(-1/16)=1/8 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<8)]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem glideJitterLaw_integral (f:ℝ→ℂ):
    (∫z,f z∂glideJitterLaw)=glideJitterAverage f:=by
  unfold glideJitterLaw glideJitterAverage glideJitterInterval
  rw [integral_smul_measure,← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1/16:ℝ)≤1/16)]
  norm_num [Complex.real_smul]

theorem glideJitterPhase_measurable (β y:ℝ)(l:ℤ):Measurable (glideJitterPhase β y l):=by
  unfold glideJitterPhase
  apply measurable_of_continuousOn_compl_singleton (y-(l:ℝ))
  apply (by fun_prop : Continuous (fun z:ℝ=>|y-(l:ℝ)-z|)).continuousOn.rpow_const
  intro z hz
  left
  have h:z≠y-(l:ℝ):=hz
  exact abs_ne_zero.mpr (sub_ne_zero.mpr h.symm)

def glideJitterRealTest (β y:ℝ)(l:ℤ)(U z:ℝ):ℝ:=
  glideRecurrenceTest (U*glideJitterPhase β y l z)

theorem glideJitterRealTest_measurable (β y:ℝ)(l:ℤ)(U:ℝ):
    Measurable (glideJitterRealTest β y l U):=
  glideRecurrenceTest_smooth.continuous.measurable.comp (measurable_const.mul (glideJitterPhase_measurable β y l))

theorem glideJitterRealTest_bounds (β y:ℝ)(l:ℤ)(U z:ℝ):
    0≤glideJitterRealTest β y l U z ∧ glideJitterRealTest β y l U z≤1:=
  glideRecurrenceTest_bounds _

theorem glideJitterRealTest_mean {β y U G:ℝ}(hβ:0<β)(hG:0<G)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4)){m:ℕ}(hm:0<m)(l:ℤ)(hl:|l|≤m)
    (hGap:∀k∈glideTimeFreqs m,k≠0→G≤ |(k:ℝ)*U|):
    |(∫z,glideJitterRealTest β y l U z∂glideJitterLaw)-glideRecurrenceMean|≤
      glideTestCoeffTotal/(m:ℝ)^4+glideTestCoeffTotal*glideOscError β G m:=by
  have H:=glideJitterTest_mean hβ hG hy hm l hl hGap
  rw [← glideJitterLaw_integral] at H
  change ‖(∫z,(glideJitterRealTest β y l U z:ℂ)∂glideJitterLaw)-(glideRecurrenceMean:ℂ)‖≤_ at H
  rw [integral_complex_ofReal (f:=glideJitterRealTest β y l U),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  exact H

theorem glideJitterRealTest_pair_mean {β y U V G:ℝ}(hβ:0<β)(hG:0<G)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4)){m:ℕ}(hm:0<m)(l:ℤ)(hl:|l|≤m)
    (hGap:∀k∈glideTimeFreqs m,∀j∈glideTimeFreqs m,(k,j)≠(0,0)→G≤ |(k:ℝ)*U+(j:ℝ)*V|):
    |(∫z,glideJitterRealTest β y l U z*glideJitterRealTest β y l V z∂glideJitterLaw)-glideRecurrenceMean^2|≤
      (1+glideTestCoeffTotal)*(glideTestCoeffTotal/(m:ℝ)^4)+glideTestCoeffTotal^2*glideOscError β G m:=by
  have H:=glideJitterTest_pair_mean hβ hG hy hm l hl hGap
  rw [← glideJitterLaw_integral] at H
  change ‖(∫z,(glideJitterRealTest β y l U z:ℂ)*(glideJitterRealTest β y l V z:ℂ)∂glideJitterLaw)-(glideRecurrenceMean:ℂ)^2‖≤_ at H
  simp only [← Complex.ofReal_mul,← Complex.ofReal_pow] at H
  rw [integral_complex_ofReal (f:=fun z=>glideJitterRealTest β y l U z*glideJitterRealTest β y l V z),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  exact H

def glideJitterProductLaw (ι:Type*)[Fintype ι]:Measure (ι→ℝ):=Measure.pi (fun _=>glideJitterLaw)

instance glideJitterProductLaw_probability (ι:Type*)[Fintype ι]:IsProbabilityMeasure (glideJitterProductLaw ι):=by unfold glideJitterProductLaw;infer_instance

theorem glideJitterProduct_integral (ι:Type*)[Fintype ι](f:ι→ℝ→ℝ):
    (∫z,∏i,f i (z i)∂glideJitterProductLaw ι)=∏i,∫x,f i x∂glideJitterLaw:=by
  unfold glideJitterProductLaw
  exact integral_fintype_prod_eq_prod f

theorem glideJitterProduct_ae (ι:Type*)[Fintype ι]:
    ∀ᵐ z∂glideJitterProductLaw ι,∀i,z i∈glideJitterInterval:=by
  rw [ae_all_iff]
  intro i
  have h:∀ᵐ z∂glideJitterLaw,z∈glideJitterInterval:=by
    unfold glideJitterLaw
    have H:∀ᵐ z∂(volume:Measure ℝ).restrict glideJitterInterval,z∈glideJitterInterval:=ae_restrict_mem measurableSet_Icc
    exact H.filter_mono ((Measure.smul_absolutelyContinuous (μ:=(volume:Measure ℝ).restrict glideJitterInterval) (c:=(8:ℝ≥0∞))).ae_le)
  have hMP:=measurePreserving_eval (fun _ : ι=>glideJitterLaw) i
  exact hMP.quasiMeasurePreserving.ae h

/-- All moments below are integrals under true finite product probability,
not assumptions of independence or a surrogate distribution. -/
def glideJitterRandomTest {ι:Type*}[Fintype ι](β y:ℝ)(l:ι→ℤ)(U:ℝ)(z:ι→ℝ):ℝ:=
  ∏i,glideJitterRealTest β y (l i) U (z i)

theorem glideJitterRandomTest_measurable {ι:Type*}[Fintype ι](β y:ℝ)(l:ι→ℤ)(U:ℝ):
    Measurable (glideJitterRandomTest β y l U):=
  Finset.measurable_fun_prod _ (fun i _=>(glideJitterRealTest_measurable β y (l i) U).comp (measurable_pi_apply i))

theorem glideJitterRandomTest_bounds {ι:Type*}[Fintype ι](β y:ℝ)(l:ι→ℤ)(U:ℝ)(z:ι→ℝ):
    0≤glideJitterRandomTest β y l U z ∧ glideJitterRandomTest β y l U z≤1:=by
  unfold glideJitterRandomTest
  exact ⟨Finset.prod_nonneg (fun i _=>(glideJitterRealTest_bounds β y (l i) U (z i)).1),
    Finset.prod_le_one₀ (fun i _=>(glideJitterRealTest_bounds β y (l i) U (z i)).1) (fun i _=>(glideJitterRealTest_bounds β y (l i) U (z i)).2)⟩

theorem glideJitterRandomTest_mean {ι:Type*}[Fintype ι](β y:ℝ)(l:ι→ℤ)(U:ℝ):
    (∫z,glideJitterRandomTest β y l U z∂glideJitterProductLaw ι)=
      ∏i,∫x,glideJitterRealTest β y (l i) U x∂glideJitterLaw:=
  glideJitterProduct_integral ι (fun i=>glideJitterRealTest β y (l i) U)

theorem glideJitterRandomTest_pair_mean {ι:Type*}[Fintype ι](β y:ℝ)(l:ι→ℤ)(U V:ℝ):
    (∫z,glideJitterRandomTest β y l U z*glideJitterRandomTest β y l V z∂glideJitterProductLaw ι)=
      ∏i,∫x,glideJitterRealTest β y (l i) U x*glideJitterRealTest β y (l i) V x∂glideJitterLaw:=by
  simp_rw [glideJitterRandomTest,← Finset.prod_mul_distrib]
  exact glideJitterProduct_integral ι (fun i x=>glideJitterRealTest β y (l i) U x*glideJitterRealTest β y (l i) V x)

end
end R532
