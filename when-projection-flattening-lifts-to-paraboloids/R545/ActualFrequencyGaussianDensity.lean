module
public import R543.ActualGaussianFrequency
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric ProbabilityTheory R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def standardGaussianConstant (d:ℕ):ℝ:=(Real.sqrt (2*Real.pi))⁻¹^d
def standardGaussianDensity {d:ℕ}(x:EVec d):ℝ:=
  standardGaussianConstant d*Real.exp (-‖x‖^2/2)

theorem standardGaussianConstant_pos (d:ℕ):0 < standardGaussianConstant d:=by
  unfold standardGaussianConstant;positivity

theorem standardGaussianDensity_nonneg {d:ℕ}(x:EVec d):0 ≤ standardGaussianDensity x:=
  mul_nonneg (standardGaussianConstant_pos d).le (Real.exp_nonneg _)

theorem coordinate_stdGaussian_exact {d:ℕ}(x:CVec d):
    coordGaussianPDF d x=standardGaussianDensity (WithLp.toLp 2 x):=by
  unfold coordGaussianPDF standardGaussianDensity standardGaussianConstant gaussianPDFReal
  simp only[NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Fintype.card_fin,←Real.exp_sum]
  rw[EuclideanSpace.real_norm_sq_eq,show -(∑i:Fin d,(x i)^2)/2=∑i:Fin d,-(x i)^2/(2:ℝ) by
    rw[←Finset.sum_neg_distrib,Finset.sum_div]]
  rw[Finset.card_univ,Fintype.card_fin]

/-- Literal standard Gaussian density and physical Euclidean Lebesgue
integration, obtained from its already verified product coordinate law. -/
theorem actual_stdGaussian_lintegral {d:ℕ}(f:EVec d → ℝ≥0∞)(hf:Measurable f):
    (∫⁻x,f x∂stdGaussian (EVec d))=
      ∫⁻x,ENNReal.ofReal (standardGaussianDensity x)*f x:=by
  let e:CVec d → EVec d:=WithLp.toLp 2
  have he:=PiLp.volume_preserving_toLp (Fin d)
  rw[←ProbabilityTheory.map_pi_eq_stdGaussian (ι:=Fin d),
    lintegral_map hf he.measurable,coordGaussian_density]
  have hg:Measurable (fun x:CVec d=>ENNReal.ofReal (coordGaussianPDF d x)):=by
    rw[show (fun x:CVec d=>ENNReal.ofReal (coordGaussianPDF d x))=
      (fun x=>ENNReal.ofReal (standardGaussianDensity (e x))) from funext fun x=>congrArg ENNReal.ofReal (coordinate_stdGaussian_exact x)]
    exact ((by unfold standardGaussianDensity;fun_prop:Continuous (standardGaussianDensity (d:=d)))).measurable.ennreal_ofReal.comp he.measurable
  rw[lintegral_withDensity_eq_lintegral_mul _ hg (g:=fun x:CVec d=>f (WithLp.toLp 2 x)) (hf.comp he.measurable)]
  let F:=fun x:EVec d=>ENNReal.ofReal (standardGaussianDensity x)*f x
  have hF:Measurable F:=((by unfold standardGaussianDensity;fun_prop:Continuous (standardGaussianDensity (d:=d)))).measurable.ennreal_ofReal.mul hf
  rw[←he.lintegral_comp hF]
  apply lintegral_congr
  intro x
  simp only[Pi.mul_apply]
  rw[coordinate_stdGaussian_exact]

def scaledGaussianDensity {d:ℕ}(R:ℝ)(x:EVec d):ℝ:=
  (R^d)⁻¹*standardGaussianConstant d*Real.exp (-‖x‖^2/(2*R^2))

theorem scaledGaussianDensity_nonneg {d:ℕ}{R:ℝ}(hR:0 < R)(x:EVec d):0 ≤ scaledGaussianDensity R x:=by
  unfold scaledGaussianDensity;have h:=standardGaussianConstant_pos d;positivity

theorem actual_frequencyGaussian_lintegral {d:ℕ}{R:ℝ}(hR:0 < R)(f:EVec d → ℝ≥0∞)(hf:Measurable f):
    (∫⁻x,f x∂frequencyGaussian d R)=∫⁻x,ENNReal.ofReal (scaledGaussianDensity R x)*f x:=by
  let T:EVec d → EVec d:=fun x=>R•x
  have hT:Measurable T:=by unfold T;fun_prop
  rw[frequencyGaussian,lintegral_map hf (by fun_prop),
    actual_stdGaussian_lintegral (fun x=>f (R•x)) (hf.comp hT)]
  let F:=fun x:EVec d=>ENNReal.ofReal (standardGaussianDensity (R⁻¹•x))*f x
  have hF:Measurable F:=by dsimp[F];exact
    ((by unfold standardGaussianDensity;fun_prop:Continuous (fun x:EVec d=>standardGaussianDensity (R⁻¹•x)))).measurable.ennreal_ofReal.mul hf
  have hMap:(volume:Measure (EVec d)).map T=ENNReal.ofReal ((R^d)⁻¹)•volume:=by
    simpa [T,finrank_euclideanSpace_fin,abs_of_nonneg (show 0≤(R^d)⁻¹ by positivity)] using
      Measure.map_addHaar_smul (volume:Measure (EVec d)) hR.ne'
  have hComp:(fun x:EVec d=>ENNReal.ofReal (standardGaussianDensity x)*f (R•x))=F ∘ T:=by
    funext x
    simp [F,T,smul_smul,hR.ne']
  rw[hComp,lintegral_comp hF hT,hMap,lintegral_smul_measure,smul_eq_mul,
    ←lintegral_const_mul'' _ hF.aemeasurable]
  apply lintegral_congr
  intro x
  dsimp[F]
  rw[←mul_assoc,←ENNReal.ofReal_mul (by positivity),standardGaussianDensity,scaledGaussianDensity]
  congr 1
  rw[norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),mul_pow,inv_pow]
  congr 1 <;> field_simp [hR.ne'] <;> ring

end
end R545.Actual
