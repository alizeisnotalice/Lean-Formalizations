module

public import R450.GaussianUpper
public import R356.ActualGammaAsymptotic

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory R248.Actual R356.Actual R369.Actual Finset Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

-- Exact previously checked R369 Gaussian radial second-moment and gamma-limit
-- proof bodies, retained without the unrelated sphere-law dependencies.
lemma gaussExpectedNorm_second (d:ℕ):
    (∫ x:Space d,‖x‖^2 ∂gaussCoeff d)=(d:ℝ):=by
  have hE (x:Space d):‖x‖^2=∑ i:Fin d,(x i)^2:=by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [Real.norm_eq_abs,sq_abs]
  simp_rw [hE]
  have hI (i:Fin d):Integrable (fun x:Space d=>(x i)^2) (gaussCoeff d):=
    (gaussCoeff_coordinate d i).integrable_comp (sphereNormal_integrable_pow 2).aestronglyMeasurable |>.mpr (sphereNormal_integrable_pow 2)
  rw [integral_finsetSum _ (fun i _=>hI i)]
  have hE (i:Fin d):(∫ x:Space d,(x i)^2 ∂gaussCoeff d)=1:=by
    calc _=∫ x:ℝ,x^2 ∂Measure.map (fun x:Space d=>x i) (gaussCoeff d):=
          (integral_map (gaussCoeff_coordinate d i).measurable.aemeasurable ((continuous_id.pow 2).aestronglyMeasurable)).symm
      _=_:=by rw [(gaussCoeff_coordinate d i).map_eq,sphereNormal_second]
  simp_rw [hE,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem gaussExpectedNorm_le_sqrt (d:ℕ):gaussExpectedNorm d≤Real.sqrt (d:ℝ):=by
  letI:=gaussCoeff_probability d
  let A:=gaussExpectedNorm d
  have hA:0≤A:=integral_nonneg (fun x=>norm_nonneg _)
  have H:=integral_nonneg (μ:=gaussCoeff d) (fun x:Space d=>sq_nonneg (‖x‖-A))
  have he:(fun x:Space d=>(‖x‖-A)^2)=fun x=>‖x‖^2-2*A*‖x‖+A^2:=by funext x;ring
  rw [he] at H
  let f1:=fun x:Space d=>‖x‖^2
  let f2:=fun x:Space d=>2*A*‖x‖
  change 0≤∫ x,(f1-f2) x+A^2 ∂gaussCoeff d at H
  rw [integral_add ((gaussCoeff_norm_sq_integrable d).sub ((gaussCoeff_norm_integrable d).const_mul _)) (integrable_const _)] at H
  change 0≤(∫ x,f1 x-f2 x ∂gaussCoeff d)+(∫ _:Space d,A^2 ∂gaussCoeff d) at H
  unfold f1 f2 at H
  rw [
    integral_sub (gaussCoeff_norm_sq_integrable d) ((gaussCoeff_norm_integrable d).const_mul _),integral_const_mul,integral_const,gaussExpectedNorm_second] at H
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at H
  change 0≤(d:ℝ)-2*A*A+A^2 at H
  apply (sq_le_sq₀ hA (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith


lemma gaussNorm_ratio_tendsto:
    Tendsto (fun d:ℕ=>gaussExpectedNorm d/Real.sqrt (d:ℝ)) atTop (𝓝 1):=by
  have hD:Tendsto (fun d:ℕ=>(d:ℝ)/2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  apply ((R356.gammaRatio_tendsto 1).comp hD).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd0:0<d:=by omega
  change R356.gammaRatio 1 ((d:ℝ)/2)=gaussExpectedNorm d/Real.sqrt (d:ℝ)
  unfold R356.gammaRatio
  rw [gaussExpectedNorm_gamma hd0,Nat.cast_one,←Real.sqrt_eq_rpow,Real.sqrt_div (by positivity:(0:ℝ)≤d)]
  have he:(d:ℝ)/2+1/2=((d:ℝ)+1)/2:=by ring
  rw [he]
  field_simp [(Real.sqrt_pos.mpr (by positivity:0<(d:ℝ))).ne',(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne',
    (Real.Gamma_pos_of_pos (by positivity:0<(d:ℝ)/2)).ne'] <;> ring


lemma radialRatio_le_one (𝕜:Type*)[RCLike 𝕜]{d:ℕ}(hd:0<d):radialRatio 𝕜 d≤1:=by
  have hD:0<Module.finrank ℝ 𝕜:=Module.finrank_pos
  have hD':0<(Module.finrank ℝ 𝕜:ℝ):=by exact_mod_cast hD
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  unfold radialRatio
  rw [gammaMean_radial,gaussianScale]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hd')).mpr
  rw [one_mul]
  have h:=gaussExpectedNorm_le_sqrt (Module.finrank ℝ 𝕜*d)
  rw [Nat.cast_mul,Real.sqrt_mul hD'.le] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
    (by field_simp [(Real.sqrt_pos.mpr hD').ne'])

lemma radialRatio_limit (𝕜:Type*)[RCLike 𝕜]:
    Tendsto (radialRatio 𝕜) atTop (𝓝 1):=by
  have hD:0<Module.finrank ℝ 𝕜:=Module.finrank_pos
  have hT:Tendsto (fun n:ℕ=>Module.finrank ℝ 𝕜*n) atTop atTop:=
    tendsto_atTop_mono (fun n=>by change n≤Module.finrank ℝ 𝕜*n;exact Nat.le_mul_of_pos_left n hD) tendsto_id
  apply (gaussNorm_ratio_tendsto.comp hT).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  have hD':0<(Module.finrank ℝ 𝕜:ℝ):=by exact_mod_cast hD
  change gaussExpectedNorm (Module.finrank ℝ 𝕜*d)/√((Module.finrank ℝ 𝕜*d:ℕ):ℝ)=radialRatio 𝕜 d
  unfold radialRatio
  rw [gammaMean_radial,gaussianScale,Nat.cast_mul,Real.sqrt_mul hD'.le]
  field_simp [(Real.sqrt_pos.mpr hD').ne',(Real.sqrt_pos.mpr hd').ne']

theorem uniform_finite_upper {𝕜:Type*}[RCLike 𝕜]{d e r:ℕ}[NeZero d][NeZero e][NeZero r]
    {ι:Type*}[Fintype ι](T:ι→Matrix (Fin e) (Fin d) 𝕜)(hR:∀i,(T i).rank≤r):
    cbNorm T≤ENNReal.ofReal (uniformConst 𝕜 r*(phaseNorm T).toReal):=by
  apply (finite_sharp_upper T hR).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  have hD:=radialRatio_le_one 𝕜 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hE:=radialRatio_le_one 𝕜 (Nat.pos_of_ne_zero (NeZero.ne e))
  have hD0:0≤radialRatio 𝕜 d:=div_nonneg (gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne d))).le (Real.sqrt_nonneg _)
  have hE0:0≤radialRatio 𝕜 e:=div_nonneg (gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne e))).le (Real.sqrt_nonneg _)
  have hpos:0<gammaMean 𝕜 1*gammaMean 𝕜 r:=mul_pos (gammaMean_pos 𝕜 (by norm_num)) (gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r)))
  unfold sharpConst uniformConst
  apply div_le_div_of_nonneg_right _ hpos.le
  calc
    _≤(r:ℝ)*1*1:=mul_le_mul (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)) hE hE0 (by positivity)
    _=_:=by ring

lemma gammaMean_real {d:ℕ}(hd:0<d):
    gammaMean ℝ d=Real.sqrt 2*Real.Gamma (((d:ℝ)+1)/2)/Real.Gamma ((d:ℝ)/2):=by
  rw [gammaMean_radial,gaussianScale,Module.finrank_self,one_mul]
  simp [gaussExpectedNorm_gamma hd]

lemma gammaMean_complex {d:ℕ}(hd:0<d):
    gammaMean ℂ d=Real.Gamma ((d:ℝ)+1/2)/Real.Gamma (d:ℝ):=by
  rw [gammaMean_radial,gaussianScale,Complex.finrank_real_complex,gaussExpectedNorm_gamma (by omega:0<2*d)]
  push_cast
  rw [show (2*(d:ℝ)+1)/2=(d:ℝ)+1/2 by ring,show 2*(d:ℝ)/2=(d:ℝ) by ring]
  field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']

lemma gammaMean_real_one:gammaMean ℝ 1=Real.sqrt (2/Real.pi):=by
  rw [gammaMean_real (by norm_num:0<1)]
  norm_num [Real.Gamma_one,Real.Gamma_one_half_eq,Real.sqrt_div (by norm_num:0≤(2:ℝ))]

lemma gammaMean_complex_one:gammaMean ℂ 1=Real.sqrt Real.pi/2:=by
  rw [gammaMean_complex (by norm_num:0<1)]
  rw [Nat.cast_one,show (1:ℝ)+1/2=1/2+1 by ring,Real.Gamma_add_one (by norm_num:(1/2:ℝ)≠0),
    Real.Gamma_one,div_one,Real.Gamma_one_half_eq]
  ring

lemma uniformConst_complex {r:ℕ}(hr:0<r):
    uniformConst ℂ r=2*r*Real.Gamma r/(Real.sqrt Real.pi*Real.Gamma ((r:ℝ)+1/2)):=by
  unfold uniformConst
  rw [gammaMean_complex_one,gammaMean_complex hr]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',(Real.Gamma_pos_of_pos (by positivity:0<(r:ℝ))).ne',
    (Real.Gamma_pos_of_pos (by positivity:0<(r:ℝ)+1/2)).ne']

lemma uniformConst_real {r:ℕ}(hr:0<r):
    uniformConst ℝ r=Real.sqrt Real.pi*r*Real.Gamma ((r:ℝ)/2)/(2*Real.Gamma (((r:ℝ)+1)/2)):=by
  unfold uniformConst
  rw [gammaMean_real_one,gammaMean_real hr,Real.sqrt_div (by norm_num:0≤(2:ℝ))]
  have h:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne',
    (Real.Gamma_pos_of_pos (by positivity:0<(r:ℝ)/2)).ne',(Real.Gamma_pos_of_pos (by positivity:0<((r:ℝ)+1)/2)).ne']
  nlinarith

end
end R450
