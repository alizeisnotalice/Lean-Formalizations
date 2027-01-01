module
public import R587.ActualCornerWaveVarianceIntegral
@[expose] public section
noncomputable section
namespace R587
open Set Complex MeasureTheory

theorem cornerWaveRawCoeff_linear_summable {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    Summable (fun m:ℕ=>((m:ℝ)+1)*‖cornerWaveRawCoeff δ α β m‖):=by
  apply (summable_nat_add_iff 1).mp
  have H:=((summable_nat_add_iff 1).mpr (cornerWaveCoeff_linear_summable hδ hδ1 α β)).mul_left 2
  convert H using 1
  funext m
  rw [cornerWaveRawCoeff,norm_mul,Complex.norm_ofNat]
  ring

theorem cornerWaveNormalizedCoeff_linear_summable {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    Summable (fun m:ℕ=>((m:ℝ)+1)*‖cornerWaveNormalizedCoeff δ α β m‖):=by
  have H:=(cornerWaveRawCoeff_linear_summable hδ hδ1 α β).mul_left ((Real.sqrt (cornerWaveNormSq δ α β))⁻¹)
  convert H using 1
  funext m
  rw [cornerWaveNormalizedCoeff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(Real.sqrt (cornerWaveNormSq δ α β))⁻¹)]
  ring

theorem cornerWaveNormalizedSeries_summable {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)
    (α β t:ℝ){x:ℝ}(hx:x∈Icc (-1:ℝ) 1):
    Summable (fun m:ℕ=>cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval x:ℝ):ℂ)):=by
  apply Summable.of_norm_bounded ((cornerWaveNormalizedCoeff_linear_summable hδ hδ1 α β).mul_left 2)
  intro m
  rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (cornerP_uniform hσ hσ1 m hx) (norm_nonneg _)).trans_eq (by ring)

theorem cornerWaveVScalar_series {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)
    (α β t:ℝ){x:ℝ}(hx:x∈Icc (-1:ℝ) 1):
    cornerWaveVScalar σ δ α β t x=∑'m:ℕ,cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval x:ℝ):ℂ):=by
  let f:=fun m:ℕ=>cornerWaveCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval x:ℝ):ℂ)
  let v:=fun m:ℕ=>cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval x:ℝ):ℂ)
  let b:ℝ:=(Real.sqrt (cornerWaveNormSq δ α β))⁻¹
  have hf:=cornerWaveP_summable hδ hδ1 hσ hσ1 α β t hx
  change Summable f at hf
  have hv:=cornerWaveNormalizedSeries_summable hσ hσ1 hδ hδ1 α β t hx
  change Summable v at hv
  have hzero:v 0=b•(1+2*f 0):=by
    simp [v,f,b,cornerWaveNormalizedCoeff,cornerWaveRawCoeff,cornerScalarPoly] <;> ring
  have hsucc:∀m:ℕ,v (m+1)=b•(2*f (m+1)):=by
    intro m
    simp only [v,f,b,cornerWaveNormalizedCoeff,cornerWaveRawCoeff]
    rw [Algebra.smul_def,Algebra.smul_def]
    ring
  change b•(1+2*∑'m,f m)=∑'m,v m
  rw [←hv.sum_add_tsum_nat_add 1,Finset.sum_range_one,hzero]
  simp_rw [hsucc,Algebra.smul_def]
  have he:∑'a:ℕ,(algebraMap ℝ ℂ b)*(2*f (a+1))=
    (algebraMap ℝ ℂ b)*2*(∑'a:ℕ,f (a+1)):=by
    simp_rw [←mul_assoc]
    rw [tsum_mul_left]
  rw [he,←hf.sum_add_tsum_nat_add 1,Finset.sum_range_one]
  ring

def cornerWaveClamp (x:ℝ):ℝ:=max (-1) (min 1 x)

theorem cornerWaveClamp_mem (x:ℝ):cornerWaveClamp x∈Icc (-1:ℝ) 1:=by
  unfold cornerWaveClamp
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem cornerWaveClamp_eq {x:ℝ}(hx:x∈Icc (-1:ℝ) 1):cornerWaveClamp x=x:=by
  unfold cornerWaveClamp
  rw [min_eq_right hx.2,max_eq_right hx.1]

theorem cornerWaveClamp_continuous:Continuous cornerWaveClamp:=continuous_const.max (continuous_const.min continuous_id)

def cornerWaveFunction (σ δ α β t:ℝ)(x:ℝ):ℂ:=cornerWaveVScalar σ δ α β t (cornerWaveClamp x)

theorem cornerWaveFunction_continuous {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)
    (α β t:ℝ):Continuous (cornerWaveFunction σ δ α β t):=by
  unfold cornerWaveFunction
  simp_rw [cornerWaveVScalar_series hσ hσ1 hδ hδ1 α β t (cornerWaveClamp_mem _)]
  apply continuous_tsum (u:=fun m:ℕ=>2*(((m:ℝ)+1)*‖cornerWaveNormalizedCoeff δ α β m‖))
  · intro m
    exact continuous_const.mul (Complex.continuous_ofReal.comp ((cornerScalarPoly σ m).continuous.comp cornerWaveClamp_continuous))
  · exact (cornerWaveNormalizedCoeff_linear_summable hδ hδ1 α β).mul_left 2
  · intro m x
    rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (cornerP_uniform hσ hσ1 m (cornerWaveClamp_mem x)) (norm_nonneg _)).trans_eq (by ring)

theorem cornerWaveFunction_cos (σ δ α β t θ:ℝ):
    cornerWaveFunction σ δ α β t (Real.cos θ)=cornerWaveVScalar σ δ α β t (Real.cos θ):=by
  unfold cornerWaveFunction
  rw [cornerWaveClamp_eq ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩]

end R587
