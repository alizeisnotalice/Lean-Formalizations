module
public import R587.ActualCornerWaveOperator
@[expose] public section
noncomputable section
namespace R587
open Set Complex MeasureTheory
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def cornerWaveOperatorCoeff (a:A)(σ δ α β:ℝ)(m:ℕ):A:=
  cornerWaveNormalizedCoeff δ α β m•Polynomial.aeval a (cornerScalarPoly σ m)

def cornerWaveSpectralTerm (a:A)(σ δ α β t:ℝ)(m:ℕ):C(spectrum ℂ a,ℂ):=
  ⟨fun z=>cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval z.val.re:ℝ):ℂ),
    continuous_const.mul (Complex.continuous_ofReal.comp ((cornerScalarPoly σ m).continuous.comp (Complex.continuous_re.comp continuous_subtypeVal)))⟩

theorem cornerWaveSpectralTerm_bound {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(δ α β t:ℝ)(m:ℕ):
    ‖cornerWaveSpectralTerm a σ δ α β t m‖≤2*(((m:ℝ)+1)*‖cornerWaveNormalizedCoeff δ α β m‖):=by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval z.val.re:ℝ):ℂ)‖≤_
  rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (cornerP_uniform hσ hσ1 m (hs (ha.spectrumRestricts.apply_mem z.property))) (norm_nonneg _)).trans_eq (by ring)

theorem cornerWaveSpectralTerm_map {a:A}(ha:IsSelfAdjoint a)(σ δ α β t:ℝ)(m:ℕ):
    cfcHom ha.isStarNormal (cornerWaveSpectralTerm a σ δ α β t m)=
      toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m:=by
  let f:=fun z:ℂ=>cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval z.re:ℝ):ℂ)
  have hf:Continuous f:=continuous_const.mul (Complex.continuous_ofReal.comp ((cornerScalarPoly σ m).continuous.comp Complex.continuous_re))
  change cfcHom ha.isStarNormal ⟨fun z=>f z.val, hf.comp continuous_subtypeVal⟩=_
  have he:cfcHom ha.isStarNormal (⟨fun z=>f z.val, hf.comp continuous_subtypeVal⟩:C(spectrum ℂ a,ℂ))=cfc f a:=by
    rw [cfc_apply f a ha.isStarNormal hf.continuousOn]
    congr 1
  rw [he]
  unfold f
  rw [cfc_const_mul (cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m) (fun z:ℂ=>(((cornerScalarPoly σ m).eval z.re:ℝ):ℂ)) a (Complex.continuous_ofReal.comp ((cornerScalarPoly σ m).continuous.comp Complex.continuous_re)).continuousOn,
    ←cfc_real_eq_complex (fun x:ℝ=>(cornerScalarPoly σ m).eval x) ha,cfc_polynomial (cornerScalarPoly σ m) a ha,cornerWaveOperatorCoeff,smul_smul,mul_comm (toeplitzPhase t^m)]

theorem cornerWaveOperator_hasSum {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β t:ℝ):
    HasSum (fun m:ℕ=>toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m) (cornerWaveOperator a σ δ α β t):=by
  let F:=cornerWaveSpectralTerm a σ δ α β t
  have hF:Summable F:=((cornerWaveNormalizedCoeff_linear_summable hδ hδ1 α β).mul_left 2).of_norm_bounded
    (cornerWaveSpectralTerm_bound ha hs hσ hσ1 δ α β t)
  let v:C(spectrum ℂ a,ℂ):=⟨fun z=>cornerWaveFunction σ δ α β t z.val.re,
    ((cornerWaveFunction_continuous hσ hσ1 hδ hδ1 α β t).comp Complex.continuous_re).comp continuous_subtypeVal⟩
  have he:(∑'m,F m)=v:=by
    ext z
    have H:=hF.hasSum.mapL (ContinuousMap.evalCLM ℂ z)
    have hz:z.val.re∈spectrum ℝ a:=ha.spectrumRestricts.apply_mem z.property
    have hx:=hs hz
    have H':HasSum (fun m:ℕ=>F m z) (v z):=by
      change HasSum (fun m:ℕ=>cornerWaveNormalizedCoeff δ α β m*toeplitzPhase t^m*(((cornerScalarPoly σ m).eval z.val.re:ℝ):ℂ))
        (cornerWaveFunction σ δ α β t z.val.re)
      unfold cornerWaveFunction
      rw [cornerWaveClamp_eq hx,cornerWaveVScalar_series hσ hσ1 hδ hδ1 α β t hx]
      exact (cornerWaveNormalizedSeries_summable hσ hσ1 hδ hδ1 α β t hx).hasSum
    exact H.unique H'
  have H:=hF.hasSum.mapL (cfcL ha.isStarNormal)
  rw [he] at H
  have hEq:∀m:ℕ,cfcL ha.isStarNormal (F m)=toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m:=
    fun m=>cornerWaveSpectralTerm_map ha σ δ α β t m
  simp_rw [hEq] at H
  change HasSum _ (cfcHom ha.isStarNormal v) at H
  unfold cornerWaveOperator
  rw [cfc_apply (fun z:ℂ=>cornerWaveFunction σ δ α β t z.re) a ha.isStarNormal
    ((cornerWaveFunction_continuous hσ hσ1 hδ hδ1 α β t).comp Complex.continuous_re).continuousOn]
  exact H

theorem cornerWaveOperatorCoeff_norm_bound {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(δ α β:ℝ)(m:ℕ):
    ‖cornerWaveOperatorCoeff a σ δ α β m‖≤2*(((m:ℝ)+1)*‖cornerWaveNormalizedCoeff δ α β m‖):=by
  have H:=cornerWaveSpectralTerm_bound ha hs hσ hσ1 δ α β 0 m
  have hNorm:=norm_cfcHom a (cornerWaveSpectralTerm a σ δ α β 0 m) ha.isStarNormal
  rw [cornerWaveSpectralTerm_map ha, norm_smul,norm_pow,toeplitzPhase_norm,one_pow,one_mul] at hNorm
  exact hNorm.trans_le H

theorem cornerWaveOperatorCoeff_summable {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    Summable (fun m:ℕ=>‖cornerWaveOperatorCoeff a σ δ α β m‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (cornerWaveOperatorCoeff_norm_bound ha hs hσ hσ1 δ α β)
  exact (cornerWaveNormalizedCoeff_linear_summable hδ hδ1 α β).mul_left 2

theorem cornerWaveOperator_continuous_time {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    Continuous (cornerWaveOperator a σ δ α β):=by
  have H:=cornerWaveOperatorCoeff_summable ha hs hσ hσ1 hδ hδ1 α β
  have hEq:∀t:ℝ,cornerWaveOperator a σ δ α β t=∑'m:ℕ,toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m:=
    fun t=>(cornerWaveOperator_hasSum ha hs hσ hσ1 hδ hδ1 α β t).tsum_eq.symm
  rw [show cornerWaveOperator a σ δ α β=(fun t=>∑'m:ℕ,toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m) from funext hEq]
  apply continuous_tsum (u:=fun m:ℕ=>‖cornerWaveOperatorCoeff a σ δ α β m‖)
  · intro m
    have hp:Continuous toeplitzPhase:=by unfold toeplitzPhase;fun_prop
    exact (hp.pow m).smul continuous_const
  · exact H
  · intro m t
    rw [norm_smul,norm_pow,toeplitzPhase_norm,one_pow,one_mul]

end R587
