module
public import R587.ActualCornerWaveOperatorSeries
public import R587.ActualCornerScalarOrthogonal
@[expose] public section
noncomputable section
namespace R587
open Set Complex MeasureTheory
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem cornerWavePoly_selfadjoint {a:A}(ha:IsSelfAdjoint a)(σ:ℝ)(m:ℕ):
    IsSelfAdjoint (Polynomial.aeval a (cornerScalarPoly σ m):A):=by
  rw [←cfc_polynomial _ _ ha]
  exact cfc_predicate _ _

theorem cornerWavePoly_trace_orthogonal (τ:ComplexTracialState A){a:A}(ha:IsSelfAdjoint a){σ:ℝ}
    (hσ:0≤σ)(hσ1:σ<1)
    (hLaw:∀f:ℝ→ℝ,Continuous f→τ.realTrace (cfc f a)=∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)
    (m n:ℕ):
    τ.complexTrace ((Polynomial.aeval a (cornerScalarPoly σ m):A)*star (Polynomial.aeval a (cornerScalarPoly σ n)))=
      if m=n then 1 else 0:=by
  rw [show star (Polynomial.aeval a (cornerScalarPoly σ n):A)=Polynomial.aeval a (cornerScalarPoly σ n) from cornerWavePoly_selfadjoint ha σ n,
    ←map_mul]
  have hstar:IsSelfAdjoint (Polynomial.aeval a (cornerScalarPoly σ m*cornerScalarPoly σ n):A):=by
    rw [←cfc_polynomial _ _ ha]
    exact cfc_predicate _ _
  rw [τ.selfadjoint_eq hstar,←cfc_polynomial _ _ ha,hLaw _ (cornerScalarPoly σ m*cornerScalarPoly σ n).continuous]
  simp only [Polynomial.eval_mul]
  change ((cornerScalarInner σ m n:ℝ):ℂ)=_
  rw [cornerScalarInner_orthonormal hσ hσ1]
  split_ifs <;> simp

theorem cornerWaveOperatorTerm_trace (τ:ComplexTracialState A){a:A}(ha:IsSelfAdjoint a){σ:ℝ}
    (hσ:0≤σ)(hσ1:σ<1)
    (hLaw:∀f:ℝ→ℝ,Continuous f→τ.realTrace (cfc f a)=∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)
    (δ α β t:ℝ)(m n:ℕ):
    τ.complexTrace ((toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m)*
        star (toeplitzPhase t^n•cornerWaveOperatorCoeff a σ δ α β n))=
      if m=n then ((‖cornerWaveNormalizedCoeff δ α β m‖^2:ℝ):ℂ) else 0:=by
  let c:=fun m:ℕ=>toeplitzPhase t^m*cornerWaveNormalizedCoeff δ α β m
  simp only [cornerWaveOperatorCoeff,smul_smul,star_smul,smul_mul_assoc,mul_smul_comm,map_smul]
  rw [smul_eq_mul]
  change (star (c n)*c m)*τ.complexTrace ((Polynomial.aeval a (cornerScalarPoly σ m):A)*star (Polynomial.aeval a (cornerScalarPoly σ n)))=_
  rw [mul_comm (star (c n)) (c m)]
  rw [cornerWavePoly_trace_orthogonal τ ha hσ hσ1 hLaw]
  by_cases h:m=n
  · subst n
    simp only [if_pos rfl,mul_one,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show ‖c m‖=‖cornerWaveNormalizedCoeff δ α β m‖ by unfold c;rw [norm_mul,norm_pow,toeplitzPhase_norm,one_pow,one_mul]]
    simp
  · simp [h]

theorem cornerWaveOperator_partial_trace (τ:ComplexTracialState A){a:A}(ha:IsSelfAdjoint a){σ:ℝ}
    (hσ:0≤σ)(hσ1:σ<1)
    (hLaw:∀f:ℝ→ℝ,Continuous f→τ.realTrace (cfc f a)=∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)
    (δ α β t:ℝ)(S:Finset ℕ):
    τ.complexTrace ((∑m∈S,toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m)*
        star (∑m∈S,toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m))=
      ∑m∈S,((‖cornerWaveNormalizedCoeff δ α β m‖^2:ℝ):ℂ):=by
  classical
  rw [star_sum]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,cornerWaveOperatorTerm_trace τ ha hσ hσ1 hLaw]
  simp

theorem cornerWaveOperator_mean (τ:ComplexTracialState A){a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(hδ:0<δ)(hδ1:δ≤1/16)
    (hLaw:∀f:ℝ→ℝ,Continuous f→τ.realTrace (cfc f a)=∫θ,f (Real.cos θ) ∂cornerAngleMeasure σ)
    (α β t:ℝ):
    τ.realTrace (cornerWaveOperator a σ δ α β t*star (cornerWaveOperator a σ δ α β t))=1:=by
  let v:=fun m:ℕ=>toeplitzPhase t^m•cornerWaveOperatorCoeff a σ δ α β m
  let V:=cornerWaveOperator a σ δ α β t
  have hV:HasSum v V:=cornerWaveOperator_hasSum ha hs hσ hσ1.le hδ (by linarith) α β t
  -- Apply the actual continuous trace to finite sums and take the same filter limit.
  have hL:Filter.Tendsto (fun S:Finset ℕ=>τ.complexTrace ((∑m∈S,v m)*star (∑m∈S,v m))) Filter.atTop
      (nhds (τ.complexTrace (V*star V))):=
    (τ.complexTrace.continuous.tendsto _).comp (Filter.Tendsto.mul hV (continuous_star.tendsto _ |>.comp hV))
  have hR:HasSum (fun m:ℕ=>((‖cornerWaveNormalizedCoeff δ α β m‖^2:ℝ):ℂ)) (1:ℂ):=by
    simpa using (cornerWaveNormalizedCoeff_mass hδ hδ1 α β).mapL Complex.ofRealCLM
  have hEq:∀S:Finset ℕ,τ.complexTrace ((∑m∈S,v m)*star (∑m∈S,v m))=
      ∑m∈S,((‖cornerWaveNormalizedCoeff δ α β m‖^2:ℝ):ℂ):=
    fun S=>cornerWaveOperator_partial_trace τ ha hσ hσ1 hLaw δ α β t S
  simp_rw [hEq] at hL
  have H:=tendsto_nhds_unique hL hR
  rw [←τ.re_eq]
  change (τ.complexTrace (V*star V)).re=1
  rw [H,Complex.one_re]

end R587
