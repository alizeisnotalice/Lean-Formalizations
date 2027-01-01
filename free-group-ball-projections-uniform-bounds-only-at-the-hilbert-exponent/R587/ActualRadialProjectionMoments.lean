module
public import R587.ActualRadialCoefficients
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace Topology
open Filter Set MeasureTheory Polynomial

def radialPolynomialMap (m:ℕ):C(gppwSpectrumInterval,ℝ):=
  Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval (gppwQ m)

theorem radialPolynomialMap_op (m:ℕ):gppwCFC (radialPolynomialMap m)=gppwRadialOp m:=by
  rw [radialPolynomialMap,gppwCFC_polynomial,gppwQ_aeval]

/-- The exact unnormalized Fourier shell coefficient of a genuine
strong spectral projection, via its actual polynomial spectral pairing. -/
theorem radialProjectionMoment (c:ℝ)(Q:GPPWOp)
    (hQ:∀x,Tendsto (fun n=>radialCutoffOp c n x) atTop (𝓝 (Q x)))
    (m:ℕ):
    ⟪gppwRadialOp m deltaIdentity,Q deltaIdentity⟫_ℂ=
      ((∫ x:gppwSpectrumInterval,radialPolynomialMap m x*radialCutIndicator c x ∂gppwKestenMeasure):ℝ):=by
  have h₁:Tendsto (fun n=>⟪gppwRadialOp m deltaIdentity,radialCutoffOp c n deltaIdentity⟫_ℂ)
      atTop (𝓝 ⟪gppwRadialOp m deltaIdentity,Q deltaIdentity⟫_ℂ):=
    tendsto_const_nhds.inner (hQ deltaIdentity)
  have he (n:ℕ):⟪gppwRadialOp m deltaIdentity,radialCutoffOp c n deltaIdentity⟫_ℂ=
      ((∫ x:gppwSpectrumInterval,radialPolynomialMap m x*radialCutoff c n x ∂gppwKestenMeasure):ℝ):=by
    rw [←radialPolynomialMap_op]
    rw [←ContinuousLinearMap.adjoint_inner_right]
    change groupVectorTrace (star (gppwCFC (radialPolynomialMap m))*gppwCFC (radialCutoffMap c n))=_
    rw [(rankTwo_CFC_selfadjoint _).star_eq,←map_mul,rankTwo_CFC_trace_real,
      gppw_trace_from_moments gppwKestenMeasure gppwKesten_moments]
    rfl
  simp_rw [he] at h₁
  have h₂:Tendsto (fun n:ℕ=>∫ x:gppwSpectrumInterval,radialPolynomialMap m x*radialCutoff c n x ∂gppwKestenMeasure)
      atTop (𝓝 (∫ x:gppwSpectrumInterval,radialPolynomialMap m x*radialCutIndicator c x ∂gppwKestenMeasure)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>‖radialPolynomialMap m‖)
    · intro n
      exact ((radialPolynomialMap m).continuous.mul
        ((radialCutoff_cont c n).comp continuous_subtypeVal)).measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro x
      rw [norm_mul]
      have hb:‖radialCutoff c n x‖≤1:=by rw [Real.norm_eq_abs,abs_of_nonneg (radialCutoff_range c n x).1];exact (radialCutoff_range c n x).2
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans
        (ContinuousMap.norm_coe_le_norm _ _)
    · exact Eventually.of_forall (fun x=>tendsto_const_nhds.mul (radialCutoff_tendsto c x))
  exact tendsto_nhds_unique h₁ (Complex.continuous_ofReal.continuousAt.tendsto.comp h₂)

theorem radialProjectionMoment_angle {a:ℝ}(ha:a∈Icc 0 Real.pi)(Q:GPPWOp)
    (hQ:∀x,Tendsto (fun n=>radialCutoffOp (2*gppwSqrt*Real.cos a) n x) atTop (𝓝 (Q x)))
    (m:ℕ):
    ⟪gppwRadialOp m deltaIdentity,Q deltaIdentity⟫_ℂ=
      (((∫ θ in (0:ℝ)..a,(gppwQ m).eval (2*gppwSqrt*Real.cos θ)*gppwWeight θ)/gppwWeightMass):ℝ):=by
  rw [radialProjectionMoment _ Q hQ]
  congr 1
  rw [gppwKesten_measurable_integral (fun x=>radialPolynomialMap m x*radialCutIndicator (2*gppwSqrt*Real.cos a) x)
    ((radialPolynomialMap m).continuous.measurable.mul ((radialCutIndicator_measurable _).comp measurable_subtypeVal))]
  congr 1
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le ha.1]
  let S:=Iic a
  let F:ℝ→ℝ:=fun θ=>(gppwQ m).eval (2*gppwSqrt*Real.cos θ)*gppwWeight θ
  have h : (∫ θ in Ioc 0 Real.pi,
      radialPolynomialMap m (gppwAngle θ)*radialCutIndicator (2*gppwSqrt*Real.cos a) (gppwAngle θ)*gppwWeight θ)=
      ∫ θ in Ioc 0 Real.pi,S.indicator F θ:=by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ hθ
    dsimp only
    rw [radialCutIndicator_angle ha ⟨hθ.1.le,hθ.2⟩]
    unfold S F
    change (gppwQ m).eval (2*gppwSqrt*Real.cos θ)*(if θ≤a then (1:ℝ) else 0)*gppwWeight θ=_
    by_cases h':θ≤a <;> simp [h']
  rw [h,MeasureTheory.integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hs:Iic a∩Ioc 0 Real.pi=Ioc 0 a:=by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    constructor
    · rintro ⟨h,hl,hu⟩;exact ⟨hl,h⟩
    · rintro ⟨hl,hu⟩;exact ⟨hu,hl,hu.trans ha.2⟩
  rw [hs]

/-- Actual total squared coefficient mass on any nonempty shell: the
square of its radial moment divided by the true shell cardinality. -/
theorem radialProjection_shell_square (c:ℝ)(Q:GPPWOp)
    (hQ:∀x,Tendsto (fun n=>radialCutoffOp c n x) atTop (𝓝 (Q x)))
    (m:ℕ)(hm:(wordShell m).Nonempty):
    ∑g∈wordShell m,‖(Q deltaIdentity) g‖^2=
      ‖⟪gppwRadialOp m deltaIdentity,Q deltaIdentity⟫_ℂ‖^2/(wordShell m).card:=by
  obtain ⟨g,hg⟩:=hm
  have he:∀h∈wordShell m,(Q deltaIdentity) h=(Q deltaIdentity) g:=by
    intro h hh
    apply spectralProjection_radial c Q hQ
    rw [(mem_wordShell _ _).mp hh,(mem_wordShell _ _).mp hg]
  rw [radialOp_inner_column]
  rw [Finset.sum_congr rfl he]
  have hsum: (∑ h∈wordShell m,‖(Q deltaIdentity) h‖^2)=
      (wordShell m).card*‖(Q deltaIdentity) g‖^2:=by
    rw [Finset.sum_congr rfl (fun h hh=>by rw [he h hh]),Finset.sum_const,nsmul_eq_mul]
  rw [hsum,Finset.sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  have hn:((wordShell m).card:ℝ)≠0:=by exact_mod_cast (Finset.card_pos.mpr ⟨g,hg⟩).ne'
  field_simp [hn]

end R587
