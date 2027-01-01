module
public import R587.ActualRankTwoSpectralProjection
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory intervalIntegral Set Filter
open scoped Topology

theorem gppwJ_zero_exact:gppwJ 0=Real.pi/2:=by
  have he (θ:ℝ):5*(Real.cos ((0:ℝ)*θ)/gppwD θ)-
      3*(Real.cos (2*θ)/gppwD θ)=2:=by
    field_simp [(gppwD_pos θ).ne']
    rw [gppwD_double]
    simp
    ring
  have h:=congrArg (fun f:ℝ→ℝ=>∫ x in (0:ℝ)..Real.pi,f x) (funext he)
  have h₀:IntervalIntegrable (fun θ:ℝ=>Real.cos (0*θ)/gppwD θ) volume 0 Real.pi:=by simpa using gppwJ_integrable 0
  have h₂:IntervalIntegrable (fun θ:ℝ=>Real.cos (2*θ)/gppwD θ) volume 0 Real.pi:=by simpa using gppwJ_integrable 2
  rw [intervalIntegral.integral_sub (h₀.const_mul 5) (h₂.const_mul 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at h
  have h' : 5*gppwJ 0-3*gppwJ 2=(Real.pi-0)*2:=by simpa only [gppwJ,Nat.cast_zero,Nat.cast_ofNat,smul_eq_mul] using h
  have hh:=gppwJ_geometric 0
  linarith [h']

theorem gppwWeightMass_exact : gppwWeightMass=Real.pi/6:=by
  have he (θ:ℝ):gppwWeight θ=(Real.cos ((0:ℝ)*θ)/gppwD θ-
      Real.cos (2*θ)/gppwD θ)/2:=by
    unfold gppwWeight
    field_simp [(gppwD_pos θ).ne']
    simp
    rw [show θ*2=2*θ by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  unfold gppwWeightMass
  simp_rw [he]
  have h₀:IntervalIntegrable (fun θ:ℝ=>Real.cos (0*θ)/gppwD θ) volume 0 Real.pi:=by simpa using gppwJ_integrable 0
  have h₂:IntervalIntegrable (fun θ:ℝ=>Real.cos (2*θ)/gppwD θ) volume 0 Real.pi:=by simpa using gppwJ_integrable 2
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub h₀ h₂]
  have h₀':(∫ θ in (0:ℝ)..Real.pi, Real.cos (0*θ)/gppwD θ)=gppwJ 0:=by simp only [gppwJ,Nat.cast_zero]
  have h₂':(∫ θ in (0:ℝ)..Real.pi, Real.cos (2*θ)/gppwD θ)=gppwJ 2:=by simp only [gppwJ,Nat.cast_ofNat]
  rw [h₀',h₂']
  rw [show gppwJ 2=gppwJ 0/3 from gppwJ_geometric 0,gppwJ_zero_exact]
  ring

def radialAngleMass (a:ℝ):ℝ:=(∫ θ in (0:ℝ)..a,gppwWeight θ)/gppwWeightMass

theorem radialAngleMass_cont:Continuous radialAngleMass:=
  (continuous_primitive (fun _ _=>gppwWeight_cont.intervalIntegrable _ _) 0).div_const _

theorem radialAngleMass_zero:radialAngleMass 0=0:=by simp [radialAngleMass]

theorem gppwWeight_reflect (θ:ℝ):gppwWeight (Real.pi-θ)=gppwWeight θ:=by
  simp [gppwWeight,gppwD,Real.sin_pi_sub,Real.cos_pi_sub]

theorem radialAngleMass_half:radialAngleMass (Real.pi/2)=1/2:=by
  have h : (∫ x in (0:ℝ)..Real.pi/2,gppwWeight x)=
      ∫ x in Real.pi/2..Real.pi,gppwWeight x:=by
    have he:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2)
      (f:=gppwWeight) Real.pi
    simp_rw [gppwWeight_reflect] at he
    simpa [show Real.pi-Real.pi/2=Real.pi/2 by ring] using he
  have hsum:=intervalIntegral.integral_add_adjacent_intervals
    (gppwWeight_cont.intervalIntegrable (μ:=volume) 0 (Real.pi/2))
    (gppwWeight_cont.intervalIntegrable (μ:=volume) (Real.pi/2) Real.pi)
  change _+_=gppwWeightMass at hsum
  unfold radialAngleMass
  apply (div_eq_iff gppwWeightMass_pos.ne').mpr
  linarith

theorem radialAngleMass_strictMono : StrictMonoOn radialAngleMass (Icc 0 (Real.pi/2)):=by
  intro a ha b hb hab
  have hpos : 0<∫ θ in a..b,gppwWeight θ:=by
    apply intervalIntegral.integral_pos hab gppwWeight_cont.continuousOn
    · intro x hx
      exact gppwWeight_nonneg x
    · refine ⟨(a+b)/2,⟨by linarith,by linarith⟩,?_⟩
      unfold gppwWeight
      have hs:=Real.sin_pos_of_pos_of_lt_pi (show 0<(a+b)/2 by linarith [ha.1])
        (show (a+b)/2<Real.pi by linarith [hb.2,Real.pi_pos])
      exact div_pos (pow_pos hs _) (gppwD_pos _)
  have hsum:=intervalIntegral.integral_add_adjacent_intervals
    (gppwWeight_cont.intervalIntegrable (μ:=volume) 0 a) (gppwWeight_cont.intervalIntegrable (μ:=volume) a b)
  unfold radialAngleMass
  apply (div_lt_div_iff_of_pos_right gppwWeightMass_pos).mpr
  linarith

/-- Exact quantile (including k=2) for the original small trace projection. -/
theorem radialAngleMass_quantile {k:ℕ}(hk:2≤k):
    ∃! a:ℝ,a∈Icc 0 (Real.pi/2) ∧ radialAngleMass a=1/(k:ℝ):=by
  have hk':(2:ℝ)≤k:=by exact_mod_cast hk
  have hmem:1/(k:ℝ)∈Icc (radialAngleMass 0) (radialAngleMass (Real.pi/2)):=by
    rw [radialAngleMass_zero,radialAngleMass_half]
    constructor
    · positivity
    · exact (div_le_div_iff₀ (by positivity : (0:ℝ)<k) (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  obtain ⟨a,ha,he⟩:=intermediate_value_Icc (show 0≤Real.pi/2 by positivity)
    radialAngleMass_cont.continuousOn hmem
  refine ⟨a,⟨ha,he⟩,?_⟩
  intro b hb
  exact radialAngleMass_strictMono.injOn hb.1 ha (hb.2.trans he.symm)

/-- Extend the actual identified measure to the measurable function
needed by a true spectral cutoff (no continuous-indicator premise). -/
theorem gppwKesten_measurable_integral (f:gppwSpectrumInterval→ℝ)(hf:Measurable f):
    (∫ x,f x ∂gppwKestenMeasure)=
      (∫ θ in (0:ℝ)..Real.pi,f (gppwAngle θ)*gppwWeight θ)/gppwWeightMass:=by
  unfold gppwKestenMeasure
  rw [MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal (by have := gppwWeightMass_pos; positivity),
    integral_map gppwAngle_cont.measurable.aemeasurable hf.aestronglyMeasurable]
  unfold gppwRawMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (gppwWeight_cont.measurable.ennreal_ofReal) (Eventually.of_forall (fun θ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gppwWeight_nonneg _),smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,div_eq_mul_inv]
  simp_rw [mul_comm (gppwWeight _) (f _)]
  ring

theorem radialCutIndicator_angle {a θ:ℝ}(ha:a∈Icc 0 Real.pi)(hθ:θ∈Icc 0 Real.pi):
    radialCutIndicator (2*gppwSqrt*Real.cos a) (gppwAngle θ)=if θ≤a then 1 else 0:=by
  have he:2*gppwSqrt*Real.cos a≤2*gppwSqrt*Real.cos θ ↔ θ≤a:=by
    rw [mul_le_mul_iff_right₀ (show 0<2*gppwSqrt from by positivity [gppwSqrt_pos])]
    exact Real.strictAntiOn_cos.le_iff_ge ha hθ
  unfold radialCutIndicator
  change (if 2*gppwSqrt*Real.cos a≤2*gppwSqrt*Real.cos θ then (1:ℝ) else 0)=_
  by_cases h:θ≤a <;> simp [h,he]

theorem radialCutIndicator_integral {a:ℝ}(ha:a∈Icc 0 Real.pi):
    (∫ x:gppwSpectrumInterval,radialCutIndicator (2*gppwSqrt*Real.cos a) x ∂gppwKestenMeasure)=radialAngleMass a:=by
  rw [gppwKesten_measurable_integral (fun x:gppwSpectrumInterval=>radialCutIndicator (2*gppwSqrt*Real.cos a) x) ((radialCutIndicator_measurable _).comp measurable_subtypeVal)]
  unfold radialAngleMass
  congr 1
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le ha.1]
  let S:=Iic a
  have hh: (∫ x in Ioc 0 Real.pi,radialCutIndicator (2*gppwSqrt*Real.cos a) (gppwAngle x)*gppwWeight x)=
      ∫ x in Ioc 0 Real.pi,S.indicator gppwWeight x:=by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change radialCutIndicator (2*gppwSqrt*Real.cos a) (gppwAngle x)*gppwWeight x=S.indicator gppwWeight x
    rw [radialCutIndicator_angle ha ⟨hx.1.le,hx.2⟩]
    unfold S
    by_cases hx':x≤a <;> simp [hx']
  rw [hh,MeasureTheory.integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hs:Iic a∩Ioc 0 Real.pi=Ioc 0 a:=by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    constructor
    · rintro ⟨h,hl,hu⟩
      exact ⟨hl,h⟩
    · rintro ⟨hl,hu⟩
      exact ⟨hu,hl,hu.trans ha.2⟩
  rw [hs]

theorem exists_small_rankTwo_projection {k:ℕ}(hk:2≤k):
    ∃a∈Icc 0 (Real.pi/2),∃Q:GPPWOp,Q∈groupVN FreeRankTwo ∧ IsSelfAdjoint Q ∧ Q*Q=Q ∧ ‖Q‖≤1 ∧
      (∀x,Tendsto (fun n=>radialCutoffOp (2*gppwSqrt*Real.cos a) n x) atTop (𝓝 (Q x))) ∧
      groupVectorTrace Q=(1/(k:ℝ):ℝ):=by
  obtain ⟨a,ha,_⟩:=radialAngleMass_quantile hk
  obtain ⟨Q,hQ,hs,hi,hn,hstrong,ht⟩:=exists_radialSpectralProjection (2*gppwSqrt*Real.cos a)
  rw [radialCutIndicator_integral ⟨ha.1.1,ha.1.2.trans (by linarith [Real.pi_pos])⟩,ha.2] at ht
  have hreal : groupVectorTrace Q=(‖Q deltaIdentity‖^2:ℝ):=by
    have H:=groupVectorTrace_star_mul Q
    rw [hs.star_eq,hi] at H
    exact H
  refine ⟨a,ha.1,Q,hQ,hs,hi,hn,hstrong,?_⟩
  rw [hreal] at ht
  rw [hreal]
  exact_mod_cast ht

end R587
