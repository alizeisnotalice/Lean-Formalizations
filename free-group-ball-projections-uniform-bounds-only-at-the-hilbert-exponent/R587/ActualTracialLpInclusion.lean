module
public import R587.ActualToeplitzFullCompletion
public import R587.ActualFreeMomentIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Filter Set UniformSpace Completion
open scoped ENNReal CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

/-- Genuine monotonicity of finite tracial norms for normalized trace,
on the same algebra element, via its actual spectral probability. -/
theorem freeTracialNorm_monotone (τ:ComplexTracialState A)(X:A){p q:ℝ}
    (hp:0<p)(hpq:p≤q):freeTracialNorm τ.realTrace X p≤freeTracialNorm τ.realTrace X q:=by
  let D:=star X*X
  have hD:0≤D:=star_mul_self_nonneg X
  let μ:=tracialSpectralMeasure τ.realTrace D hD.isSelfAdjoint
  let F:=fun x:spectrum ℝ D=>(x:ℝ)^(1/2:ℝ)
  have hF:Continuous F:=(Real.continuous_rpow_const (by norm_num:0≤(1/2:ℝ))).comp continuous_subtypeVal
  have hpNorm (r:ℝ)(hr:0<r):
      eLpNorm F (ENNReal.ofReal r) μ=ENNReal.ofReal (freeTracialNorm τ.realTrace X r):=by
    have hMem:MemLp F (ENNReal.ofReal r) μ:=hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hMem.eLpNorm_eq_integral_rpow_norm (by simpa using hr) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le]
    unfold freeTracialNorm
    rw [freeMoment_spectral τ.realTrace hD (by positivity)]
    congr 2
    · apply integral_congr_ae
      filter_upwards with x
      change |(x:ℝ)^(1/2:ℝ)|^r=(x:ℝ)^(r/2)
      rw [abs_of_nonneg (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hD x.property) _),←Real.rpow_mul (spectrum_nonneg_of_nonneg hD x.property)]
      congr 1
      ring
    · ring
  have h:=eLpNorm_le_eLpNorm_of_exponent_le (f:=F) (μ:=μ) (ENNReal.ofReal_le_ofReal hpq)
  rw [hpNorm p hp,hpNorm q (hp.trans_le hpq)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (freeTracialNorm_nonneg τ X (hp.trans_le hpq))).mp h

def tracialCoreInclusion (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)](hpq:p≤q):
    TracialDataCore τ q→L[ℂ]TracialDataCore τ p:=
  (show TracialDataCore τ q→ₗ[ℂ]TracialDataCore τ p from
    {toFun:=fun x=>(show A from x),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}).mkContinuous 1
      (fun x=>by
        rw [one_mul]
        apply freeTracialNorm_monotone τ (show A from x) (lt_of_lt_of_le zero_lt_one Fact.out) hpq)

theorem tracialCoreInclusion_apply (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)](hpq:p≤q)
    (x:TracialDataCore τ q):
    (show A from tracialCoreInclusion τ p q hpq x)=(show A from x):=rfl

def completedTracialInclusion (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)](hpq:p≤q):
    Completion (TracialDataCore τ q)→L[ℂ]Completion (TracialDataCore τ p):=
  (tracialCoreInclusion τ p q hpq).completion

section LpIncl
variable {B Y:Type*}[NormedAddCommGroup B][NormedSpace ℂ B][MeasurableSpace Y]
variable (μ:Measure Y)[IsProbabilityMeasure μ]{p q:ℝ≥0∞}[Fact (1≤p)][Fact (1≤q)]

def lpLower (hpq:p≤q)(f:Lp B q μ):Lp B p μ:=
  ((Lp.memLp f).mono_exponent hpq).toLp f

theorem lpLower_coe (hpq:p≤q)(f:Lp B q μ):
    (lpLower μ hpq f:Y→B)=ᵐ[μ] (f:Y→B):=
  ((Lp.memLp f).mono_exponent hpq).coeFn_toLp

def lpLowerLM (hpq:p≤q):Lp B q μ→ₗ[ℂ]Lp B p μ where
  toFun:=lpLower μ hpq
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [lpLower_coe μ hpq (f+g),lpLower_coe μ hpq f,lpLower_coe μ hpq g,
      Lp.coeFn_add f g,Lp.coeFn_add (lpLower μ hpq f) (lpLower μ hpq g)] with z hfg hf hg hsum hsum'
    rw [hfg,hsum,hsum']
    change f z+g z=lpLower μ hpq f z+lpLower μ hpq g z
    rw [hf,hg]
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [lpLower_coe μ hpq (c•f),lpLower_coe μ hpq f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (lpLower μ hpq f)] with z hcf hf hsm hsm'
    simp only [RingHom.id_apply]
    rw [hcf,hsm,hsm']
    change c•f z=c•lpLower μ hpq f z
    rw [hf]

theorem lpLowerLM_bound (hpq:p≤q)(f:Lp B q μ):‖lpLowerLM μ hpq f‖≤1*‖f‖:=by
  rw [one_mul]
  change ‖lpLower μ hpq f‖≤‖f‖
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (lpLower_coe μ hpq f)]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le hpq)

def lpLowerCLM (hpq:p≤q):Lp B q μ→L[ℂ]Lp B p μ:=
  (lpLowerLM μ hpq).mkContinuous 1 (lpLowerLM_bound μ hpq)
end LpIncl

end R587
