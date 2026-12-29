module
public import R532.ActualKernelRows
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual bounded test supported on the displayed Lebesgue set. -/
def ActualSupportedTest (E:Set ℝ)(h:ℝ→ℂ):Prop:=
  Measurable h ∧ (∀x,‖h x‖≤1) ∧ ∀x∉E,h x=0

/-- Literal real part of the actual quadratic kernel pairing. -/
def actualTTstarPair (K:ℝ→ℝ→ℂ)(h:ℝ→ℂ)(x y:ℝ):ℝ:=
  (star (h x)*K x y*h y).re

theorem actualTTstarPair_norm (K:ℝ→ℝ→ℂ){h:ℝ→ℂ}{x y:ℝ}
    (hx:‖h x‖≤1)(hy:‖h y‖≤1):
    ‖actualTTstarPair K h x y‖≤‖K x y‖:=by
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul,norm_mul,norm_star]
    calc
      _≤‖K x y‖*‖h y‖:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hx) (norm_nonneg _)
      _≤_:=mul_le_of_le_one_right (norm_nonneg _) hy)

/-- A genuine integral-kernel representation of the positive quadratic
energy implies its restricted L² estimate. The assumed equality is the
ordinary TT-star representation, not any maximal or norm conclusion.
The diagonal is removed only by its actual Lebesgue-null property. -/
theorem actualTTstar_row_energy
    (E:Set ℝ)(hE:MeasurableSet E){L M R:ℝ}(hL:0≤L)(hM:0≤M)(hR:0≤R)
    (hVol:volume E≤ENNReal.ofReal L)
    (K:ℝ→ℝ→ℂ)(env:ℝ→ℝ→ℝ)(hEnv:∀x y,0≤env x y)
    (hKer:∀x∈E,∀y∈E,x≠y→‖K x y‖≤M*env x y)
    (hRow:∀x∈E,(∫⁻y in E,ENNReal.ofReal (env x y))≤ENNReal.ofReal R)
    {h f:ℝ→ℂ}(hh:ActualSupportedTest E h)(hf:MemLp f 2 volume)
    (hIdentity:(∫z,‖f z‖^2) = ∫x in E,∫y in E,actualTTstarPair K h x y):
    eLpNorm' f 2 volume≤ENNReal.ofReal (Real.sqrt (M*R*L)):=by
  let μ:=volume.restrict E
  have hM0:ENNReal.ofReal M≠⊤:=ENNReal.ofReal_ne_top
  have hRow' (x:ℝ)(hx:x∈E):‖∫y in E,actualTTstarPair K h x y‖ₑ≤ENNReal.ofReal (M*R):=by
    have hD:∀ᵐ y∂μ,x≠y:=by
      apply ae_mono Measure.restrict_le_self
      change ∀ᵐ y ∂(volume:Measure ℝ),x≠y
      rw [ae_iff]
      have hEq:{y:ℝ|¬x≠y}={x}:=by ext y;simp only [mem_setOf_eq,not_not,mem_singleton_iff];exact eq_comm
      rw [hEq,measure_singleton]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc
      _≤∫⁻y in E,ENNReal.ofReal M*ENNReal.ofReal (env x y):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hE,hD] with y hy hxy
        rw [←ofReal_norm,←ENNReal.ofReal_mul hM]
        exact ENNReal.ofReal_le_ofReal ((actualTTstarPair_norm K (hh.2.1 x) (hh.2.1 y)).trans (hKer x hx y hy hxy))
      _≤ENNReal.ofReal M*ENNReal.ofReal R:=by
        rw [lintegral_const_mul' _ _ hM0]
        exact mul_le_mul_right (hRow x hx) _
      _=_:=(ENNReal.ofReal_mul hM).symm
  have hI:(∫⁻z,‖f z‖ₑ^(2:ℝ))≤ENNReal.ofReal (M*R*L):=by
    have hF:Integrable (fun z=>‖f z‖^2) volume:=hf.norm.integrable_sq
    have hEq:(∫⁻z,‖f z‖ₑ^(2:ℝ))=ENNReal.ofReal (∫z,‖f z‖^2):=by
      rw [ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun z=>sq_nonneg _)]
      apply lintegral_congr
      intro z
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two]
    rw [hEq,hIdentity]
    calc
      _≤‖∫x in E,∫y in E,actualTTstarPair K h x y‖ₑ:=by
        rw [←ofReal_norm,Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _≤∫⁻x in E,‖∫y in E,actualTTstarPair K h x y‖ₑ:=eNorm_integral_le_lintegral_eNorm _
      _≤∫⁻x in E,ENNReal.ofReal (M*R):=setLIntegral_mono' hE hRow'
      _≤ENNReal.ofReal (M*R)*ENNReal.ofReal L:=by rw [setLIntegral_const];exact mul_le_mul_right hVol _
      _=_:=(ENNReal.ofReal_mul (mul_nonneg hM hR)).symm
  unfold eLpNorm'
  refine (ENNReal.rpow_le_rpow hI (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0≤M*R*L) (by norm_num:0≤(1/(2:ℝ))),Real.sqrt_eq_rpow,one_div]

/-- Uniform restricted L² at all finite masses for the kernel in the
original summation theorem. -/
theorem actualTTstar_full
    {T:ℝ→ℝ}(hT:Measurable T){a c C N rho L M:ℝ}
    (hN:0<N)(hρ:0<rho)(hL:0<L)(hM:0≤M)
    (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≤ENNReal.ofReal L)
    (K:ℝ→ℝ→ℂ)(hKer:∀x∈E,∀y∈E,x≠y→‖K x y‖≤M*actualQuadraticEnvelope T a c C N rho x y)
    {h f:ℝ→ℂ}(hh:ActualSupportedTest E h)(hf:MemLp f 2 volume)
    (hIdentity:(∫z,‖f z‖^2) = ∫x in E,∫y in E,actualTTstarPair K h x y):
    eLpNorm' f 2 volume≤ENNReal.ofReal (Real.sqrt (M*(3+actualRemainderConstant rho))*L^(3/4:ℝ)):=by
  have hR:0≤3+actualRemainderConstant rho:=by linarith [actualRemainderConstant_pos rho]
  refine (actualTTstar_row_energy E hE hL.le hM (mul_nonneg hR (Real.sqrt_nonneg _)) hVol
    K (actualQuadraticEnvelope T a c C N rho) (fun x y=>actualQuadraticEnvelope_nonneg hN)
    hKer (fun x _=>actualQuadraticEnvelope_row hT hN hρ hL x E hE hVol) hh hf hIdentity).trans_eq ?_
  congr 1
  rw [show M*((3+actualRemainderConstant rho)*Real.sqrt L)*L=M*(3+actualRemainderConstant rho)*(Real.sqrt L*L) by ring,
    Real.sqrt_mul (mul_nonneg hM hR)]
  have hPow:Real.sqrt L*L=L^(3/2:ℝ):=by
    calc
      _=L^(1/2:ℝ)*L^(1:ℝ):=by rw [←Real.sqrt_eq_rpow,Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hL];norm_num
  rw [hPow,Real.sqrt_eq_rpow (L^(3/2:ℝ)),←Real.rpow_mul hL.le]
  norm_num

/-- Actual survivor L² norm with exactly the small parameter and the
single critical annular scale, before interpolation. -/
theorem actualTTstar_survivor
    {T:ℝ→ℝ}(hT:Measurable T){a c C N rho L δ M:ℝ}
    (ha:0<a)(hc:0<c)(hC:0<C)(hN:0<N)(hρ:0<rho)(hL:0<L)(hδ:0<δ)(hδ1:δ<1/8)(hM:0≤M)
    (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≤ENNReal.ofReal L)
    (K:ℝ→ℝ→ℂ)(hKer:∀x∈E,∀y∈E,x≠y→‖K x y‖≤M*actualQuadraticEnvelope T a c C N rho x y)
    (hRow:∀x∈E,volume {y|y∈E∧c*δ*(L*a)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a)}≤ENNReal.ofReal (δ*L))
    {h f:ℝ→ℂ}(hh:ActualSupportedTest E h)(hf:MemLp f 2 volume)
    (hIdentity:(∫z,‖f z‖^2) = ∫x in E,∫y in E,actualTTstarPair K h x y):
    eLpNorm' f 2 volume≤ENNReal.ofReal
      (Real.sqrt (M*(9+actualRemainderConstant rho))*L^(3/4:ℝ)*
        (δ^(1/4:ℝ)+(min (N*L) ((N*L)⁻¹))^(1/4:ℝ))):=by
  let k:=actualRemainderConstant rho
  let v:=min (N*L) ((N*L)⁻¹)
  have hk:0<k:=actualRemainderConstant_pos rho
  have hv:0≤v:=actualScaleMin_nonneg (mul_pos hN hL)
  let R:=9*Real.sqrt (δ*L)+k*Real.sqrt L*Real.sqrt v
  have hR:0≤R:=by dsimp[R];positivity
  refine (actualTTstar_row_energy E hE hL.le hM hR hVol
    K (actualQuadraticEnvelope T a c C N rho) (fun x y=>actualQuadraticEnvelope_nonneg hN)
    hKer (fun x hx=>actualQuadraticEnvelope_survivor_row hT ha hc hC hN hρ hL hδ hδ1 x E hE hVol (hRow x hx))
    hh hf hIdentity).trans (ENNReal.ofReal_le_ofReal ?_)
  have hS:Real.sqrt (M*R*L)≤Real.sqrt (M*(9+k)*(Real.sqrt δ+Real.sqrt v)*(Real.sqrt L*L)):=by
    apply Real.sqrt_le_sqrt
    dsimp[R]
    rw [Real.sqrt_mul hδ.le]
    have h₁:0≤Real.sqrt δ:=Real.sqrt_nonneg _
    have h₂:0≤Real.sqrt v:=Real.sqrt_nonneg _
    have h3:0≤Real.sqrt L*L:=by positivity
    nlinarith only [mul_nonneg (mul_nonneg hM (add_nonneg (mul_nonneg hk.le h₁) (mul_nonneg (by norm_num:0≤(9:ℝ)) h₂))) h3]
  refine hS.trans ?_
  have hA:0≤M*(9+k):=by positivity
  have hB:0≤Real.sqrt δ+Real.sqrt v:=by positivity
  rw [show M*(9+k)*(Real.sqrt δ+Real.sqrt v)*(Real.sqrt L*L)=
    M*(9+k)*(Real.sqrt L*L)*(Real.sqrt δ+Real.sqrt v) by ring,
    Real.sqrt_mul (mul_nonneg hA (by positivity)),Real.sqrt_mul hA]
  have hPow:Real.sqrt (Real.sqrt L*L)=L^(3/4:ℝ):=by
    have hP:Real.sqrt L*L=L^(3/2:ℝ):=by
      calc
        _=L^(1/2:ℝ)*L^(1:ℝ):=by rw [←Real.sqrt_eq_rpow,Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hL];norm_num
    rw [hP,Real.sqrt_eq_rpow,←Real.rpow_mul hL.le]
    norm_num
  rw [hPow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h:Real.sqrt (Real.sqrt δ+Real.sqrt v)≤Real.sqrt (Real.sqrt δ)+Real.sqrt (Real.sqrt v):=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hB]
    nlinarith only [Real.sq_sqrt (Real.sqrt_nonneg δ),Real.sq_sqrt (Real.sqrt_nonneg v),
      mul_nonneg (Real.sqrt_nonneg (Real.sqrt δ)) (Real.sqrt_nonneg (Real.sqrt v))]
  have hδPow:Real.sqrt (Real.sqrt δ)=δ^(1/4:ℝ):=by rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hδ.le];norm_num
  have hvPow:Real.sqrt (Real.sqrt v)=v^(1/4:ℝ):=by rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hv];norm_num
  rw [hδPow,hvPow] at h
  exact h

end
end R532
