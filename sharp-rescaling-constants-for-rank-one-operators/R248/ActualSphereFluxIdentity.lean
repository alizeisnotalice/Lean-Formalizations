module

public import R248.ActualConvolution
public import R245.ActualP2Complete
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! ## R248.ActualEuclideanHeat -/

@[expose] public section

/-! True normalized Euclidean heat kernel, exact identification with
the verified product Gaussian, its actual coordinate derivative, and
Gaussian Fourier identities with the precise 2π convention. -/
namespace R248.Actual
open MeasureTheory Filter Set Complex
open scoped ENNReal FourierTransform RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 3000000

def heatReal {d:ℕ} (t:ℝ) (x:Space d):ℝ:=(4*Real.pi*t)^(-(d:ℝ)/2)*Real.exp (-‖x‖^2/(4*t))
def heatComplex {d:ℕ} (t:ℝ) (x:Space d):ℂ:=heatReal t x

def gradHeatReal {d:ℕ} (t:ℝ) (j:Fin d) (x:Space d):ℝ:=(-x j/(2*t))*heatReal t x
def gradHeatComplex {d:ℕ} (t:ℝ) (j:Fin d) (x:Space d):ℂ:=gradHeatReal t j x

theorem heatReal_nonneg {d:ℕ} (t:ℝ) (ht:0 < t) (x:Space d):0 ≤ heatReal t x:=by unfold heatReal;positivity

theorem heatReal_eq_product {d:ℕ} (t:ℝ) (ht:0 < t) (x:Space d):
    heatReal t x=R245.heatKernel d t ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x) 0:=by
  rw [R245.heatKernel_exp _ _ _ ht]
  unfold heatReal R245.radiusSq
  rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) x]
  congr 2
  have hsum:(∑ i:Fin d,‖x i‖^2)=∑ i:Fin d,(0-((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x)) i^2:=by
    apply Finset.sum_congr rfl
    intro i hi
    change ‖x i‖^2=(0-x i)^2
    simp [Real.norm_eq_abs,sq_abs]
  rw [hsum]

theorem gradHeatReal_eq_product {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d) (x:Space d):
    gradHeatReal t j x=R245.heatDK t j ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x) 0:=by
  rw [gradHeatReal,heatReal_eq_product t ht,R245.heatDK]
  congr 1
  change -x j/(2*t)=(0-x j)/(2*t)
  ring

theorem heatReal_integrable {d:ℕ} (t:ℝ) (ht:0 < t):Integrable (heatReal (d:=d) t):=by
  let E:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have H:=R245.heatKernel_integrable t (0:R245.HeatSpace d) ht
  have hI:=((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb E.measurableEmbedding).mpr H
  apply hI.congr
  exact Eventually.of_forall fun x=>by
    change R245.heatKernel d t 0 (E x)=heatReal t x
    rw [R245.heatKernel_symm,heatReal_eq_product t ht]

theorem heatReal_mass {d:ℕ} (t:ℝ) (ht:0 < t):∫ x:Space d,heatReal t x=1:=by
  let E:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have he:(heatReal (d:=d) t)=(fun x:Space d=>R245.heatKernel d t 0 (E x)):=by
    funext x
    rw [R245.heatKernel_symm,heatReal_eq_product t ht]
  rw [he,(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp E.measurableEmbedding,
    R245.heatKernel_mass _ _ ht]

theorem heatComplex_integrable {d:ℕ} (t:ℝ) (ht:0 < t):Integrable (heatComplex (d:=d) t):=
  (heatReal_integrable t ht).ofReal

theorem heatReal_continuous {d:ℕ} (t:ℝ):Continuous (heatReal (d:=d) t):=by unfold heatReal;fun_prop

theorem gradHeatReal_continuous {d:ℕ} (t:ℝ) (j:Fin d):Continuous (gradHeatReal t j):=by
  unfold gradHeatReal
  exact ((EuclideanSpace.proj j).continuous.neg.div_const _).mul (heatReal_continuous t)

theorem gradHeatReal_integrable {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d):Integrable (gradHeatReal t j):=by
  let E:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have he:(gradHeatReal t j)=(fun x:Space d=>R245.heatDK t j (E x) 0):=funext (gradHeatReal_eq_product t ht j)
  rw [he]
  change Integrable ((fun y:R245.HeatSpace d=>R245.heatDK t j y 0) ∘ E)
  apply ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb E.measurableEmbedding).mpr
  have hM:Measurable (fun x:R245.HeatSpace d=>R245.heatDK t j x 0):=
    (R245.heatDK_measurable j).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  apply ((R245.heatKernel_integrable (2*t) (0:R245.HeatSpace d) (by positivity)).const_mul (R245.heatDKEnvelope d t)).mono'
    hM.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,R245.heatKernel_symm (2*t) 0 x]
  exact R245.heatDK_wider_bound t ht j x 0

theorem gradHeatComplex_integrable {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d):Integrable (gradHeatComplex t j):=
  (gradHeatReal_integrable t ht j).ofReal

theorem heatComplex_fourier {d:ℕ} (t:ℝ) (ht:0 < t) (ξ:Space d):
    𝓕 (heatComplex (d:=d) t) ξ=(Real.exp (-4*Real.pi^2*t*‖ξ‖^2):ℂ):=by
  let a:ℝ:=1/(4*t)
  let c:ℝ:=(4*Real.pi*t)^(-(d:ℝ)/2)
  have ha:0 < a:=by dsimp [a];positivity
  have hc:0 < c:=by dsimp [c];positivity
  have he:(heatComplex (d:=d) t)=(fun x:Space d=>(c:ℂ)*Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)):=by
    funext x
    unfold heatComplex heatReal
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    change (c:ℂ)*Complex.exp ((-‖x‖^2/(4*t):ℝ):ℂ)=_
    congr 2
    push_cast
    dsimp [a]
    push_cast
    ring
  rw [he]
  have H:=congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar (volume:Measure (Space d))
    (innerₗ (Space d)) (fun x:Space d=>Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)) (c:ℂ)) ξ
  change 𝓕 (fun x:Space d=>(c:ℂ) • Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)) ξ=
    (c:ℂ) • 𝓕 (fun x:Space d=>Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)) ξ at H
  simp only [smul_eq_mul] at H
  rw [H,fourier_gaussian_innerProductSpace (show 0 < (a:ℂ).re from by simpa using ha),finrank_euclideanSpace_fin]
  have hp:0 < 4*Real.pi*t:=by positivity
  have hratio:Real.pi/a=4*Real.pi*t:=by dsimp [a];field_simp <;> ring
  have hpow:((Real.pi:ℂ)/(a:ℂ))^((d:ℂ)/2)=(((4*Real.pi*t)^((d:ℝ)/2):ℝ):ℂ):=by
    rw [←Complex.ofReal_div,hratio,Complex.ofReal_cpow hp.le]
    congr 1
    push_cast
    ring
  rw [hpow,←mul_assoc,←Complex.ofReal_mul]
  have hcc:c*(4*Real.pi*t)^((d:ℝ)/2)=1:=by
    dsimp [c]
    rw [show -(d:ℝ)/2= -((d:ℝ)/2) by ring,Real.rpow_neg hp.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne']
  rw [hcc,Complex.ofReal_one,one_mul,Complex.ofReal_exp]
  congr 1
  dsimp [a]
  push_cast
  have htC : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [htC] <;> ring

theorem heatReal_hasFDerivAt {d:ℕ} (t:ℝ) (ht:0 < t) (x:Space d):
    HasFDerivAt (heatReal (d:=d) t)
      ((-(heatReal t x)/(2*t)) • (innerSL ℝ) x) x:=by
  let C:ℝ:=(4*Real.pi*t)^(-(d:ℝ)/2)
  have H:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1/(4*t):ℝ))).exp.const_mul C
  convert H using 1
  · ext y;unfold heatReal C
    congr 1
    ring
  · ext y
    simp only [_root_.smul_apply,smul_eq_mul]
    unfold C heatReal
    rw [show -(1/(4*t):ℝ)*‖x‖^2= -‖x‖^2/(4*t) by ring]
    ring

theorem heatComplex_differentiable {d:ℕ} (t:ℝ) (ht:0 < t):Differentiable ℝ (heatComplex (d:=d) t):=
  fun x=>(Complex.ofRealCLM.hasFDerivAt.comp x (heatReal_hasFDerivAt t ht x)).differentiableAt

theorem heatComplex_directional_deriv {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d) (x:Space d):
    fderiv ℝ (heatComplex (d:=d) t) x (EuclideanSpace.single j 1)=gradHeatComplex t j x:=by
  have H:=Complex.ofRealCLM.hasFDerivAt.comp x (heatReal_hasFDerivAt t ht x)
  change HasFDerivAt (heatComplex (d:=d) t) _ x at H
  rw [H.fderiv]
  simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,smul_eq_mul,
    innerSL_apply_apply,EuclideanSpace.inner_single_right,one_mul,Complex.ofRealCLM_apply,starRingEnd_apply,star_trivial]
  unfold gradHeatComplex gradHeatReal
  push_cast
  ring

theorem gradHeatComplex_fourier {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d) (ξ:Space d):
    𝓕 (gradHeatComplex t j) ξ=
      (2*Real.pi*Complex.I*(ξ j:ℂ))*(Real.exp (-4*Real.pi^2*t*‖ξ‖^2):ℂ):=by
  let v:Space d:=EuclideanSpace.single j 1
  let L:=innerSL ℝ (E:=Space d)
  let p:Space d → ℂ:=fun x=>Real.fourierChar (-inner ℝ x ξ)
  have hp:∀ x,p x=Complex.exp (↑(-2*Real.pi*inner ℝ x ξ)*Complex.I):=by
    intro x
    simp only [p,Real.fourierChar_apply]
    push_cast
    congr 1
    ring
  have hpn:∀ x,‖p x‖=1:=fun x=>by rw [hp,Complex.norm_exp];simp
  have hdP:Differentiable ℝ p:=Real.differentiable_fourierChar_neg_bilinear_left L ξ
  have hder:∀ x,fderiv ℝ p x v=-(2*Real.pi*Complex.I*(ξ j:ℂ))*p x:=by
    intro x
    change fderiv ℝ (fun y:Space d=>(Real.fourierChar (-(L y) ξ):ℂ)) x v=_
    rw [Real.fderiv_fourierChar_neg_bilinear_left_apply L x v ξ]
    change -2*Real.pi*Complex.I*(inner ℝ v ξ:ℂ)*p x=_
    rw [show inner ℝ v ξ=ξ j by dsimp [v];simp [EuclideanSpace.inner_single_left]]
    ring
  have hm:Measurable p:=hdP.continuous.measurable
  have hInt:∀ {f:Space d → ℂ},Integrable f → Integrable (fun x=>p x*f x):=by
    intro f hf
    exact hf.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun x=>(hpn x).le)
  have hder1:Integrable (fun x=>fderiv ℝ p x v*heatComplex t x):=by
    simp_rw [hder,mul_assoc]
    exact (hInt (heatComplex_integrable t ht)).const_mul _
  have hder2:Integrable (fun x=>p x*fderiv ℝ (heatComplex t) x v):=by
    simp_rw [show ∀ x,fderiv ℝ (heatComplex t) x v=gradHeatComplex t j x from heatComplex_directional_deriv t ht j]
    exact hInt (gradHeatComplex_integrable t ht j)
  have H:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hder1 hder2
    (hInt (heatComplex_integrable t ht)) (fun x _=>hdP x) (fun x _=>heatComplex_differentiable t ht x)
  simp_rw [hder,show ∀ x,fderiv ℝ (heatComplex t) x v=gradHeatComplex t j x from heatComplex_directional_deriv t ht j,mul_assoc,
    integral_const_mul,neg_mul,neg_neg] at H
  rw [←heatComplex_fourier t ht ξ]
  rw [Real.fourier_eq',Real.fourier_eq']
  simp only [smul_eq_mul,←hp]
  simpa [mul_assoc] using H

end
end R248.Actual

end

/-! ## R248.ActualHeatClock -/

@[expose] public section

/-! Actual positive Gaussian heat clock, its normalized Gamma integral,
and the strong L² convergence of truncated Riesz multipliers. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem gamma_scaled_integrable {a r:ℝ} (ha:0<a) (hr:0<r):
    IntegrableOn (fun t:ℝ=>t^(a-1)*Real.exp (-(r*t))) (Ioi 0):=by
  have H:= (integrableOn_Ioi_comp_mul_left_iff (fun t:ℝ=>Real.exp (-t)*t^(a-1)) 0 hr).mpr (by
    simpa using Real.GammaIntegral_convergent ha)
  apply (H.const_mul (r^(-(a-1)))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=ht
  rw [Real.mul_rpow hr.le hp.le,Real.rpow_neg hr.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (a-1))]
  try ring

def heatClock (r t:ℝ):ℝ:=t^(-(1:ℝ)/2)*Real.exp (-(r*t))

theorem heatClock_integrable {r:ℝ} (hr:0<r):IntegrableOn (heatClock r) (Ioi 0):=by
  unfold heatClock
  rw [show (-(1:ℝ)/2)=(1/2:ℝ)-1 by ring]
  exact gamma_scaled_integrable (a:=1/2) (by norm_num) hr

theorem heatClock_total {r:ℝ} (hr:0<r):∫ t in Ioi 0,heatClock r t=Real.sqrt Real.pi / Real.sqrt r:=by
  unfold heatClock
  rw [show (-(1:ℝ)/2)=(1/2:ℝ)-1 by ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr,
    Real.Gamma_one_half_eq,←Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num),Real.sqrt_one]
  ring

def clockWindow (n:ℕ):Set ℝ:=Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)

theorem clockWindow_mono:Monotone clockWindow:=by
  intro n m h t ht
  have hnm : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  change 1/((m:ℝ)+1) ≤ t ∧ t ≤ (m:ℝ)+1
  change 1/((n:ℝ)+1) ≤ t ∧ t ≤ (n:ℝ)+1 at ht
  exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) ht.1,by linarith [ht.2]⟩

theorem clockWindow_iUnion:⋃ n,clockWindow n=Ioi 0:=by
  ext t;constructor
  · intro ht
    obtain ⟨n,hn⟩:=mem_iUnion.mp ht
    exact lt_of_lt_of_le (by positivity : 0<1/((n:ℝ)+1)) hn.1
  · intro ht
    have htpos:0<t:=ht
    obtain ⟨n,hn⟩:=exists_nat_gt (max t (1/t))
    have h1:t<(n:ℝ):=lt_of_le_of_lt (le_max_left _ _) hn
    have h2:1/t<(n:ℝ):=lt_of_le_of_lt (le_max_right _ _) hn
    apply mem_iUnion.mpr
    refine ⟨n,?_,by linarith⟩
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
    have :1<t*(n:ℝ) := by simpa [mul_comm] using (div_lt_iff₀ htpos).mp h2
    nlinarith

def clockFactor {d:ℕ} (ξ:Space d):ℝ:=2*Real.pi*‖ξ‖/Real.sqrt Real.pi

def clockRate {d:ℕ} (ξ:Space d):ℝ:=4*Real.pi^2*‖ξ‖^2

def clockTheta {d:ℕ} (S:Set ℝ) (ξ:Space d):ℝ:=
  clockFactor ξ * ∫ t in S,heatClock (clockRate ξ) t

theorem clockRate_pos {d:ℕ} {ξ:Space d} (hξ:ξ ≠ 0):0<clockRate ξ:=by
  unfold clockRate;positivity

theorem clockFactor_nonneg {d:ℕ} (ξ:Space d):0≤clockFactor ξ:=by unfold clockFactor;positivity

theorem clockTheta_total {d:ℕ} {ξ:Space d} (hξ:ξ ≠ 0):clockTheta (Ioi 0) ξ=1:=by
  unfold clockTheta
  rw [heatClock_total (clockRate_pos hξ)]
  have hp:0<Real.pi:=Real.pi_pos
  have hnorm:0<‖ξ‖:=norm_pos_iff.mpr hξ
  have hs:Real.sqrt (clockRate ξ)=2*Real.pi*‖ξ‖:=by
    unfold clockRate
    rw [show 4*Real.pi^2*‖ξ‖^2=(2*Real.pi*‖ξ‖)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hs]
  unfold clockFactor
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp),hp.ne',hnorm.ne']

theorem heatClock_nonneg {r t:ℝ} (ht:0≤t):0≤heatClock r t:=by unfold heatClock;positivity

theorem clockTheta_nonneg {d:ℕ} {S:Set ℝ} (hS:MeasurableSet S) (hS0:S⊆Ioi 0) (ξ:Space d):0≤clockTheta S ξ:=by
  apply mul_nonneg (clockFactor_nonneg ξ)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  exact heatClock_nonneg (le_of_lt (hS0 ht))

theorem clockTheta_le_one {d:ℕ} {S:Set ℝ} (hS:MeasurableSet S) (hS0:S⊆Ioi 0)
    (ξ:Space d):clockTheta S ξ≤1:=by
  by_cases hξ:ξ=0
  · simp [hξ,clockTheta,clockFactor]
  · rw [←clockTheta_total hξ]
    unfold clockTheta
    apply mul_le_mul_of_nonneg_left _ (clockFactor_nonneg ξ)
    exact setIntegral_mono_set (heatClock_integrable (clockRate_pos hξ))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact heatClock_nonneg (le_of_lt ht))
      (Eventually.of_forall hS0)

theorem clockTheta_measurable {d:ℕ} (S:Set ℝ):Measurable (clockTheta (d:=d) S):=by
  unfold clockTheta
  have hM:Measurable (fun z:Space d×ℝ=>heatClock (clockRate z.1) z.2):=by
    unfold heatClock clockRate
    fun_prop
  exact (by unfold clockFactor;fun_prop : Measurable (clockFactor (d:=d))).mul (hM.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict S)).measurable

theorem clockTheta_tendsto {d:ℕ} {ξ:Space d} (hξ:ξ≠0):
    Tendsto (fun n=>clockTheta (clockWindow n) ξ) atTop (𝓝 1):=by
  rw [←clockTheta_total hξ]
  apply tendsto_const_nhds.mul
  have H:=tendsto_setIntegral_of_monotone (s:=clockWindow) (μ:=volume) (f:=heatClock (clockRate ξ))
    (fun _=>measurableSet_Icc) clockWindow_mono (by
      rw [clockWindow_iUnion];exact heatClock_integrable (clockRate_pos hξ))
  rwa [clockWindow_iUnion] at H

def truncatedMultiplier {d:ℕ} (j:Fin d) (S:Set ℝ) (ξ:Space d):ℂ:=
  multiplier j ξ * (clockTheta S ξ:ℂ)

theorem truncatedMultiplier_measurable {d:ℕ} (j:Fin d) (S:Set ℝ):
    Measurable (truncatedMultiplier j S):=
  (multiplier_measurable j).mul (Complex.measurable_ofReal.comp (clockTheta_measurable S))

theorem truncatedMultiplier_norm_le {d:ℕ} (j:Fin d) {S:Set ℝ} (hS:MeasurableSet S)
    (hS0:S⊆Ioi 0) (ξ:Space d):‖truncatedMultiplier j S ξ‖≤1:=by
  rw [truncatedMultiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (clockTheta_nonneg hS hS0 ξ)]
  exact mul_le_one₀ (multiplier_norm_le_one j ξ) (clockTheta_nonneg hS hS0 ξ) (clockTheta_le_one hS hS0 ξ)

theorem clockWindow_pos (n:ℕ):clockWindow n⊆Ioi 0:=by
  intro t ht
  exact lt_of_lt_of_le (by positivity : 0<1/((n:ℝ)+1)) ht.1

theorem truncatedMultiplier_tendsto {d:ℕ} (j:Fin d) (ξ:Space d):
    Tendsto (fun n=>truncatedMultiplier j (clockWindow n) ξ) atTop (𝓝 (multiplier j ξ)):=by
  by_cases hξ:ξ=0
  · subst ξ;simp [truncatedMultiplier,multiplier]
  · have h:=(tendsto_const_nhds (x:=multiplier j ξ)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (clockTheta_tendsto hξ))
    simpa [truncatedMultiplier] using h

def clockTruncatedRiesz {d:ℕ} (j:Fin d) (n:ℕ) (f:L2Space d):L2Space d:=
  (R493.actualFourierL2 d).symm (frequencyMultiply (truncatedMultiplier j (clockWindow n))
    (truncatedMultiplier_measurable j _) (truncatedMultiplier_norm_le j measurableSet_Icc (clockWindow_pos n))
    (R493.actualFourierL2 d f))

theorem clockTruncatedRiesz_tendsto {d:ℕ} (j:Fin d) (f:L2Space d):
    Tendsto (fun n=>clockTruncatedRiesz j n f) atTop (𝓝 (riesz j f)):=by
  let F:=R493.actualFourierL2 d f
  let G:L2Space d:=frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) F
  let G_n:ℕ→L2Space d:=fun n=>frequencyMultiply (truncatedMultiplier j (clockWindow n))
    (truncatedMultiplier_measurable j _) (truncatedMultiplier_norm_le j measurableSet_Icc (clockWindow_pos n)) F
  have hsq:∀ n,‖G_n n-G‖^2=∫ ξ,‖(truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ)*F ξ‖^2:=by
    intro n
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G_n n) G,frequencyMultiply_ae (multiplier j) _ _ F,
      frequencyMultiply_ae (truncatedMultiplier j (clockWindow n)) _ _ F] with ξ h₁ h₂ h₃
    rw [h₁,Pi.sub_apply]
    change ‖(G_n n) ξ-G ξ‖^2=_
    rw [show G ξ=multiplier j ξ*F ξ from h₂,show G_n n ξ=truncatedMultiplier j (clockWindow n) ξ*F ξ from h₃,sub_mul]
  have hD:Tendsto (fun n=>∫ ξ,‖(truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ)*F ξ‖^2) atTop (𝓝 (0:ℝ)):=by
    suffices HD:Tendsto (fun n=>∫ ξ,‖(truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ)*F ξ‖^2) atTop (𝓝 (∫ _ : Space d, (0:ℝ))) by simpa using HD
    refine tendsto_integral_of_dominated_convergence (f:=fun _=> (0:ℝ)) (fun ξ=>4*‖F ξ‖^2)
      (fun n=>(((truncatedMultiplier_measurable j (clockWindow n)).sub (multiplier_measurable j)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable F)).norm.pow 2)
      ((l2_norm_sq_integrable F).const_mul 4) ?_ ?_
    · intro n
      filter_upwards with ξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h:=norm_sub_le (truncatedMultiplier j (clockWindow n) ξ) (multiplier j ξ)
      have h1 : ‖truncatedMultiplier j (clockWindow n) ξ‖≤1 := truncatedMultiplier_norm_le j measurableSet_Icc (clockWindow_pos n) ξ
      have h2:=multiplier_norm_le_one j ξ
      exact (show ‖truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ‖^2≤(2:ℝ)^2 from pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2).trans (by norm_num)
    · filter_upwards with ξ
      have h:=((truncatedMultiplier_tendsto j ξ).sub (tendsto_const_nhds (x:=multiplier j ξ))).mul (tendsto_const_nhds (x:=F ξ))
      simpa using h.norm.pow 2
  have ht:Tendsto (fun n=>‖G_n n-G‖^2) atTop (𝓝 0):=by simpa only [hsq] using hD
  have ht':Tendsto (fun n=>‖G_n n-G‖) atTop (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp ht
    change Tendsto (fun n=>Real.sqrt (‖G_n n-G‖^2)) atTop (𝓝 (Real.sqrt 0)) at H
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using H
  have hG:Tendsto G_n atTop (𝓝 G):=tendsto_iff_norm_sub_tendsto_zero.mpr ht'
  have H:Continuous (R493.actualFourierL2 d).symm:=(R493.actualFourierL2 d).symm.continuous
  change Tendsto (fun n=>(R493.actualFourierL2 d).symm (G_n n)) atTop
    (𝓝 ((R493.actualFourierL2 d).symm G))
  exact H.continuousAt.tendsto.comp hG

end
end R248.Actual

end

/-! ## R248.ActualTruncatedKernel -/

@[expose] public section

/-! The actual spatial truncated heat integral and its exact Riesz
multiplier. All integrals are Lebesgue; no kernel identity is assumed. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def timeWeight (t:ℝ):ℝ:= -(Real.sqrt Real.pi)⁻¹*t^(-(1:ℝ)/2)
def timeKernel {d:ℕ} (j:Fin d) (t:ℝ) (x:Space d):ℂ:=
  (timeWeight t:ℂ)*gradHeatComplex t j x

def truncatedKernel {d:ℕ} (j:Fin d) (a b:ℝ) (x:Space d):ℂ:=
  ∫ t in Icc a b,timeKernel j t x

theorem timeKernel_measurable {d:ℕ} (j:Fin d):
    Measurable (fun z:ℝ×Space d=>timeKernel j z.1 z.2):=by
  have hReal:Measurable (fun z:ℝ×Space d=>gradHeatReal z.1 j z.2):=by
    unfold gradHeatReal heatReal
    apply Measurable.mul
    · have h1:Measurable (fun z:ℝ×Space d=>z.2 j):= ((EuclideanSpace.proj j : Space d →L[ℝ] ℝ).measurable.comp measurable_snd)
      have h2:Measurable (fun z:ℝ×Space d=>2*z.1):=measurable_const.mul measurable_fst
      exact h1.neg.div h2
    · apply Measurable.mul
      · exact ((measurable_const.mul measurable_fst : Measurable (fun z:ℝ×Space d=>(4*Real.pi)*z.1)).pow_const _)
      · exact Real.continuous_exp.measurable.comp
          (((continuous_norm.measurable.comp measurable_snd).pow_const (2:ℕ)).neg.div
            (measurable_const.mul measurable_fst))
  have hW:Measurable timeWeight:=by unfold timeWeight;exact measurable_const.mul (measurable_id.pow_const _)
  exact (Complex.measurable_ofReal.comp (hW.comp measurable_fst)).mul (Complex.measurable_ofReal.comp hReal)

theorem timeKernel_slice_integrable {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t):
    Integrable (timeKernel j t):=
  (gradHeatComplex_integrable t ht j).const_mul _

theorem gradHeatReal_wider_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t) (x:Space d):
    ‖gradHeatReal t j x‖≤R245.heatDKEnvelope d t*heatReal (2*t) x:=by
  rw [gradHeatReal_eq_product t ht j,heatReal_eq_product (2*t) (by positivity),Real.norm_eq_abs]
  exact R245.heatDK_wider_bound t ht j _ 0

theorem gradHeat_real_integral_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t):
    ∫ x,‖gradHeatComplex t j x‖≤R245.heatDKEnvelope d t:=by
  calc
    _≤∫ x,R245.heatDKEnvelope d t*heatReal (2*t) x:=by
      apply integral_mono (gradHeatComplex_integrable t ht j).norm ((heatReal_integrable (d:=d) (2*t) (by positivity)).const_mul _)
      intro x
      change ‖(gradHeatReal t j x:ℂ)‖≤_
      rw [Complex.norm_real]
      exact gradHeatReal_wider_bound j ht x
    _=_:=by rw [integral_const_mul,heatReal_mass (2*t) (by positivity),mul_one]

theorem gradHeat_real_sup_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t) (x:Space d):
    ‖gradHeatComplex t j x‖≤R245.heatDKEnvelope d t*R245.heatPref d (2*t):=by
  rw [gradHeatComplex,Complex.norm_real,gradHeatReal_eq_product t ht j]
  have H:=R245.heatDK_sup_bound t ht j ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x) 0
  rw [←ofReal_norm] at H
  have hpos:0≤R245.heatDKEnvelope d t*R245.heatPref d (2*t):=by
    have h1:=R245.heatDKEnvelope_pos d ht
    have h2:=R245.heatPref_pos d (show 0<2*t by positivity)
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp H

theorem heatPref_continuousOn {d:ℕ}:ContinuousOn (R245.heatPref d) (Ioi 0):=by
  unfold R245.heatPref
  apply ContinuousOn.rpow_const (by fun_prop)
  intro t ht
  exact Or.inl (by have h:0<t:=ht;positivity)

theorem heatDKEnvelope_continuousOn {d:ℕ}:
    ContinuousOn (R245.heatDKEnvelope d) (Ioi 0):=by
  unfold R245.heatDKEnvelope
  have ht : MapsTo (fun t:ℝ=>2*t) (Ioi 0) (Ioi 0):=by
    intro t ht;have h:0<t:=ht;change 0<2*t;positivity
  have hpref2:= (heatPref_continuousOn (d:=d)).comp (show ContinuousOn (fun t:ℝ=>2*t) (Ioi 0) by fun_prop) ht
  apply ContinuousOn.mul
  · apply (heatPref_continuousOn (d:=d)).div hpref2
    intro t ht
    exact (R245.heatPref_pos d (show 0<2*t by have h:0<t:=ht;positivity)).ne'
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have h:0<t:=ht
    positivity

theorem timeWeight_continuousOn:ContinuousOn timeWeight (Ioi 0):=by
  unfold timeWeight
  exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht=>Or.inl (ne_of_gt ht)))

theorem kernelEnvelope_integrable {d:ℕ} {a b:ℝ} (ha:0<a):
    IntegrableOn (fun t=>‖timeWeight t‖*R245.heatDKEnvelope d t) (Icc a b):=by
  have H:=timeWeight_continuousOn.norm.mul (heatDKEnvelope_continuousOn (d:=d))
  have hSub:Icc a b⊆Ioi (0:ℝ):=fun t ht=>lt_of_lt_of_le ha ht.1
  exact (H.mono hSub).integrableOn_compact isCompact_Icc

theorem kernelSupEnvelope_integrable {d:ℕ} {a b:ℝ} (ha:0<a):
    IntegrableOn (fun t=>‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t))) (Icc a b):=by
  have hmap:MapsTo (fun t:ℝ=>2*t) (Ioi 0) (Ioi 0):=by
    intro t ht;have h:0<t:=ht;change 0<2*t;positivity
  have hpref2:= (heatPref_continuousOn (d:=d)).comp (show ContinuousOn (fun t:ℝ=>2*t) (Ioi 0) by fun_prop) hmap
  have H:=timeWeight_continuousOn.norm.mul ((heatDKEnvelope_continuousOn (d:=d)).mul hpref2)
  have hSub:Icc a b⊆Ioi (0:ℝ):=fun t ht=>lt_of_lt_of_le ha ht.1
  exact (H.mono hSub).integrableOn_compact isCompact_Icc

theorem timeKernel_integrable_prod {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a):
    Integrable (fun z:ℝ×Space d=>timeKernel j z.1 z.2) ((volume.restrict (Icc a b)).prod volume):=by
  apply (integrable_prod_iff (timeKernel_measurable j).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact timeKernel_slice_integrable j (lt_of_lt_of_le ha ht.1)
  · apply (kernelEnvelope_integrable (d:=d) ha).mono'
      ((timeKernel_measurable j).stronglyMeasurable.norm.integral_prod_right' (ν:=volume)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp:0<t:=lt_of_lt_of_le ha ht.1
    have hn:0≤∫ x,‖timeKernel j t x‖:=integral_nonneg (fun _=>norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    simp_rw [timeKernel,norm_mul,Complex.norm_real,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gradHeat_real_integral_bound j hp) (norm_nonneg _)

theorem truncatedKernel_integrable {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a):
    Integrable (truncatedKernel j a b):=(timeKernel_integrable_prod j ha).integral_prod_right

theorem truncatedKernel_measurable {d:ℕ} (j:Fin d) (a b:ℝ):
    Measurable (truncatedKernel j a b):=
  ((timeKernel_measurable j).stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Icc a b))).measurable

theorem truncatedKernel_sup {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a):
    ∀ x,‖truncatedKernel j a b x‖≤∫ t in Icc a b,‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t)):=by
  intro x
  unfold truncatedKernel
  apply norm_integral_le_of_norm_le (kernelSupEnvelope_integrable (d:=d) ha)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [timeKernel,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound j (lt_of_lt_of_le ha ht.1) x) (norm_nonneg _)

theorem truncatedKernel_fourier {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a) (ξ:Space d):
    𝓕 (truncatedKernel j a b) ξ=truncatedMultiplier j (Icc a b) ξ:=by
  let p:Space d→ℂ:=fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hp:∀ x,‖p x‖=1:=by intro x;unfold p;rw [Complex.norm_exp];simp
  have hpM:Measurable p:=by unfold p;fun_prop
  have HP:Integrable (fun z:ℝ×Space d=>p z.2*timeKernel j z.1 z.2) ((volume.restrict (Icc a b)).prod volume):=
    (timeKernel_integrable_prod j ha).bdd_mul (hpM.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z=> (hp z.2).le)
  rw [Real.fourier_eq']
  change (∫ x,p x*(∫ t in Icc a b,timeKernel j t x))=_
  simp_rw [←integral_const_mul]
  rw [←integral_integral_swap HP]
  have he:∀ t∈Icc a b,(∫ x,p x*timeKernel j t x)=
      (-(Real.sqrt Real.pi)⁻¹*(2*Real.pi)*Complex.I*(ξ j:ℂ)) *
      (heatClock (clockRate ξ) t:ℂ):=by
    intro t ht
    have ht0:0<t:=lt_of_lt_of_le ha ht.1
    unfold timeKernel
    simp_rw [show ∀ x,p x*((timeWeight t:ℂ)*gradHeatComplex t j x)=
      (timeWeight t:ℂ)*(p x*gradHeatComplex t j x) from fun x=>by ring,integral_const_mul]
    have H:𝓕 (gradHeatComplex t j) ξ=∫ x,p x*gradHeatComplex t j x:=by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul,p,Real.fourierChar_apply]
    rw [←H,gradHeatComplex_fourier t ht0 j ξ]
    unfold heatClock clockRate timeWeight
    push_cast
    rw [show -(4*(Real.pi:ℂ)^2*(‖ξ‖:ℂ)^2*(t:ℂ))= -4*(Real.pi:ℂ)^2*(t:ℂ)*(‖ξ‖:ℂ)^2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul]
  have HH:(∫ t in Icc a b, (heatClock (clockRate ξ) t:ℂ))=((∫ t in Icc a b, heatClock (clockRate ξ) t:ℝ):ℂ):=integral_complex_ofReal
  rw [HH]
  unfold truncatedMultiplier multiplier clockTheta clockFactor
  by_cases hz:ξ=0
  · simp [hz]
  · have hn:‖ξ‖≠0:=norm_ne_zero_iff.mpr hz
    push_cast
    have H:(↑‖ξ‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hn
    field_simp [H,show (↑(Real.sqrt Real.pi):ℂ)≠0 from Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
    <;> ring

theorem truncatedKernel_fourier_norm_le {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a) (ξ:Space d):
    ‖𝓕 (truncatedKernel j a b) ξ‖≤1:=by
  rw [truncatedKernel_fourier j ha]
  exact truncatedMultiplier_norm_le j measurableSet_Icc (fun t ht=>lt_of_lt_of_le ha ht.1) ξ

theorem physical_clockTruncatedRiesz {d:ℕ} (j:Fin d) (n:ℕ) {f:Space d→ℂ}
    (hf:Integrable f) (hfM:Measurable f) (hf2:MemLp f 2 volume):
    ∃ hconv:MemLp (convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f) 2 volume,
      hconv.toLp _=clockTruncatedRiesz j n (hf2.toLp f):=by
  let a:ℝ:=1/((n:ℝ)+1)
  let b:ℝ:=(n:ℝ)+1
  have ha:0<a:=by dsimp [a];positivity
  obtain ⟨hconv,H⟩:=actual_convolution_eq_multiplier
    (truncatedKernel_integrable j (b:=b) ha) (truncatedKernel_measurable j a b)
    hf hfM hf2 (truncatedKernel_sup j (b:=b) ha) (truncatedKernel_fourier_norm_le j (b:=b) ha)
  refine ⟨hconv,H.trans ?_⟩
  apply congrArg (R493.actualFourierL2 d).symm
  apply Lp.ext
  filter_upwards [frequencyMultiply_ae (𝓕 (truncatedKernel j a b)) _ _ (R493.actualFourierL2 d (hf2.toLp f)),
    frequencyMultiply_ae (truncatedMultiplier j (clockWindow n)) _ _ (R493.actualFourierL2 d (hf2.toLp f))] with ξ h1 h2
  rw [h1,h2,truncatedKernel_fourier j ha]
  rfl

end
end R248.Actual

end

/-! ## R248.ActualClassicalKernel -/

@[expose] public section

/-! Exact positive-time integral of the true heat derivative off the
origin, yielding the manuscript's classical Riesz normalization. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def inverseGammaClock (a r t:ℝ):ℝ:=t^(-a-1)*Real.exp (-r/t)

theorem inverseGamma_change (a r:ℝ) {t:ℝ} (ht:0<t):
    t^((-1:ℝ)-1) • ((t^(-1:ℝ))^(a-1)*Real.exp (-(r*t^(-1:ℝ))))=
      inverseGammaClock a r t:=by
  unfold inverseGammaClock
  rw [smul_eq_mul,←mul_assoc,←Real.rpow_mul ht.le,←Real.rpow_add ht,
    show (-1:ℝ)-1+(-1)*(a-1)=-a-1 by ring,Real.rpow_neg_one]
  congr 1
  congr 1
  ring

theorem inverseGamma_integrable {a r:ℝ} (ha:0<a) (hr:0<r):
    IntegrableOn (inverseGammaClock a r) (Ioi 0):=by
  have H:=(integrableOn_Ioi_comp_rpow_iff' (fun t=>t^(a-1)*Real.exp (-(r*t))) (p:= -1) (by norm_num)).mpr
    (gamma_scaled_integrable ha hr)
  exact (integrableOn_congr_fun (fun t ht=>inverseGamma_change a r ht) measurableSet_Ioi).mp H

theorem inverseGamma_integral {a r:ℝ} (ha:0<a) (hr:0<r):
    ∫ t in Ioi 0,inverseGammaClock a r t=(1/r)^a*Real.Gamma a:=by
  rw [←Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr,
    ←integral_comp_rpow_Ioi (fun t=>t^(a-1)*Real.exp (-(r*t))) (p:= -1) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [abs_neg,abs_one,one_mul]
  exact (inverseGamma_change a r ht).symm

def classicalKernel {d:ℕ} (j:Fin d) (x:Space d):ℂ:=
  ((Real.Gamma (((d:ℝ)+1)/2) / Real.pi^(((d:ℝ)+1)/2)) * x j / ‖x‖^(d+1):ℝ)

def spatialFactor {d:ℕ} (j:Fin d) (x:Space d):ℝ:=
  x j/(2*Real.sqrt Real.pi)*(4*Real.pi)^(-(d:ℝ)/2)

theorem timeKernel_inverseGamma {d:ℕ} (j:Fin d) (x:Space d) {t:ℝ} (ht:0<t):
    timeKernel j t x=((spatialFactor j x*inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4) t:ℝ):ℂ):=by
  unfold timeKernel timeWeight gradHeatComplex gradHeatReal heatReal spatialFactor inverseGammaClock
  rw [←Complex.ofReal_mul]
  rw [Complex.ofReal_inj]
  have hp:0<4*Real.pi:=by positivity
  rw [Real.mul_rpow hp.le ht.le]
  have he: -‖x‖^2/(4*t)= -(‖x‖^2/4)/t:=by ring
  rw [he]
  have hpow:t^(-(((d:ℝ)+1)/2)-1)= t^(-(1:ℝ)/2)*t^(-(d:ℝ)/2)*t⁻¹:=by
    rw [←Real.rpow_neg_one,←Real.rpow_add ht,←Real.rpow_add ht]
    congr 1
    ring
  rw [hpow]
  ring

theorem spatialFactor_gamma_identity {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    spatialFactor j x * ((1/(‖x‖^2/4))^(((d:ℝ)+1)/2)*Real.Gamma (((d:ℝ)+1)/2))=
      (Real.Gamma (((d:ℝ)+1)/2)/Real.pi^(((d:ℝ)+1)/2))*x j/‖x‖^(d+1):=by
  let a:ℝ:=((d:ℝ)+1)/2
  let b:ℝ:=(d:ℝ)/2
  have ha:a=b+1/2:=by dsimp [a,b];ring
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  have hp:0<Real.pi:=Real.pi_pos
  have hfour:0<(4:ℝ):=by norm_num
  have hpow:(‖x‖^2)^a=‖x‖^(d+1):=by
    rw [←Real.rpow_natCast_mul hn.le,←Real.rpow_natCast]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hA:(1/(‖x‖^2/4))^a=(4:ℝ)^a/‖x‖^(d+1):=by
    rw [show 1/(‖x‖^2/4)=4/‖x‖^2 by ring,Real.div_rpow (by norm_num) (sq_nonneg _),hpow]
  have hB:(4:ℝ)^a=2*(4:ℝ)^b:=by
    rw [ha,Real.rpow_add (by norm_num),←Real.sqrt_eq_rpow]
    have hs : Real.sqrt 4=2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    ring
  have hC:Real.pi^a=Real.sqrt Real.pi*Real.pi^b:=by
    rw [ha,Real.rpow_add hp,←Real.sqrt_eq_rpow,mul_comm]
  change spatialFactor j x*((1/(‖x‖^2/4))^a*Real.Gamma a)=(Real.Gamma a/Real.pi^a)*x j/‖x‖^(d+1)
  rw [hA,hB,hC]
  unfold spatialFactor
  rw [show -(d:ℝ)/2 = -b by dsimp [b];ring]
  rw [Real.rpow_neg (by positivity),Real.mul_rpow hfour.le hp.le]
  field_simp [ne_of_gt hn,ne_of_gt (Real.sqrt_pos.mpr hp),ne_of_gt (Real.rpow_pos_of_pos hp b),ne_of_gt (Real.rpow_pos_of_pos hfour b)]
  try ring

theorem timeKernel_integrable_positive {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    IntegrableOn (fun t=>timeKernel j t x) (Ioi 0):=by
  have hI:IntegrableOn (inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4)) (Ioi 0):=
    inverseGamma_integrable (by positivity) (by have :=norm_pos_iff.mpr hx;positivity)
  apply ((hI.const_mul (spatialFactor j x)).ofReal).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (timeKernel_inverseGamma j x ht).symm

theorem timeKernel_integral_classical {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    ∫ t in Ioi 0,timeKernel j t x=classicalKernel j x:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht=>timeKernel_inverseGamma j x ht),integral_complex_ofReal,
    integral_const_mul,inverseGamma_integral (by positivity) (by have :=norm_pos_iff.mpr hx;positivity),
    spatialFactor_gamma_identity j x hx]
  rfl

theorem truncatedKernel_tendsto_classical {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    Tendsto (fun (n:ℕ)=>truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1) x) atTop (𝓝 (classicalKernel j x)):=by
  have H:=tendsto_setIntegral_of_monotone (s:=clockWindow) (μ:=volume) (f:=fun t=>timeKernel j t x)
    (fun _=>measurableSet_Icc) clockWindow_mono (by rw [clockWindow_iUnion];exact timeKernel_integrable_positive j x hx)
  rw [clockWindow_iUnion,timeKernel_integral_classical j x hx] at H
  exact H

theorem truncatedKernel_norm_le_classical {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a) (x:Space d) (hx:x≠0):
    ‖truncatedKernel j a b x‖≤‖classicalKernel j x‖:=by
  have htpos:∀ t∈Icc a b,0<t:=fun t ht=>lt_of_lt_of_le ha ht.1
  have hI:IntegrableOn (inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4)) (Ioi 0):=
    inverseGamma_integrable (by positivity) (by have :=norm_pos_iff.mpr hx;positivity)
  have hN:∀ {t:ℝ},0<t→0 ≤ inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4) t:=by
    intro t ht;unfold inverseGammaClock;positivity
  rw [truncatedKernel,setIntegral_congr_fun measurableSet_Icc (fun t ht=>timeKernel_inverseGamma j x (htpos t ht)),
    integral_complex_ofReal,integral_const_mul,Complex.norm_real,norm_mul,
    ←timeKernel_integral_classical j x hx,setIntegral_congr_fun measurableSet_Ioi (fun t ht=>timeKernel_inverseGamma j x ht),
    integral_complex_ofReal,integral_const_mul,Complex.norm_real,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hN (htpos t ht)),
    abs_of_nonneg (by apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact hN ht)]
  exact setIntegral_mono_set hI (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact hN ht)
    (Eventually.of_forall htpos)

end
end R248.Actual

end

/-! ## R248.ActualExteriorKernel -/

@[expose] public section

/-! The actual L² Riesz transform equals the ordinary classical kernel
integral almost everywhere off any closed support with positive margin.
This is not a principal-value theorem on the support. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def rieszConstant (d:ℕ):ℝ:=Real.Gamma (((d:ℝ)+1)/2)/Real.pi^(((d:ℝ)+1)/2)

theorem rieszConstant_pos (d:ℕ):0<rieszConstant d:=by unfold rieszConstant;positivity

theorem classicalKernel_measurable {d:ℕ} (j:Fin d):Measurable (classicalKernel j):=by
  apply Complex.measurable_ofReal.comp
  exact (measurable_const.mul ((EuclideanSpace.proj j : Space d→L[ℝ] ℝ).measurable)).div
    (continuous_norm.measurable.pow_const (d+1))

theorem classicalKernel_norm_bound {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    ‖classicalKernel j x‖ ≤ rieszConstant d / ‖x‖^d:=by
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  unfold classicalKernel
  change ‖((rieszConstant d*x j/‖x‖^(d+1):ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos (rieszConstant_pos d),abs_of_nonneg (pow_nonneg (norm_nonneg x) _)]
  have H:|x j|≤‖x‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  calc
    _≤rieszConstant d*‖x‖/‖x‖^(d+1):= div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left H (rieszConstant_pos d).le) (pow_nonneg (norm_nonneg x) _)
    _=_:=by rw [pow_succ];field_simp [hn.ne'] <;> ring

theorem classicalKernel_far_norm {d:ℕ} (j:Fin d) (x:Space d) {δ:ℝ} (hδ:0<δ) (h:δ≤‖x‖):
    ‖classicalKernel j x‖ ≤ rieszConstant d / δ^d:=by
  have hx:x≠0:=norm_pos_iff.mp (lt_of_lt_of_le hδ h)
  exact (classicalKernel_norm_bound j x hx).trans
    (div_le_div_of_nonneg_left (rieszConstant_pos d).le (pow_pos hδ _) (pow_le_pow_left₀ hδ.le h _))

theorem convolution_commute_source {d:ℕ} (k f:Space d→ℂ) (x:Space d):
    convolution k f x=∫ y,k (x-y)*f y:=by
  unfold convolution
  have H:=integral_sub_left_eq_self (fun y:Space d=>k (x-y)*f y) volume x
  simpa only [sub_sub_cancel] using H

theorem physical_clock_pointwise_tendsto {d:ℕ} (j:Fin d) {f:Space d→ℂ}
    (hf:Integrable f) (hfM:Measurable f) (x:Space d) {δ:ℝ} (hδ:0<δ)
    (hsep:∀ y,f y≠0→δ≤‖x-y‖):
    Tendsto (fun (n:ℕ)=>convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f x)
      atTop (𝓝 (convolution (classicalKernel j) f x)):=by
  simp_rw [convolution_commute_source]
  refine tendsto_integral_of_dominated_convergence (fun y=>rieszConstant d / δ^d*‖f y‖)
    (fun n=>((truncatedKernel_measurable j _ _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hfM.aestronglyMeasurable)
    (hf.norm.const_mul _) ?_ ?_
  · intro n
    filter_upwards with y
    by_cases hy:f y=0
    · simp [hy]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hxy:x-y≠0:=norm_pos_iff.mp (lt_of_lt_of_le hδ (hsep y hy))
      exact (truncatedKernel_norm_le_classical j (by positivity) (x-y) hxy).trans
        (classicalKernel_far_norm j (x-y) hδ (hsep y hy))
  · filter_upwards with y
    by_cases hy:f y=0
    · simp [hy]
    · exact (truncatedKernel_tendsto_classical j (x-y) (norm_pos_iff.mp (lt_of_lt_of_le hδ (hsep y hy)))).mul tendsto_const_nhds

theorem riesz_ae_classical_off_support {d:ℕ} (j:Fin d) {f:Space d→ℂ} (hf:Integrable f)
    (hfM:Measurable f) (hf2:MemLp f 2 volume):
    ∀ᵐ x ∂(volume:Measure (Space d)), (∃ δ:ℝ,0<δ ∧ ∀ y,f y≠0→δ≤‖x-y‖) →
      riesz j (hf2.toLp f) x=convolution (classicalKernel j) f x:=by
  let F:=hf2.toLp f
  have H:=tendstoInMeasure_of_tendsto_Lp (clockTruncatedRiesz_tendsto j F)
  obtain ⟨ns,hns,hAE⟩:=H.exists_seq_tendsto_ae
  have hConv:∀ n,clockTruncatedRiesz j n F =ᵐ[volume]
      convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f:=by
    intro n
    obtain ⟨hconv, he⟩:=physical_clockTruncatedRiesz j n hf hfM hf2
    rw [←he]
    exact hconv.coeFn_toLp
  have hall:∀ᵐ x ∂(volume:Measure (Space d)), ∀ n,clockTruncatedRiesz j n F x=
      convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f x:=by
    rw [ae_all_iff];exact hConv
  filter_upwards [hAE,hall] with x hx hEq
  rintro ⟨δ,hδ,hs⟩
  have hH:= (physical_clock_pointwise_tendsto j hf hfM x hδ hs).comp hns.tendsto_atTop
  change Tendsto (fun n=>convolution (truncatedKernel j (1/((ns n:ℝ)+1)) ((ns n:ℝ)+1)) f x)
    atTop (𝓝 (convolution (classicalKernel j) f x)) at hH
  simp_rw [←hEq] at hH
  exact tendsto_nhds_unique hx hH

end
end R248.Actual

end

/-! ## R248.ActualKernelDecay -/

@[expose] public section

/-! Genuine kernel difference decay at infinity, and integrable radial
majorant with the exact dimension exponent. The constants here are only
used for the definition of L∞→BMO modulo constants, not the sharp bound. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def kernelDecayConstant (d:ℕ):ℝ:=rieszConstant d*(2:ℝ)^(d+1)*(1+(d+1:ℝ)*(2:ℝ)^d)

theorem classicalKernel_difference_decay {d:ℕ} (j:Fin d) (x y:Space d)
    (hy:y≠0) (hfar:2*‖x‖≤‖y‖):
    ‖classicalKernel j (x-y)-classicalKernel j (-y)‖≤
      kernelDecayConstant d*‖x‖/‖y‖^(d+1):=by
  let R:=‖y‖
  let r:=‖x-y‖
  let n:=d+1
  have hR:0<R:=norm_pos_iff.mpr hy
  have hlow:R/2≤r:=by dsimp [R,r];have H:=norm_sub_norm_le y x;rw [norm_sub_rev] at H;linarith
  have hr:0<r:=lt_of_lt_of_le (by positivity) hlow
  have hu:r≤2*R:=by dsimp [R,r];have H:=norm_sub_le x y;linarith
  have hdiff:|R-r|≤‖x‖:=by
    apply abs_le.mpr
    constructor
    · dsimp [R,r];linarith [norm_sub_le x y]
    · dsimp [R,r];have h:=norm_sub_norm_le y x;rw [norm_sub_rev] at h;linarith
  have hj:|x j|≤‖x‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hjy:|y j|≤R:=by simpa [R,Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have hpow:|R^n-r^n|≤‖x‖*(n:ℝ)*(2*R)^d:=by
    have H:=abs_pow_sub_pow_le (a:=R) (b:=r) (n:=n)
    rw [abs_of_pos hR,abs_of_pos hr] at H
    apply H.trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _)
    · rw [show n-1=d by simp [n]]
      exact pow_le_pow_left₀ (le_trans hR.le (le_max_left R r)) (max_le (by linarith) hu) _
    · positivity
    · positivity
  have hden:(R/2)^n≤r^n:=pow_le_pow_left₀ (by positivity) hlow _
  have hdenpos:0<(R/2)^n:=by positivity
  have hn:0<R^n:=by positivity
  have hrn:0<r^n:=by positivity
  have hdiffEq:classicalKernel j (x-y)-classicalKernel j (-y)=
      ((rieszConstant d*(x j/r^n - y j*(R^n-r^n)/(r^n*R^n)):ℝ):ℂ):=by
    simp only [classicalKernel,PiLp.sub_apply,PiLp.neg_apply,norm_neg]
    change ((rieszConstant d*(x j-y j)/r^n:ℝ):ℂ)-((rieszConstant d*(-y j)/R^n:ℝ):ℂ)=_
    rw [←Complex.ofReal_sub,Complex.ofReal_inj]
    field_simp [hrn.ne',hn.ne']
    ring
  rw [hdiffEq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (rieszConstant_pos d)]
  calc
    _≤rieszConstant d*(|x j/r^n|+|y j*(R^n-r^n)/(r^n*R^n)|):=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (rieszConstant_pos d).le
    _≤rieszConstant d*(‖x‖/(R/2)^n + R*(‖x‖*(n:ℝ)*(2*R)^d)/((R/2)^n*R^n)):=by
      apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos d).le
      rw [abs_div,abs_div,abs_mul,abs_of_pos hrn,abs_of_pos (mul_pos hrn hn)]
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hj hrn.le).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) hdenpos hden)
      · apply (div_le_div_of_nonneg_right (mul_le_mul hjy hpow (abs_nonneg _) hR.le) (mul_nonneg hrn.le hn.le)).trans
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hdenpos hn) (mul_le_mul_of_nonneg_right hden hn.le)
    _=_:=by
      unfold kernelDecayConstant
      rw [←Nat.cast_succ]
      change _=rieszConstant d*2^n*(1+(n:ℝ)*2^d)*‖x‖/R^n
      rw [div_pow,mul_pow,show R^n=R^d*R by simp [n,pow_succ]]
      field_simp [hR.ne']
      try ring

def radialTail (d:ℕ) (r:ℝ):ℝ:=(Ioi (1:ℝ)).indicator (fun r=>r^(-(d:ℝ)-1)) r

theorem radialTail_measurable (d:ℕ):Measurable (radialTail d):=by
  unfold radialTail
  exact (measurable_id.pow_const _).indicator measurableSet_Ioi

theorem radialTail_integrable {d:ℕ} (hd:0<d):
    Integrable (fun y:Space d=>radialTail d ‖y‖):=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ:Measure (Space d):=volume
  let ν:=Measure.volumeIoiPow (d-1)
  let g:Ioi (0:ℝ)→ℝ:=fun r=>radialTail d r.1
  have hg:Integrable g ν:=by
    unfold ν Measure.volumeIoiPow
    apply (integrable_withDensity_iff_integrable_smul' (E:=ℝ)
      (f:=fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1)))
      (by fun_prop) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
    have HI:IntegrableOn (fun t:ℝ=>t^(-2:ℝ)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have HI':IntegrableOn ((Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ))) (Ioi 0):=by
      rw [←integrable_indicator_iff measurableSet_Ioi,Set.indicator_indicator]
      have he:Ioi (0:ℝ)∩Ioi 1=Ioi 1:=inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))
      rw [he,integrable_indicator_iff measurableSet_Ioi]
      exact HI
    have Hcomp:Integrable (fun r:Ioi (0:ℝ)=>(Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ)) r.1) (μ:=volume.comap Subtype.val):=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp HI'
    apply Hcomp.congr
    filter_upwards with r
    have hp:0<r.1:=r.property
    change (Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ)) r.1=
      (ENNReal.ofReal (r.1^(d-1))).toReal • g r
    rw [ENNReal.toReal_ofReal (pow_nonneg hp.le _),smul_eq_mul]
    by_cases hr:r.1∈Ioi (1:ℝ)
    · simp only [Set.indicator_of_mem hr,g,radialTail]
      rw [←Real.rpow_natCast,←Real.rpow_add hp]
      congr 1
      rw [Nat.cast_sub (by omega : 1≤d)]
      ring
    · simp [g,radialTail,Set.indicator_of_notMem hr]
  have Hprod:Integrable (fun z:sphere (0:Space d) 1 × Ioi (0:ℝ)=>g z.2)
      (μ.toSphere.prod ν):=by
    apply (integrable_prod_iff' ((radialTail_measurable d).comp (measurable_subtype_coe.comp measurable_snd)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with r
      change Integrable (fun _ : sphere (0:Space d) 1=>g r) μ.toSphere
      exact integrable_const _
    · change Integrable (fun r=>∫ _ : sphere (0:Space d) 1, ‖g r‖ ∂μ.toSphere) ν
      simp_rw [integral_const,smul_eq_mul]
      exact hg.norm.const_mul _
  have Hpres:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at Hpres
  have H:= (Hpres.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr Hprod
  have Hsub:Integrable (fun y:({(0:Space d)}ᶜ:Set (Space d))=>radialTail d ‖y.1‖)
      (μ.comap Subtype.val):=by
    convert H using 1
    funext y
    simp only [Function.comp_def,homeomorphUnitSphereProd_apply_snd_coe,g]
  have Hrest:IntegrableOn (fun y:Space d=>radialTail d ‖y‖) ({0}ᶜ:Set (Space d)) μ:=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mpr Hsub
  simpa [IntegrableOn,μ,restrict_compl_singleton] using Hrest

end
end R248.Actual

end

/-! ## R248.ActualSphereMeasure -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
noncomputable section

abbrev UnitSphere (d:ℕ) := sphere (0:Space d) 1
def sphereSurface (d:ℕ) : Measure (UnitSphere d) := (volume : Measure (Space d)).toSphere
def sphereArea (d:ℕ) : ℝ := (sphereSurface d).real univ
def sphereProb (d:ℕ) : Measure (UnitSphere d) :=
  ((sphereSurface d) univ)⁻¹ • sphereSurface d

instance (d:ℕ) : IsFiniteMeasure (sphereSurface d) := by unfold sphereSurface; infer_instance
lemma sphereArea_eq (d:ℕ) :
    sphereArea d = (d:ℝ)*volume.real (ball (0:Space d) 1) := by
  unfold sphereArea sphereSurface
  rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]

lemma sphereMass_eq (d:ℕ) :
    sphereSurface d univ = (d:ℝ≥0∞)*volume (ball (0:Space d) 1) := by
  unfold sphereSurface
  rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]

lemma sphereMass_pos {d:ℕ} (hd:0<d) : 0<sphereSurface d univ := by
  rw [sphereMass_eq]
  exact ENNReal.mul_pos (by exact_mod_cast hd.ne') (measure_ball_pos volume (0:Space d) one_pos).ne'
lemma sphereMass_ne_top (d:ℕ) : sphereSurface d univ ≠ ∞ := (measure_lt_top _ _).ne
lemma sphereArea_pos {d:ℕ} (hd:0<d) : 0<sphereArea d := by
  unfold sphereArea Measure.real
  exact ENNReal.toReal_pos (sphereMass_pos hd).ne' (sphereMass_ne_top d)

lemma sphereProb_univ {d:ℕ} (hd:0<d) : sphereProb d univ = 1 := by
  unfold sphereProb
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (sphereMass_pos hd).ne' (sphereMass_ne_top d)]
lemma sphereProb_probability {d:ℕ} (hd:0<d) : IsProbabilityMeasure (sphereProb d) :=
  ⟨sphereProb_univ hd⟩

lemma sphereSurface_integral_eq {d:ℕ} (hd:0<d) (f:UnitSphere d→ℝ) :
    (∫ u,f u ∂sphereSurface d) = sphereArea d * ∫ u,f u ∂sphereProb d := by
  unfold sphereProb
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (∫ u,f u ∂sphereSurface d) = sphereArea d * ((sphereArea d)⁻¹ * ∫ u,f u ∂sphereSurface d)
  rw [←mul_assoc,mul_inv_cancel₀ (sphereArea_pos hd).ne',one_mul]

lemma sphere_unit_norm {d:ℕ} (u:UnitSphere d) : ‖(u:Space d)‖=1 :=
  mem_sphere_zero_iff_norm.mp u.property

lemma sphere_polar_integral {d:ℕ} (hd:0<d) {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f:Space d→F} (hf:Integrable f volume) :
    (∫ x,f x) =
      ∫ u,∫ r:Ioi (0:ℝ),f (r.1 • (u:Space d)) ∂Measure.volumeIoiPow (d-1) ∂sphereSurface d := by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→F := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  calc
    _ = ∫ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p,g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _ = _ := integral_prod _ hG

lemma sphere_volume_gamma {d:ℕ} (hd:0<d) :
    volume.real (ball (0:Space d) 1) =
      (Real.sqrt Real.pi)^d / Real.Gamma ((d:ℝ)/2+1) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [Measure.real,EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le

lemma sphereArea_gamma {d:ℕ} (hd:0<d):
    sphereArea d=2*(Real.sqrt Real.pi)^d/Real.Gamma ((d:ℝ)/2) := by
  rw [sphereArea_eq,sphere_volume_gamma hd,Real.Gamma_add_one (by positivity)]
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hG := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  field_simp [hdR.ne',hG.ne']
  try ring

def sphereRieszConstant (d:ℕ) : ℝ := sphereArea d*rieszConstant d/((d:ℝ)-1)
lemma sphereRieszConstant_gamma {d:ℕ} (hd:2≤d):
    sphereRieszConstant d =
      Real.Gamma (((d:ℝ)-1)/2)/(Real.sqrt Real.pi*Real.Gamma ((d:ℝ)/2)) := by
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have h1 : 0<((d:ℝ)-1)/2 := by linarith
  have h2 : 0<(d:ℝ)/2 := by linarith
  rw [sphereRieszConstant,sphereArea_gamma (by omega),rieszConstant,
    show ((d:ℝ)+1)/2=((d:ℝ)-1)/2+1 by ring,Real.Gamma_add_one h1.ne']
  have hp : Real.pi^(((d:ℝ)-1)/2+1) = (Real.sqrt Real.pi)^d * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul Real.pi_pos.le,← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  rw [hp]
  have hg := Real.Gamma_pos_of_pos h2
  have hp' := Real.sqrt_pos_of_pos Real.pi_pos
  field_simp [hg.ne',hp'.ne',show (d:ℝ)-1≠0 by linarith]
  try ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereDifferential -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset
open scoped RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereAxis {d:ℕ} (i:Fin d) : Space d := EuclideanSpace.single i 1
def spherePartial {d:ℕ} (f:Space d→ℝ) (i:Fin d) (x:Space d) :=
  fderiv ℝ f x (sphereAxis i)
def sphereGradient {d:ℕ} (f:Space d→ℝ) (x:Space d) : Space d :=
  (WithLp.equiv 2 (Fin d→ℝ)).symm (fun i=>spherePartial f i x)
def sphereLaplacian {d:ℕ} (f:Space d→ℝ) (x:Space d) : ℝ :=
  ∑ i:Fin d,spherePartial (spherePartial f i) i x
def sphereDivergence {d:ℕ} (F:Space d→Space d) (x:Space d) : ℝ :=
  ∑ i:Fin d,spherePartial (fun y=>F y i) i x

lemma sphereAxis_apply {d:ℕ} (i j:Fin d): sphereAxis i j=if j=i then 1 else 0 := by
  simp [sphereAxis,PiLp.single_apply]
lemma sphereAxis_norm {d:ℕ} (i:Fin d): ‖sphereAxis i‖=1 := by simp [sphereAxis]
lemma sphereGradient_apply {d:ℕ} (f:Space d→ℝ) (x:Space d) (i:Fin d):
    sphereGradient f x i=spherePartial f i x := rfl
lemma sphere_fderiv_sum {d:ℕ} (f:Space d→ℝ) (x v:Space d):
    fderiv ℝ f x v=∑ i:Fin d,v i*spherePartial f i x := by
  have he: v=∑ i:Fin d,v i • sphereAxis i := by
    simpa [sphereAxis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [he]
  rw [map_sum]
  simp [spherePartial,map_smul,smul_eq_mul]
lemma sphere_fderiv_inner {d:ℕ} (f:Space d→ℝ) (x v:Space d):
    fderiv ℝ f x v = ⟪sphereGradient f x, v⟫_ℝ := by
  rw [sphere_fderiv_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sphereGradient_apply,real_inner_comm,RCLike.inner_apply]
  simp [mul_comm]

lemma spherePartial_mul {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y*g y) i x=spherePartial f i x*g x+f x*spherePartial g i x := by
  have h:=(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold spherePartial
  change fderiv ℝ (f*g) x (sphereAxis i)=_
  rw [h]
  simp [mul_comm,add_comm]
lemma spherePartial_add {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y+g y) i x=spherePartial f i x+spherePartial g i x := by
  unfold spherePartial
  change fderiv ℝ (f+g) x (sphereAxis i)=_
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl
lemma spherePartial_sub {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y-g y) i x=spherePartial f i x-spherePartial g i x := by
  unfold spherePartial
  change fderiv ℝ (f-g) x (sphereAxis i)=_
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl
lemma spherePartial_const_mul {d:ℕ} {f:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (c:ℝ) (i:Fin d):spherePartial (fun y=>c*f y) i x=c*spherePartial f i x := by
  unfold spherePartial
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

lemma spherePartial_contDiff {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f) (i:Fin d):
    ContDiff ℝ ⊤ (spherePartial f i) := by
  unfold spherePartial
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma sphereLaplacian_contDiff {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f):
    ContDiff ℝ ⊤ (sphereLaplacian f) := by
  unfold sphereLaplacian
  exact ContDiff.sum (fun i hi=>(spherePartial_contDiff (spherePartial_contDiff hf i) i))

lemma sphere_coord_proj_differentiable {d:ℕ} (i:Fin d):
    Differentiable ℝ (fun x:Space d=>x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).differentiable
lemma sphere_coord_proj_contDiff {d:ℕ} (i:Fin d) {n:WithTop ℕ∞} :
    ContDiff ℝ n (fun x:Space d=>x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff
lemma spherePartial_coord {d:ℕ} (i j:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>x j) i x=if j=i then 1 else 0 := by
  unfold spherePartial
  rw [show fderiv ℝ (fun x:Space d=>x j) x=EuclideanSpace.proj (𝕜:=ℝ) j from
    (EuclideanSpace.proj (𝕜:=ℝ) j).fderiv]
  exact sphereAxis_apply i j

/-- Genuine whole-space directional derivative integrates to zero for C¹
compactly supported scalar functions. Use the actual Lipschitz integration
by parts lemma with the constant-one test, not a boundary axiom. -/
theorem sphere_integral_partial_zero {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 1 f)
    (hcomp:HasCompactSupport f) (i:Fin d):
    (∫ x,spherePartial f i x)=0 := by
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hcomp hf (by norm_num)
  have hconst : LipschitzWith 0 (fun _:Space d=>(1:ℝ)):=LipschitzWith.const _
  have H:=LipschitzWith.integral_lineDeriv_mul_eq (μ:=volume) hconst hC hcomp (-sphereAxis i)
  have hzero (x:Space d):lineDeriv ℝ (fun _:Space d=>(1:ℝ)) x (-sphereAxis i)=0 := by
    rw [(differentiableAt_const (c:=(1:ℝ))).lineDeriv_eq_fderiv]
    simp
  simp_rw [hzero,zero_mul,integral_zero,neg_neg,mul_one] at H
  suffices (∫ x,lineDeriv ℝ f x (sphereAxis i))=∫ x,spherePartial f i x by rw [←this];exact H.symm
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=> (hf.differentiable (by norm_num) x).lineDeriv_eq_fderiv)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereCutoff -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def sphereCutArg {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ := (R^2+ε-‖x‖^2)/ε
def sphereCut {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ := Real.smoothTransition (sphereCutArg R ε x)
def sphereCutSlope {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ :=
  (2/ε)*deriv Real.smoothTransition (sphereCutArg R ε x)

lemma sphereCut_contDiff {d:ℕ} (R ε:ℝ) {n:ℕ∞} :
    ContDiff ℝ n (sphereCut (d:=d) R ε) := by
  unfold sphereCut sphereCutArg
  have hn : ContDiff ℝ n (fun x:Space d=>‖x‖^2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff (n:=n)).comp ((contDiff_const.sub hn).div_const ε)

lemma sphereCut_range {d:ℕ} (R ε:ℝ) (x:Space d):
    0 ≤ sphereCut R ε x ∧ sphereCut R ε x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma sphereCut_one {d:ℕ} {R ε:ℝ} (hR:0<R) (he:0<ε) (x:Space d) (hx:‖x‖≤R) :
    sphereCut R ε x=1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold sphereCutArg
  rw [le_div_iff₀ he,one_mul]
  nlinarith [sq_le_sq₀ (norm_nonneg x) hR.le |>.mpr hx]
lemma sphereCut_zero {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:R^2+ε≤‖x‖^2):
    sphereCut R ε x=0 := by
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le)

lemma smoothTransition_deriv_zero_of_lt {t:ℝ} (ht:t<0) : deriv Real.smoothTransition t=0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _=>0 := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact Real.smoothTransition.zero_of_nonpos hx.le
  exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h).deriv
lemma smoothTransition_deriv_zero_of_gt {t:ℝ} (ht:1<t) : deriv Real.smoothTransition t=0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _=>1 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq h).deriv
lemma smoothTransition_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl

lemma sphereCutSlope_cont {d:ℕ} (R ε:ℝ) : Continuous (sphereCutSlope (d:=d) R ε) := by
  unfold sphereCutSlope sphereCutArg
  exact continuous_const.mul (smoothTransition_deriv_cont.comp
    ((continuous_const.sub (continuous_norm.pow _)).div_const _))
lemma sphereCutSlope_zero_outer {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:R^2+ε<‖x‖^2):
    sphereCutSlope R ε x=0 := by
  unfold sphereCutSlope sphereCutArg
  rw [smoothTransition_deriv_zero_of_lt (div_neg_of_neg_of_pos (sub_neg.mpr hx) he),mul_zero]
lemma sphereCutSlope_zero_inner {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:‖x‖^2<R^2):
    sphereCutSlope R ε x=0 := by
  unfold sphereCutSlope sphereCutArg
  rw [smoothTransition_deriv_zero_of_gt (by rw [lt_div_iff₀ he]; linarith),mul_zero]

lemma sphereCut_hasCompactSupport {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε):
    HasCompactSupport (sphereCut (d:=d) R ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) (Real.sqrt (R^2+ε)))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  by_contra! h
  have hs : R^2+ε<‖x‖^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr h
    rwa [Real.sq_sqrt (by positivity)] at hh
  exact hx (sphereCut_zero he x hs.le)

lemma sphereCutSlope_hasCompactSupport {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε):
    HasCompactSupport (sphereCutSlope (d:=d) R ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) (Real.sqrt (R^2+ε)))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  by_contra! h
  have hs : R^2+ε<‖x‖^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr h
    rwa [Real.sq_sqrt (by positivity)] at hh
  exact hx (sphereCutSlope_zero_outer he x hs)

lemma spherePartial_line {d:ℕ} {f:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x) (i:Fin d):
    HasDerivAt (fun t:ℝ=>f (x+t • sphereAxis i)) (spherePartial f i x) 0 := by
  have hline := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (sphereAxis i))
  simp only [id_eq,one_smul,zero_add] at hline
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  convert h using 1 <;> simp [spherePartial,Function.comp_def,Pi.add_apply]
lemma sphereAxis_inner {d:ℕ} (x:Space d) (i:Fin d): ⟪x,sphereAxis i⟫_ℝ=x i := by
  rw [PiLp.inner_apply]
  simp [sphereAxis_apply,RCLike.inner_apply,Finset.sum_ite_eq',mul_comm]

lemma sphereCut_partial {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (i:Fin d):
    spherePartial (sphereCut R ε) i x= -sphereCutSlope R ε x * x i := by
  have hline := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (sphereAxis i))
  simp only [id_eq,one_smul,zero_add] at hline
  have hs := hline.norm_sq
  have harg := ((hasDerivAt_const (0:ℝ) (R^2+ε)).sub hs).div_const ε
  simp only [zero_smul,add_zero,sphereAxis_inner,zero_sub] at harg
  have h := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
    (sphereCutArg R ε x)).hasDerivAt.comp_of_eq 0 harg (by simp [sphereCutArg])
  have hf := (sphereCut_contDiff R ε (n:=1)).differentiable (by norm_num) x
  have hh:=spherePartial_line hf i
  unfold sphereCut sphereCutArg at hh
  have H := hh.unique (by simpa [sphereCutArg,Function.comp_def] using h)
  unfold sphereCut sphereCutArg
  rw [H]
  unfold sphereCutSlope sphereCutArg
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereRadialPower -/

@[expose] public section
namespace R248.Actual
open Filter Set Finset
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def sphereRadialPower {d:ℕ} (a:Space d) (p:ℝ) (x:Space d) : ℝ := (‖x-a‖^2)^(p/2)

lemma sphereRadialPower_contDiffAt {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (n:WithTop ℕ∞):
    ContDiffAt ℝ n (sphereRadialPower a p) x := by
  unfold sphereRadialPower
  have hs : ContDiff ℝ n (fun t:Space d=>‖t-a‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact hs.contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

lemma spherePartial_normSq_shift {d:ℕ} (a x:Space d) (i:Fin d):
    spherePartial (fun y=>‖y-a‖^2) i x=2*(x i-a i) := by
  have hF : HasFDerivAt (fun y:Space d=>y-a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have h := hF.norm_sq
  unfold spherePartial
  rw [h.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,innerSL_apply_apply]
  rw [sphereAxis_inner,PiLp.sub_apply,two_smul]
  ring

lemma spherePartial_radialPower {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (i:Fin d):
    spherePartial (sphereRadialPower a p) i x =
      p*(‖x-a‖^2) ^ (p/2-1)*(x i-a i) := by
  have hF : HasFDerivAt (fun y:Space d=>y-a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have h := hF.norm_sq.rpow_const (p:=p/2)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))
  unfold spherePartial sphereRadialPower
  rw [h.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,innerSL_apply_apply]
  rw [sphereAxis_inner,PiLp.sub_apply]
  ring

lemma sphereGradient_radialPower {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ):
    sphereGradient (sphereRadialPower a p) x =
      (p*(‖x-a‖^2)^(p/2-1)) • (x-a) := by
  apply PiLp.ext
  intro i
  rw [sphereGradient_apply,spherePartial_radialPower hx p i]
  rfl

lemma spherePartial_eventually_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g) (i:Fin d):
    spherePartial f i x=spherePartial g i x := by
  unfold spherePartial
  rw [h.fderiv_eq]

lemma sphereRadialPower_second {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (i:Fin d):
    spherePartial (spherePartial (sphereRadialPower a p) i) i x =
      p*(‖x-a‖^2)^(p/2-1)+p*(p-2)*(‖x-a‖^2)^(p/2-2)*(x i-a i)^2 := by
  have hEq : spherePartial (sphereRadialPower a p) i =ᶠ[𝓝 x]
      fun y=>p*sphereRadialPower a (p-2) y*(y i-a i) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [spherePartial_radialPower hy]
    unfold sphereRadialPower
    congr 2
    ring
  rw [spherePartial_eventually_eq hEq i]
  have hp : DifferentiableAt ℝ (sphereRadialPower a (p-2)) x :=
    (sphereRadialPower_contDiffAt hx (p-2) 1).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun y:Space d=>y i) x := (sphere_coord_proj_differentiable i).differentiableAt
  rw [spherePartial_mul (hp.const_mul p) (hc.sub_const (a i)),
    spherePartial_const_mul hp, spherePartial_radialPower hx (p-2) i]
  have hconst : spherePartial (fun y=>y i-a i) i x=1 := by
    rw [spherePartial_sub hc (differentiableAt_const _),spherePartial_coord]
    unfold spherePartial
    simp
  rw [hconst,mul_one]
  unfold sphereRadialPower
  rw [show (p-2)/2-1=p/2-2 by ring,show (p-2)/2=p/2-1 by ring]
  ring

lemma sphere_normSq_coords {d:ℕ} (x:Space d):
    ‖x‖^2=∑ i:Fin d,(x i)^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) x

theorem sphereRadialPower_laplacian {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ):
    sphereLaplacian (sphereRadialPower a p) x =
      p*(p+(d:ℝ)-2)*(‖x-a‖^2)^(p/2-1) := by
  unfold sphereLaplacian
  simp_rw [sphereRadialPower_second hx p,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  have hsq : (∑ i:Fin d,(x i-a i)^2)=‖x-a‖^2 := by
    rw [sphere_normSq_coords]
    rfl
  rw [hsq]
  have hb:0<‖x-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hpr : (‖x-a‖^2)^(p/2-2)*‖x-a‖^2 = (‖x-a‖^2)^(p/2-1) := by
    calc
      _ = (‖x-a‖^2)^(p/2-2)*(‖x-a‖^2)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hb];congr 1;ring
  rw [mul_assoc (p*(p-2)),hpr]
  ring

theorem sphereFundamental_harmonic_off_pole {d:ℕ} {a x:Space d} (hx:x≠a):
    sphereLaplacian (sphereRadialPower a (2-(d:ℝ))) x=0 := by
  rw [sphereRadialPower_laplacian hx]
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereRegularization -/

@[expose] public section
namespace R248.Actual
open Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereRegPower {d:ℕ} (a:Space d) (p r:ℝ) (x:Space d):ℝ :=
  (1-sphereCut (r/4) (r^2/16) (x-a))*sphereRadialPower a p x

lemma sphereRegPower_eq {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖): sphereRegPower a p r x=sphereRadialPower a p x := by
  unfold sphereRegPower
  have hpow:(r/4)^2+r^2/16≤‖x-a‖^2 := by
    have hh:=(sq_lt_sq₀ (by positivity:0≤r/2) (norm_nonneg (x-a))).mpr hx
    nlinarith [sq_nonneg r]
  rw [sphereCut_zero (by positivity) _ hpow,sub_zero,one_mul]

lemma sphereRegPower_eq_nhds {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖):
    sphereRegPower a p r =ᶠ[𝓝 x] sphereRadialPower a p := by
  have hOp : IsOpen {y:Space d|r/2<‖y-a‖}:=isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [hOp.mem_nhds hx] with y hy
  exact sphereRegPower_eq p hr hy

lemma sphereRegPower_contDiff {d:ℕ} (a:Space d) (p:ℝ) {r:ℝ} (hr:0<r) (n:ℕ∞):
    ContDiff ℝ n (sphereRegPower a p r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=a
  · subst x
    have hEq:sphereRegPower a p r =ᶠ[𝓝 a] (fun _=>0) := by
      filter_upwards [Metric.ball_mem_nhds a (show 0<r/4 by positivity)] with y hy
      unfold sphereRegPower
      have hnorm:‖y-a‖≤r/4:=(by simpa [mem_ball,dist_eq_norm] using hy : ‖y-a‖<r/4).le
      rw [sphereCut_one (by positivity) (by positivity) _ hnorm,sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · unfold sphereRegPower
    have hc : ContDiff ℝ n (fun y:Space d=>sphereCut (r/4) (r^2/16) (y-a)) :=
      (sphereCut_contDiff _ _).comp (contDiff_id.sub contDiff_const)
    exact (contDiffAt_const.sub hc.contDiffAt).mul (sphereRadialPower_contDiffAt hx p _)

lemma spherePartial_nhds_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g) (i:Fin d):
    spherePartial f i =ᶠ[𝓝 x] spherePartial g i := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact spherePartial_eventually_eq hy i
lemma sphereLaplacian_nhds_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g):
    sphereLaplacian f x=sphereLaplacian g x := by
  unfold sphereLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  exact spherePartial_eventually_eq (spherePartial_nhds_eq h i) i

lemma sphereRegPower_gradient {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖):
    sphereGradient (sphereRegPower a p r) x=sphereGradient (sphereRadialPower a p) x := by
  apply PiLp.ext
  intro i
  exact spherePartial_eventually_eq (sphereRegPower_eq_nhds p hr hx) i
lemma sphereRegFundamental_harmonic {d:ℕ} {a x:Space d} {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖):
    sphereLaplacian (sphereRegPower a (2-(d:ℝ)) r) x=0 := by
  rw [sphereLaplacian_nhds_eq (sphereRegPower_eq_nhds _ hr hx)]
  apply sphereFundamental_harmonic_off_pole
  intro he
  rw [he,sub_self,norm_zero] at hx
  linarith

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereBetaAlgebra -/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace R248.SphereBetaAlgebra

/-! ### Section 2: Spherical potentials and the beta mixture change of variables -/

/-- The denominator `D_ρ(t) = 1 - 2 ρ t + ρ²` appearing in the spherical Poisson
and potential kernels. -/
noncomputable def D_rho (ρ t : ℝ) : ℝ := 1 - 2 * ρ * t + ρ ^ 2

/-- The beta-integral substitution `z(v) = (1 - v)(1 - ρ² v) / v`. -/
noncomputable def z_sub (ρ v : ℝ) : ℝ := (1 - v) * (1 - ρ ^ 2 * v) / v

/-- Expanded form of `z_sub`: `z(v) = v⁻¹ - (1 + ρ²) + ρ² v`. -/
lemma z_sub_eq_expanded {ρ v : ℝ} (hv : v ≠ 0) :
    z_sub ρ v = v⁻¹ - (1 + ρ ^ 2) + ρ ^ 2 * v := by
  unfold z_sub
  field_simp [hv]
  ring

/-- Key algebraic identity in Eq. (2.1): `D_ρ(t) + z(v) = D_{ρ v}(t) / v`. -/
theorem D_rho_add_z_sub {ρ t v : ℝ} (hv : v ≠ 0) :
    D_rho ρ t + z_sub ρ v = D_rho (ρ * v) t / v := by
  unfold D_rho z_sub
  field_simp [hv]
  ring

/-- Derivative of the substitution `z(v)`: `dz/dv = -(1 - ρ² v²) / v²`. -/
theorem hasDerivAt_z_sub {ρ v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (z_sub ρ) (-(1 - ρ ^ 2 * v ^ 2) / v ^ 2) v := by
  have heq : z_sub ρ =ᶠ[nhds v] fun x => x⁻¹ - (1 + ρ ^ 2) + ρ ^ 2 * x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with x hx
    exact z_sub_eq_expanded hx
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv
  have h2 : HasDerivAt (fun _ : ℝ => (1 + ρ ^ 2 : ℝ)) 0 v := hasDerivAt_const v _
  have h3 : HasDerivAt (fun x : ℝ => ρ ^ 2 * x) (ρ ^ 2 * 1) v :=
    (hasDerivAt_id v).const_mul (ρ ^ 2)
  have h := (h1.sub h2).add h3
  have hval : -(v ^ 2)⁻¹ - 0 + ρ ^ 2 * 1 = -(1 - ρ ^ 2 * v ^ 2) / v ^ 2 := by
    field_simp [hv]
    ring
  rw [hval] at h
  exact h.congr_of_eventuallyEq heq

/-- Positivity of `z(v)` for `0 ≤ ρ < 1` and `0 < v < 1`. -/
lemma z_sub_pos {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < z_sub ρ v := by
  unfold z_sub
  have h1 : 0 < 1 - v := sub_pos.mpr hv1
  have h2 : ρ ^ 2 * v < 1 := by
    have : ρ ^ 2 < 1 := by nlinarith
    nlinarith
  have h3 : 0 < 1 - ρ ^ 2 * v := sub_pos.mpr h2
  positivity

/-- Positivity of `D_ρ(t)` for `0 ≤ ρ < 1` and `-1 ≤ t ≤ 1`. -/
lemma D_rho_pos {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : |t| ≤ 1) :
    0 < D_rho ρ t := by
  unfold D_rho
  have ht1 : t ≤ 1 := (abs_le.mp ht).2
  have h : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by nlinarith
  have hpos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  linarith

/-- Exact integrand factorization for the beta mixture identity (Eq. 2.1):
`z^(-1/2) * |dz/dv| / (D_ρ + z)^(d/2)`
`= v^((d-3)/2) * (1 - v)^(-1/2) / √(1 - ρ² v) * ((1 - (ρ v)²) / D_{ρ v}^(d/2))`. -/
theorem mixture_integrand_factorization {ρ t v d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v) (hv1 : v < 1) (ht : |t| ≤ 1) :
    (z_sub ρ v) ^ (-(1 / 2 : ℝ)) * |-(1 - ρ ^ 2 * v ^ 2) / v ^ 2| /
        (D_rho ρ t + z_sub ρ v) ^ (d / 2) =
      v ^ ((d - 3) / 2) * (1 - v) ^ (-(1 / 2 : ℝ)) / Real.sqrt (1 - ρ ^ 2 * v) *
        ((1 - (ρ * v) ^ 2) / (D_rho (ρ * v) t) ^ (d / 2)) := by
  have hvne : v ≠ 0 := ne_of_gt hv0
  have h1mv : 0 < 1 - v := sub_pos.mpr hv1
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  have h1mrv : 0 < 1 - ρ ^ 2 * v := by nlinarith
  have h1mrv2 : 0 < 1 - ρ ^ 2 * v ^ 2 := by
    have hv2 : v ^ 2 < 1 := by nlinarith
    nlinarith
  have hρv0 : 0 ≤ ρ * v := mul_nonneg hρ0 (le_of_lt hv0)
  have hρv1 : ρ * v < 1 := by nlinarith
  have hDpv : 0 < D_rho (ρ * v) t := D_rho_pos hρv0 hρv1 ht
  -- Rewrite |dz/dv|
  have habs : |-(1 - ρ ^ 2 * v ^ 2) / v ^ 2| = (1 - ρ ^ 2 * v ^ 2) / v ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos h1mrv2, abs_of_pos (sq_pos_of_pos hv0)]
  -- Rewrite z^(-1/2)
  have hz_rpow : (z_sub ρ v) ^ (-(1 / 2 : ℝ)) =
      (1 - v) ^ (-(1 / 2 : ℝ)) * (1 - ρ ^ 2 * v) ^ (-(1 / 2 : ℝ)) * v ^ (1 / 2 : ℝ) := by
    unfold z_sub
    rw [Real.div_rpow (mul_nonneg (le_of_lt h1mv) (le_of_lt h1mrv)) (le_of_lt hv0),
        Real.mul_rpow (le_of_lt h1mv) (le_of_lt h1mrv),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hv0)]
    norm_num
  -- Rewrite (D_ρ + z)^(d/2)
  have hD_add_rpow : (D_rho ρ t + z_sub ρ v) ^ (d / 2) =
      (D_rho (ρ * v) t) ^ (d / 2) / v ^ (d / 2) := by
    rw [D_rho_add_z_sub hvne, Real.div_rpow (le_of_lt hDpv) (le_of_lt hv0)]
  -- Rewrite 1 / sqrt(1 - ρ² v)
  have hsqrt : (1 - ρ ^ 2 * v) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - ρ ^ 2 * v))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt h1mrv)]
  -- Combine powers of v: v^(1/2) * v^(-2) * v^(d/2) = v^((d-3)/2)
  have hv_pow : v ^ (1 / 2 : ℝ) / v ^ 2 * v ^ (d / 2) = v ^ ((d - 3) / 2) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_sub hv0, ← Real.rpow_add hv0]
    congr 1
    push_cast
    ring
  rw [habs, hz_rpow, hD_add_rpow, hsqrt]
  have hmul_sq : (ρ * v) ^ 2 = ρ ^ 2 * v ^ 2 := by ring
  rw [hmul_sq]
  have h1 : (1 - v) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (1 - ρ ^ 2 * v))⁻¹ * v ^ (1 / 2 : ℝ) *
      ((1 - ρ ^ 2 * v ^ 2) / v ^ 2) / ((D_rho (ρ * v) t) ^ (d / 2) / v ^ (d / 2)) =
      (v ^ (1 / 2 : ℝ) / v ^ 2 * v ^ (d / 2)) * (1 - v) ^ (-(1 / 2 : ℝ)) /
        Real.sqrt (1 - ρ ^ 2 * v) *
        ((1 - ρ ^ 2 * v ^ 2) / (D_rho (ρ * v) t) ^ (d / 2)) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr h1mrv), ne_of_gt (Real.rpow_pos_of_pos hDpv _),
                ne_of_gt (Real.rpow_pos_of_pos hv0 _), hvne]
    try ring
  rw [h1, hv_pow]


end R248.SphereBetaAlgebra

end

/-! ## R248.ActualSphereBeta -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Real intervalIntegral
open R248.SphereBetaAlgebra
noncomputable section

def betaSphereDensity (d:ℕ) (v:ℝ) : ℝ := v^(((d:ℝ)-3)/2)*(1-v)^(-(1/2:ℝ))
def betaSphereMass (d:ℕ) : ℝ := ∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v

lemma betaSphereDensity_pos {d:ℕ} {v:ℝ} (hv:v∈Ioo 0 1): 0<betaSphereDensity d v := by
  unfold betaSphereDensity
  exact mul_pos (Real.rpow_pos_of_pos hv.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hv.2) _)

lemma betaSphereDensity_integrable {d:ℕ} (hd:2≤d) :
    IntegrableOn (betaSphereDensity d) (Ioo 0 1) := by
  -- Use the actual complex Euler beta integral on its convergence domain.
  let a:ℝ:=(d:ℝ)-1
  have ha:0<a:=by
    unfold a
    have h:(2:ℝ)≤d:=by exact_mod_cast hd
    linarith
  have hb := Complex.betaIntegral_convergent (u:=((a/2:ℝ):ℂ)) (v:=(1/2:ℂ))
    (by simpa using half_pos ha) (by norm_num)
  have hi : IntegrableOn (fun x:ℝ=>(x:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(x:ℂ))^((1/2:ℂ)-1))
      (Ioo 0 1) := hb.1.mono_set Ioo_subset_Ioc_self
  have hreal : IntegrableOn (fun x:ℝ=>Complex.reCLM ((x:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(x:ℂ))^((1/2:ℂ)-1))) (Ioo 0 1) := Complex.reCLM.integrable_comp hi
  apply hreal.congr_fun _ measurableSet_Ioo
  intro v hv
  have h1 : 0≤v:=hv.1.le
  have h2 : 0≤1-v:=by linarith [hv.2]
  change ((v:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(v:ℂ))^((1/2:ℂ)-1)).re=betaSphereDensity d v
  rw [show ((a/2:ℝ):ℂ)-1=((a/2-1:ℝ):ℂ) by push_cast;ring,
    show (1/2:ℂ)-1=((-(1/2):ℝ):ℂ) by norm_num,
    show (1-(v:ℂ))=((1-v:ℝ):ℂ) by push_cast;ring,
    ← Complex.ofReal_cpow h1,← Complex.ofReal_cpow h2,← Complex.ofReal_mul,Complex.ofReal_re]
  unfold betaSphereDensity a
  congr 2
  ring

lemma betaSphereMass_pos {d:ℕ} (hd:2≤d) : 0<betaSphereMass d := by
  unfold betaSphereMass
  have hnon : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] betaSphereDensity d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using (betaSphereDensity_pos hv).le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnon (betaSphereDensity_integrable hd)]
  have hsub:Ioo (0:ℝ) 1 ⊆ Function.support (betaSphereDensity d) :=
    fun v hv=>(betaSphereDensity_pos hv).ne'
  have h : 0 < (volume.restrict (Ioo (0:ℝ) 1)) (Ioo 0 1) := by
    simp [Measure.restrict_apply,measurableSet_Ioo,Real.volume_Ioo]
  exact h.trans_le (measure_mono hsub)

lemma betaSub_strictAnti {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1) :
    StrictAntiOn (z_sub ρ) (Ioo 0 1) := by
  intro v hv w hw h
  rw [z_sub_eq_expanded hv.1.ne',z_sub_eq_expanded hw.1.ne']
  have hρsq:ρ^2<1:=by nlinarith
  have hp:0<v*w:=mul_pos hv.1 hw.1
  have hlt:v*w<1:=by nlinarith [mul_lt_mul_of_pos_left hw.2 hv.1]
  have hprod:ρ^2*(v*w)<1:=by
    exact (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg ρ)).trans_lt (by simpa using hρsq)
  have hdif : (v⁻¹-(1+ρ^2)+ρ^2*v)-(w⁻¹-(1+ρ^2)+ρ^2*w) =
      (w-v)*(1-ρ^2*v*w)/(v*w) := by field_simp [hv.1.ne',hw.1.ne'];ring
  have hpos:0<(w-v)*(1-ρ^2*v*w)/(v*w) := by
    have h1:0<1-ρ^2*v*w:=by rw [mul_assoc]; exact sub_pos.mpr hprod
    exact div_pos (mul_pos (sub_pos.mpr h) h1) hp
  linarith

lemma betaSub_image {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1):
    z_sub ρ '' Ioo (0:ℝ) 1=Ioi (0:ℝ) := by
  apply Subset.antisymm
  · rintro y ⟨v,hv,rfl⟩
    exact z_sub_pos hρ0 hρ1 hv.1 hv.2
  · intro z hz
    change 0<z at hz
    let v:=1/(z+3)
    let w:=1-min (1/4:ℝ) (z/4)
    have hv0:0<v:=by unfold v;positivity
    have hv1:v<1/2:=by unfold v;rw [div_lt_iff₀ (by linarith:0<z+3)];linarith [hz]
    have hw0:1/2<w:=by unfold w;linarith [min_le_left (1/4:ℝ) (z/4)]
    have hw1:w<1:=by unfold w; have h:0 < min (1/4:ℝ) (z/4):=lt_min (by norm_num) (by positivity);linarith
    have hvw:v≤w:=hv1.le.trans hw0.le
    have hzv:z<z_sub ρ v:=by
      rw [z_sub_eq_expanded hv0.ne']
      have hvi:v⁻¹=z+3:=by unfold v;field_simp
      rw [hvi]
      nlinarith [mul_nonneg (sq_nonneg ρ) hv0.le,show ρ^2<1 by nlinarith]
    have hzw:z_sub ρ w<z:=by
      unfold z_sub
      have hwpos:0<w:=(by norm_num : (0:ℝ)<1/2).trans hw0
      rw [div_lt_iff₀ hwpos]
      have h1:(1-w)*(1-ρ^2*w)≤1-w:=by
        have hh:0≤ρ^2*w:=mul_nonneg (sq_nonneg _) hwpos.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hw1.le) hh]
      have h2:1-w≤z/4:=by unfold w;linarith [min_le_right (1/4:ℝ) (z/4)]
      have hzHalf : z/4<z*(1/2) := by linarith
      exact h1.trans_lt (h2.trans_lt (hzHalf.trans (mul_lt_mul_of_pos_left hw0 hz)))
    have hcont : ContinuousOn (z_sub ρ) (Icc v w) := by
      unfold z_sub
      exact (by fun_prop : ContinuousOn (fun x:ℝ=>(1-x)*(1-ρ^2*x)) (Icc v w)).div continuousOn_id
        (fun x hx=>ne_of_gt (hv0.trans_le hx.1))
    have hzrange : z∈Icc (z_sub ρ w) (z_sub ρ v) := ⟨hzw.le,hzv.le⟩
    obtain ⟨u,hu,huz⟩:=(intermediate_value_Icc' hvw hcont) hzrange
    exact ⟨u,⟨hv0.trans_le hu.1,hu.2.trans_lt hw1⟩,huz⟩

def betaKernel (d:ℕ) (D z:ℝ) : ℝ := z^(-(1/2:ℝ))/(D+z)^((d:ℝ)/2)
def spherePoissonScalar (d:ℕ) (ρ t:ℝ) : ℝ :=
  (1-ρ^2)/(D_rho ρ t)^((d:ℝ)/2)
def spherePotentialScalar (d:ℕ) (ρ t:ℝ) : ℝ :=
  (D_rho ρ t)^(-((d:ℝ)-1)/2)

lemma betaKernel_zero_scale (d:ℕ):
    (∫ z in Ioi (0:ℝ),betaKernel d 1 z)=betaSphereMass d := by
  rw [←betaSub_image (ρ:=0) (by norm_num) (by norm_num),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv=>(hasDerivAt_z_sub (ρ:=0) hv.1.ne').hasDerivWithinAt)
      ((betaSub_strictAnti (ρ:=0) (by norm_num) (by norm_num)).injOn)]
  unfold betaSphereMass
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have h:=mixture_integrand_factorization (d:=(d:ℝ)) (ρ:=0) (t:=0) (by norm_num) (by norm_num) hv.1 hv.2 (by norm_num)
  unfold betaKernel betaSphereDensity
  simp [D_rho] at h
  simp only [smul_eq_mul]
  convert h using 1 <;> ring

lemma betaKernel_scale (d:ℕ) {D:ℝ} (hD:0<D):
    (∫ z in Ioi (0:ℝ),betaKernel d D z) =
      D^(-((d:ℝ)-1)/2)*betaSphereMass d := by
  have himg : (fun y:ℝ=>D*y) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩;exact mul_pos hD hy
    · intro hz;exact ⟨z/D,div_pos hz hD,by field_simp⟩
  have hinj:InjOn (fun y:ℝ=>D*y) (Ioi 0) := fun x hx y hy h=>mul_left_cancel₀ hD.ne' h
  have hderiv (y:ℝ):HasDerivAt (fun x:ℝ=>D*x) D y := by simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul D
  rw [←himg,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy=>(hderiv y).hasDerivWithinAt) hinj,←betaKernel_zero_scale d]
  rw [←MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0:0<y:=hy
  simp only [abs_of_pos hD,smul_eq_mul,betaKernel]
  rw [show D+D*y=D*(1+y) by ring,Real.mul_rpow hD.le hy0.le,Real.mul_rpow hD.le (by linarith)]
  have hpow:D*D^(-(1/2:ℝ))/D^((d:ℝ)/2)=D^(-((d:ℝ)-1)/2):=by
    calc
      _ = D^(1:ℝ)*D^(-(1/2:ℝ))/D^((d:ℝ)/2) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hD,←Real.rpow_sub hD]; congr 1;ring
  rw [←hpow]
  ring

theorem actual_beta_mixture_scalar {d:ℕ} (hd:2≤d) {ρ t:ℝ}
    (hρ0:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    spherePotentialScalar d ρ t =
      (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*
        (1-ρ^2*v)^(-(1/2:ℝ))*spherePoissonScalar d (ρ*v) t)/betaSphereMass d := by
  have hD:=D_rho_pos hρ0 hρ1 ht
  have h:=betaKernel_scale d hD
  rw [←betaSub_image hρ0 hρ1,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv=>(hasDerivAt_z_sub (ρ:=ρ) hv.1.ne').hasDerivWithinAt)
      (betaSub_strictAnti hρ0 hρ1).injOn] at h
  have hEq : (∫ v in Ioo (0:ℝ) 1,|( -(1-ρ^2*v^2)/v^2 )| • betaKernel d (D_rho ρ t) (z_sub ρ v)) =
      ∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*(1-ρ^2*v)^(-(1/2:ℝ))*spherePoissonScalar d (ρ*v) t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have hV:0<1-ρ^2*v:=by nlinarith [show ρ^2<1 by nlinarith,show v<1 from hv.2, mul_nonneg (sq_nonneg ρ) hv.1.le]
    have hf:=mixture_integrand_factorization (d:=(d:ℝ)) hρ0 hρ1 hv.1 hv.2 ht
    simp only [betaKernel,betaSphereDensity,spherePoissonScalar,smul_eq_mul]
    rw [Real.rpow_neg hV.le,←Real.sqrt_eq_rpow]
    convert hf using 1 <;> ring
  rw [hEq] at h
  unfold spherePotentialScalar
  exact (eq_div_iff (betaSphereMass_pos hd).ne').mpr h.symm

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereKelvin -/

@[expose] public section
namespace R248.Actual
open Set Filter
open R248.SphereBetaAlgebra
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def spherePole {d:ℕ} (ρ:ℝ) (v:UnitSphere d):Space d:=ρ • v.1
def sphereKelvinPole {d:ℕ} (ρ:ℝ) (v:UnitSphere d):Space d:=ρ⁻¹ • v.1
def sphereKelvinGreen {d:ℕ} (ρ:ℝ) (v:UnitSphere d) (x:Space d):ℝ :=
  sphereRadialPower (spherePole ρ v) (2-(d:ℝ)) x-
    ρ^(2-(d:ℝ))*sphereRadialPower (sphereKelvinPole ρ v) (2-(d:ℝ)) x

lemma spherePole_norm {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d):
    ‖spherePole ρ v‖=ρ := by simp [spherePole,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
lemma sphereKelvinPole_norm {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d):
    ‖sphereKelvinPole ρ v‖=ρ⁻¹ := by simp [sphereKelvinPole,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
lemma spherePole_ne {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    u.1≠spherePole ρ v := by
  intro h
  have hh:=congrArg norm h
  rw [sphere_unit_norm u,spherePole_norm hρ] at hh
  linarith
lemma sphereKelvinPole_ne {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    u.1≠sphereKelvinPole ρ v := by
  intro h
  have hh:=congrArg norm h
  rw [sphere_unit_norm u,sphereKelvinPole_norm hρ] at hh
  have hlt : 1<ρ⁻¹ := (one_lt_inv₀ hρ).mpr hρ1
  linarith
lemma spherePole_dist_sq {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (u v:UnitSphere d):
    ‖u.1-spherePole ρ v‖^2=D_rho ρ ⟪u.1,v.1⟫_ℝ := by
  rw [norm_sub_sq_real,sphere_unit_norm u,spherePole_norm hρ]
  unfold spherePole D_rho
  rw [real_inner_smul_right]
  ring
lemma sphereKelvinPole_dist_sq {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (u v:UnitSphere d):
    ‖u.1-sphereKelvinPole ρ v‖^2 = D_rho ρ ⟪u.1,v.1⟫_ℝ/ρ^2 := by
  rw [norm_sub_sq_real,sphere_unit_norm u,sphereKelvinPole_norm hρ]
  unfold sphereKelvinPole D_rho
  rw [real_inner_smul_right]
  field_simp [hρ.ne']
  ring
lemma sphereInner_abs_le {d:ℕ} (u v:UnitSphere d):
    |⟪u.1,v.1⟫_ℝ|≤1 := by
  simpa [sphere_unit_norm u,sphere_unit_norm v] using abs_real_inner_le_norm u.1 v.1

lemma sphereKelvin_power_cancel {ρ D p:ℝ} (hρ:0<ρ) (hD:0<D):
    ρ^p*(D/ρ^2)^(p/2)=D^(p/2) := by
  rw [Real.div_rpow hD.le (sq_nonneg ρ),←Real.rpow_natCast ρ 2,←Real.rpow_mul hρ.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p/2)=p by ring]
  field_simp [(Real.rpow_pos_of_pos hρ p).ne']
lemma sphereKelvin_derivative_power {ρ D p:ℝ} (hρ:0<ρ) (hD:0<D):
    ρ^p*(D/ρ^2)^(p/2-1)=ρ^2*D^(p/2-1) := by
  rw [Real.div_rpow hD.le (sq_nonneg ρ),←Real.rpow_natCast ρ 2,←Real.rpow_mul hρ.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p/2-1)=p-2 by ring,Real.rpow_sub hρ]
  field_simp [(Real.rpow_pos_of_pos hρ p).ne',hρ.ne']
  try ring

lemma sphereKelvinGreen_contDiffAt {d:ℕ} {ρ:ℝ} (v:UnitSphere d) (x:Space d)
    (ha:x≠spherePole ρ v) (hb:x≠sphereKelvinPole ρ v) (n:WithTop ℕ∞):
    ContDiffAt ℝ n (sphereKelvinGreen ρ v) x :=
  (sphereRadialPower_contDiffAt ha _ n).sub (contDiffAt_const.mul (sphereRadialPower_contDiffAt hb _ n))

lemma sphereKelvinGreen_boundary_zero {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    sphereKelvinGreen ρ v u.1=0 := by
  unfold sphereKelvinGreen sphereRadialPower
  rw [spherePole_dist_sq hρ,sphereKelvinPole_dist_sq hρ]
  rw [sphereKelvin_power_cancel hρ (D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)),sub_self]

lemma sphereRadialPower_partial_inner {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (v:Space d):
    fderiv ℝ (sphereRadialPower a p) x v =
      p*(‖x-a‖^2)^(p/2-1)*⟪x-a,v⟫_ℝ := by
  rw [sphere_fderiv_inner,sphereGradient_radialPower hx,real_inner_smul_left]

lemma sphereKelvinGreen_normal_deriv {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    fderiv ℝ (sphereKelvinGreen ρ v) u.1 u.1 =
      (2-(d:ℝ))*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  unfold sphereKelvinGreen
  have ha:=spherePole_ne hρ hρ1 u v
  have hb:=sphereKelvinPole_ne hρ hρ1 u v
  have h1 := (sphereRadialPower_contDiffAt ha (2-(d:ℝ)) 1).differentiableAt (by norm_num)
  have h2 := (sphereRadialPower_contDiffAt hb (2-(d:ℝ)) 1).differentiableAt (by norm_num)
  change fderiv ℝ (sphereRadialPower (spherePole ρ v) (2-(d:ℝ)) -
    (fun y=>ρ^(2-(d:ℝ))*sphereRadialPower (sphereKelvinPole ρ v) (2-(d:ℝ)) y)) u.1 u.1 = _
  rw [(h1.hasFDerivAt.sub (h2.hasFDerivAt.const_mul (ρ^(2-(d:ℝ))))).fderiv]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  rw [sphereRadialPower_partial_inner ha,sphereRadialPower_partial_inner hb,
    spherePole_dist_sq hρ,sphereKelvinPole_dist_sq hρ]
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hD:0<D:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
  have hpow:=sphereKelvin_derivative_power (p:=2-(d:ℝ)) hρ hD
  have hA : ⟪u.1-spherePole ρ v,u.1⟫_ℝ=1-ρ*⟪u.1,v.1⟫_ℝ := by
    unfold spherePole
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm v.1 u.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm u,one_pow]
  have hB : ⟪u.1-sphereKelvinPole ρ v,u.1⟫_ℝ=1-ρ⁻¹*⟪u.1,v.1⟫_ℝ := by
    unfold sphereKelvinPole
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm v.1 u.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm u,one_pow]
  rw [hA,hB]
  change (2-(d:ℝ))*D^((2-(d:ℝ))/2-1)*(1-ρ*⟪u.1,v.1⟫_ℝ)-
    ρ^(2-(d:ℝ))*((2-(d:ℝ))*(D/ρ^2)^((2-(d:ℝ))/2-1)*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ)) =
    (2-(d:ℝ))*((1-ρ^2)/D^((d:ℝ)/2))
  rw [show ρ^(2-(d:ℝ))*((2-(d:ℝ))*(D/ρ^2)^((2-(d:ℝ))/2-1)*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ))=
    ((2-(d:ℝ))*(ρ^(2-(d:ℝ))*(D/ρ^2 )^((2-(d:ℝ))/2-1)))*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ) by ring,hpow,
    show (2-(d:ℝ))/2-1= -((d:ℝ)/2) by ring,Real.rpow_neg hD.le]
  field_simp [hρ.ne',(Real.rpow_pos_of_pos hD ((d:ℝ)/2)).ne']
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePolarRadial -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

/-- Genuine polar-coordinate integral in the radial-first order, with
the actual Haar surface measure and radial density. -/
theorem sphere_polar_integral_radial_first {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:Integrable f volume) :
    (∫ x,f x) = ∫ r in Ioi (0:ℝ), r^(d-1)*(∫ u,f (r • (u:Space d)) ∂sphereSurface d) := by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→ℝ := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  calc
    _ = ∫ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p,g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _ = ∫ r:Ioi (0:ℝ), ∫ u:UnitSphere d,f (r.1 • u.1) ∂μ.toSphere ∂Measure.volumeIoiPow (d-1) :=
      integral_prod_symm _ hG
    _ = _ := by
      unfold Measure.volumeIoiPow
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
      simp only [smul_eq_mul]
      have heq : (fun x:Ioi (0:ℝ)=> (ENNReal.ofReal (x.1^(d-1))).toReal *
        ∫ u,f (x.1 • (u:Space d)) ∂μ.toSphere) =
        fun x:Ioi (0:ℝ)=> x.1^(d-1)*∫ u,f (x.1 • (u:Space d)) ∂μ.toSphere := by
        funext x
        rw [ENNReal.toReal_ofReal (pow_nonneg x.2.out.le _)]
      rw [heq]
      exact integral_subtype_comap measurableSet_Ioi (fun r:ℝ=>r^(d-1)*∫ u:UnitSphere d,f (r • u.1) ∂μ.toSphere)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereFluxIdentity -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ENNReal
noncomputable section

lemma sphereDivergence_cont {d:ℕ} {F:Space d→Space d} (hF:ContDiff ℝ 1 F):
    Continuous (sphereDivergence F) := by
  unfold sphereDivergence
  apply continuous_finsetSum
  intro i hi
  have hc : ContDiff ℝ 1 (fun x=>F x i):= (sphere_coord_proj_contDiff i).comp hF
  unfold spherePartial
  exact (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
lemma spherePartial_contDiff_one {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 1 f) (i:Fin d):
    Continuous (spherePartial f i) := by
  unfold spherePartial
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

def sphereFluxTerm {d:ℕ} (R ε:ℝ) (F:Space d→Space d) (x:Space d):ℝ :=
  sphereCutSlope R ε x * ⟪x,F x⟫_ℝ

lemma sphereFluxTerm_cont {d:ℕ} (R ε:ℝ) {F:Space d→Space d} (hF:Continuous F):
    Continuous (sphereFluxTerm R ε F) :=
  (sphereCutSlope_cont R ε).mul (continuous_id.inner hF)

lemma sphereFluxTerm_integrable {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d} (hF:Continuous F):
    Integrable (sphereFluxTerm R ε F) volume :=
  (sphereFluxTerm_cont R ε hF).integrable_of_hasCompactSupport
    (sphereCutSlope_hasCompactSupport R he).mul_right

/-- Actual whole-space smooth cutoff flux identity, proved by differentiating
true coordinate products and applying the verified whole-space derivative integral. -/
theorem sphere_cut_flux_identity {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    (∫ x,sphereCut R ε x*sphereDivergence F x)= ∫ x,sphereFluxTerm R ε F x := by
  let G (i:Fin d) (x:Space d):ℝ:=sphereCut R ε x*F x i
  have hGc (i:Fin d):ContDiff ℝ 1 (G i) :=
    (sphereCut_contDiff R ε).mul ((sphere_coord_proj_contDiff i).comp hF)
  have hGs (i:Fin d):HasCompactSupport (G i) := (sphereCut_hasCompactSupport R he).mul_right
  have hGi (i:Fin d):Integrable (spherePartial (G i) i) volume :=
    (spherePartial_contDiff_one (hGc i) i).integrable_of_hasCompactSupport ((hGs i).fderiv_apply ℝ (sphereAxis i))
  have hz : (∫ x,∑ i:Fin d,spherePartial (G i) i x)=0 := by
    rw [integral_finsetSum _ (fun i hi=>hGi i)]
    simp_rw [sphere_integral_partial_zero (hGc _) (hGs _)]
    simp
  have hpoint (x:Space d):
      (∑ i:Fin d,spherePartial (G i) i x)=sphereCut R ε x*sphereDivergence F x-sphereFluxTerm R ε F x := by
    unfold G sphereDivergence sphereFluxTerm
    have hp (i:Fin d) : DifferentiableAt ℝ (fun y=>F y i) x:=
      ((sphere_coord_proj_contDiff i).comp hF).differentiable (by norm_num) x
    simp_rw [spherePartial_mul ((sphereCut_contDiff R ε (n:=1)).differentiable (by norm_num) x) (hp _),
      sphereCut_partial he,Finset.sum_add_distrib]
    rw [←Finset.mul_sum]
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,PiLp.inner_apply]
    have heq : (∑ i:Fin d,x i*F x i) = ∑ i:Fin d,⟪x i,F x i⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply]
      simp [mul_comm]
    rw [heq]
    ring

  simp_rw [hpoint] at hz
  have hi : Integrable (fun x:Space d=>sphereCut R ε x*sphereDivergence F x) := by
    have heq : (fun x:Space d=>sphereCut R ε x*sphereDivergence F x)=
        ((sphereCut (d:=d) R ε : Space d→ℝ) * sphereDivergence F) := by
      funext x
      exact (Pi.mul_apply _ _ _).symm
    rw [heq]
    exact ((sphereCut_contDiff R ε (n:=1)).continuous.mul (sphereDivergence_cont hF) |>.integrable_of_hasCompactSupport
        (sphereCut_hasCompactSupport R he).mul_right)
  rw [integral_sub hi (sphereFluxTerm_integrable R he hF.continuous)] at hz
  exact sub_eq_zero.mp hz

def sphereFluxAngular {d:ℕ} (F:Space d→Space d) (r:ℝ):ℝ:=
  ∫ u:UnitSphere d,⟪(u:Space d),F (r • (u:Space d))⟫_ℝ ∂sphereSurface d

lemma sphereFluxAngular_cont {d:ℕ} {F:Space d→Space d} (hF:Continuous F):
    Continuous (sphereFluxAngular F) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  let G : ℝ×UnitSphere d→ℝ := fun y=>⟪y.2.1,F (y.1 • y.2.1)⟫_ℝ
  have hG:Continuous G := by
    unfold G
    exact (continuous_subtype_val.comp continuous_snd).inner
      (hF.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  let K:Set (ℝ×UnitSphere d):=Icc (r-1) (r+1) ×ˢ univ
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun r=> (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith: r-1<r) (by linarith : r<r+1)] with s hs
    exact Eventually.of_forall (fun u=>hM (s,u) ⟨hs,mem_univ _⟩)
  · exact integrable_const _
  · exact Eventually.of_forall (fun u=> (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

lemma sphere_flux_polar {d:ℕ} (hd:0<d) (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d}
    (hF:Continuous F):
    (∫ x,sphereFluxTerm R ε F x) =
      ∫ r in Ioi (0:ℝ), (2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε) *
        (r^(d-1)*sphereFluxAngular F r) := by
  rw [sphere_polar_integral_radial_first hd (sphereFluxTerm_integrable R he hF)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0:0<r:=hr
  simp only [sphereFluxTerm,sphereCutSlope,sphereCutArg,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,
    sphere_unit_norm,mul_one,real_inner_smul_left]
  simp_rw [←mul_assoc,integral_const_mul]
  unfold sphereFluxAngular
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end
