module

public import R248.ActualConvolution
public import R245.ActualP2Complete
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import R248.ActualRieszCore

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

theorem gamma_scaled_integrable {a r:ℝ} (ha:0< a) (hr:0< r):
    IntegrableOn (fun t:ℝ=>t^(a-1)*Real.exp (-(r*t))) (Ioi 0):=by
  have H:= (integrableOn_Ioi_comp_mul_left_iff (fun t:ℝ=>Real.exp (-t)*t^(a-1)) 0 hr).mpr (by
    simpa using Real.GammaIntegral_convergent ha)
  apply (H.const_mul (r^(-(a-1)))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0< t:=ht
  rw [Real.mul_rpow hr.le hp.le,Real.rpow_neg hr.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (a-1))]
  try ring

def heatClock (r t:ℝ):ℝ:=t^(-(1:ℝ)/2)*Real.exp (-(r*t))

theorem heatClock_integrable {r:ℝ} (hr:0< r):IntegrableOn (heatClock r) (Ioi 0):=by
  unfold heatClock
  rw [show (-(1:ℝ)/2)=(1/2:ℝ)-1 by ring]
  exact gamma_scaled_integrable (a:=1/2) (by norm_num) hr

theorem heatClock_total {r:ℝ} (hr:0< r):∫ t in Ioi 0,heatClock r t=Real.sqrt Real.pi / Real.sqrt r:=by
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
    have htpos:0< t:=ht
    obtain ⟨n,hn⟩:=exists_nat_gt (max t (1/t))
    have h1:t<(n:ℝ):=lt_of_le_of_lt (le_max_left _ _) hn
    have h2:1/t<(n:ℝ):=lt_of_le_of_lt (le_max_right _ _) hn
    apply mem_iUnion.mpr
    refine ⟨n,?_,by linarith⟩
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
    have :1< t*(n:ℝ) := by simpa [mul_comm] using (div_lt_iff₀ htpos).mp h2
    nlinarith

def clockFactor {d:ℕ} (ξ:Space d):ℝ:=2*Real.pi*‖ξ‖/Real.sqrt Real.pi

def clockRate {d:ℕ} (ξ:Space d):ℝ:=4*Real.pi^2*‖ξ‖^2

def clockTheta {d:ℕ} (S:Set ℝ) (ξ:Space d):ℝ:=
  clockFactor ξ * ∫ t in S,heatClock (clockRate ξ) t

theorem clockRate_pos {d:ℕ} {ξ:Space d} (hξ:ξ ≠ 0):0< clockRate ξ:=by
  unfold clockRate;positivity

theorem clockFactor_nonneg {d:ℕ} (ξ:Space d):0≤ clockFactor ξ:=by unfold clockFactor;positivity

theorem clockTheta_total {d:ℕ} {ξ:Space d} (hξ:ξ ≠ 0):clockTheta (Ioi 0) ξ=1:=by
  unfold clockTheta
  rw [heatClock_total (clockRate_pos hξ)]
  have hp:0< Real.pi:=Real.pi_pos
  have hnorm:0<‖ξ‖:=norm_pos_iff.mpr hξ
  have hs:Real.sqrt (clockRate ξ)=2*Real.pi*‖ξ‖:=by
    unfold clockRate
    rw [show 4*Real.pi^2*‖ξ‖^2=(2*Real.pi*‖ξ‖)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hs]
  unfold clockFactor
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp),hp.ne',hnorm.ne']

theorem heatClock_nonneg {r t:ℝ} (ht:0≤ t):0≤ heatClock r t:=by unfold heatClock;positivity

theorem clockTheta_nonneg {d:ℕ} {S:Set ℝ} (hS:MeasurableSet S) (hS0:S⊆Ioi 0) (ξ:Space d):0≤ clockTheta S ξ:=by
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

theorem timeKernel_slice_integrable {d:ℕ} (j:Fin d) {t:ℝ} (ht:0< t):
    Integrable (timeKernel j t):=
  (gradHeatComplex_integrable t ht j).const_mul _

theorem gradHeatReal_wider_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0< t) (x:Space d):
    ‖gradHeatReal t j x‖≤ R245.heatDKEnvelope d t*heatReal (2*t) x:=by
  rw [gradHeatReal_eq_product t ht j,heatReal_eq_product (2*t) (by positivity),Real.norm_eq_abs]
  exact R245.heatDK_wider_bound t ht j _ 0

theorem gradHeat_real_integral_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0< t):
    ∫ x,‖gradHeatComplex t j x‖≤ R245.heatDKEnvelope d t:=by
  calc
    _≤∫ x,R245.heatDKEnvelope d t*heatReal (2*t) x:=by
      apply integral_mono (gradHeatComplex_integrable t ht j).norm ((heatReal_integrable (d:=d) (2*t) (by positivity)).const_mul _)
      intro x
      change ‖(gradHeatReal t j x:ℂ)‖≤_
      rw [Complex.norm_real]
      exact gradHeatReal_wider_bound j ht x
    _=_:=by rw [integral_const_mul,heatReal_mass (2*t) (by positivity),mul_one]

theorem gradHeat_real_sup_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0< t) (x:Space d):
    ‖gradHeatComplex t j x‖≤ R245.heatDKEnvelope d t*R245.heatPref d (2*t):=by
  rw [gradHeatComplex,Complex.norm_real,gradHeatReal_eq_product t ht j]
  have H:=R245.heatDK_sup_bound t ht j ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm x) 0
  rw [←ofReal_norm] at H
  have hpos:0≤ R245.heatDKEnvelope d t*R245.heatPref d (2*t):=by
    have h1:=R245.heatDKEnvelope_pos d ht
    have h2:=R245.heatPref_pos d (show 0<2*t by positivity)
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp H

theorem heatPref_continuousOn {d:ℕ}:ContinuousOn (R245.heatPref d) (Ioi 0):=by
  unfold R245.heatPref
  apply ContinuousOn.rpow_const (by fun_prop)
  intro t ht
  exact Or.inl (by have h:0< t:=ht;positivity)

theorem heatDKEnvelope_continuousOn {d:ℕ}:
    ContinuousOn (R245.heatDKEnvelope d) (Ioi 0):=by
  unfold R245.heatDKEnvelope
  have ht : MapsTo (fun t:ℝ=>2*t) (Ioi 0) (Ioi 0):=by
    intro t ht;have h:0< t:=ht;change 0<2*t;positivity
  have hpref2:= (heatPref_continuousOn (d:=d)).comp (show ContinuousOn (fun t:ℝ=>2*t) (Ioi 0) by fun_prop) ht
  apply ContinuousOn.mul
  · apply (heatPref_continuousOn (d:=d)).div hpref2
    intro t ht
    exact (R245.heatPref_pos d (show 0<2*t by have h:0< t:=ht;positivity)).ne'
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have h:0< t:=ht
    positivity

theorem timeWeight_continuousOn:ContinuousOn timeWeight (Ioi 0):=by
  unfold timeWeight
  exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht=>Or.inl (ne_of_gt ht)))

theorem kernelEnvelope_integrable {d:ℕ} {a b:ℝ} (ha:0< a):
    IntegrableOn (fun t=>‖timeWeight t‖*R245.heatDKEnvelope d t) (Icc a b):=by
  have H:=timeWeight_continuousOn.norm.mul (heatDKEnvelope_continuousOn (d:=d))
  have hSub:Icc a b⊆Ioi (0:ℝ):=fun t ht=>lt_of_lt_of_le ha ht.1
  exact (H.mono hSub).integrableOn_compact isCompact_Icc

theorem kernelSupEnvelope_integrable {d:ℕ} {a b:ℝ} (ha:0< a):
    IntegrableOn (fun t=>‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t))) (Icc a b):=by
  have hmap:MapsTo (fun t:ℝ=>2*t) (Ioi 0) (Ioi 0):=by
    intro t ht;have h:0< t:=ht;change 0<2*t;positivity
  have hpref2:= (heatPref_continuousOn (d:=d)).comp (show ContinuousOn (fun t:ℝ=>2*t) (Ioi 0) by fun_prop) hmap
  have H:=timeWeight_continuousOn.norm.mul ((heatDKEnvelope_continuousOn (d:=d)).mul hpref2)
  have hSub:Icc a b⊆Ioi (0:ℝ):=fun t ht=>lt_of_lt_of_le ha ht.1
  exact (H.mono hSub).integrableOn_compact isCompact_Icc

theorem timeKernel_integrable_prod {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0< a):
    Integrable (fun z:ℝ×Space d=>timeKernel j z.1 z.2) ((volume.restrict (Icc a b)).prod volume):=by
  apply (integrable_prod_iff (timeKernel_measurable j).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact timeKernel_slice_integrable j (lt_of_lt_of_le ha ht.1)
  · apply (kernelEnvelope_integrable (d:=d) ha).mono'
      ((timeKernel_measurable j).stronglyMeasurable.norm.integral_prod_right' (ν:=volume)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp:0< t:=lt_of_lt_of_le ha ht.1
    have hn:0≤∫ x,‖timeKernel j t x‖:=integral_nonneg (fun _=>norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    simp_rw [timeKernel,norm_mul,Complex.norm_real,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gradHeat_real_integral_bound j hp) (norm_nonneg _)

theorem truncatedKernel_integrable {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0< a):
    Integrable (truncatedKernel j a b):=(timeKernel_integrable_prod j ha).integral_prod_right

theorem truncatedKernel_measurable {d:ℕ} (j:Fin d) (a b:ℝ):
    Measurable (truncatedKernel j a b):=
  ((timeKernel_measurable j).stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Icc a b))).measurable

theorem truncatedKernel_sup {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0< a):
    ∀ x,‖truncatedKernel j a b x‖≤∫ t in Icc a b,‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t)):=by
  intro x
  unfold truncatedKernel
  apply norm_integral_le_of_norm_le (kernelSupEnvelope_integrable (d:=d) ha)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [timeKernel,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound j (lt_of_lt_of_le ha ht.1) x) (norm_nonneg _)

theorem truncatedKernel_fourier {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0< a) (ξ:Space d):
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
    have ht0:0< t:=lt_of_lt_of_le ha ht.1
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

theorem truncatedKernel_fourier_norm_le {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0< a) (ξ:Space d):
    ‖𝓕 (truncatedKernel j a b) ξ‖≤1:=by
  rw [truncatedKernel_fourier j ha]
  exact truncatedMultiplier_norm_le j measurableSet_Icc (fun t ht=>lt_of_lt_of_le ha ht.1) ξ

theorem physical_clockTruncatedRiesz {d:ℕ} (j:Fin d) (n:ℕ) {f:Space d→ℂ}
    (hf:Integrable f) (hfM:Measurable f) (hf2:MemLp f 2 volume):
    ∃ hconv:MemLp (convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f) 2 volume,
      hconv.toLp _=clockTruncatedRiesz j n (hf2.toLp f):=by
  let a:ℝ:=1/((n:ℝ)+1)
  let b:ℝ:=(n:ℝ)+1
  have ha:0< a:=by dsimp [a];positivity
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

theorem inverseGamma_change (a r:ℝ) {t:ℝ} (ht:0< t):
    t^((-1:ℝ)-1) • ((t^(-1:ℝ))^(a-1)*Real.exp (-(r*t^(-1:ℝ))))=
      inverseGammaClock a r t:=by
  unfold inverseGammaClock
  rw [smul_eq_mul,←mul_assoc,←Real.rpow_mul ht.le,←Real.rpow_add ht,
    show (-1:ℝ)-1+(-1)*(a-1)=-a-1 by ring,Real.rpow_neg_one]
  congr 1
  congr 1
  ring

theorem inverseGamma_integrable {a r:ℝ} (ha:0< a) (hr:0< r):
    IntegrableOn (inverseGammaClock a r) (Ioi 0):=by
  have H:=(integrableOn_Ioi_comp_rpow_iff' (fun t=>t^(a-1)*Real.exp (-(r*t))) (p:= -1) (by norm_num)).mpr
    (gamma_scaled_integrable ha hr)
  exact (integrableOn_congr_fun (fun t ht=>inverseGamma_change a r ht) measurableSet_Ioi).mp H

theorem inverseGamma_integral {a r:ℝ} (ha:0< a) (hr:0< r):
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

theorem timeKernel_inverseGamma {d:ℕ} (j:Fin d) (x:Space d) {t:ℝ} (ht:0< t):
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
  have hp:0< Real.pi:=Real.pi_pos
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

theorem truncatedKernel_norm_le_classical {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0< a) (x:Space d) (hx:x≠0):
    ‖truncatedKernel j a b x‖≤‖classicalKernel j x‖:=by
  have htpos:∀ t∈Icc a b,0< t:=fun t ht=>lt_of_lt_of_le ha ht.1
  have hI:IntegrableOn (inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4)) (Ioi 0):=
    inverseGamma_integrable (by positivity) (by have :=norm_pos_iff.mpr hx;positivity)
  have hN:∀ {t:ℝ},0< t→0 ≤ inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4) t:=by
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

theorem rieszConstant_pos (d:ℕ):0< rieszConstant d:=by unfold rieszConstant;positivity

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
    _≤ rieszConstant d*‖x‖/‖x‖^(d+1):= div_le_div_of_nonneg_right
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
  have hR:0< R:=norm_pos_iff.mpr hy
  have hlow:R/2≤ r:=by dsimp [R,r];have H:=norm_sub_norm_le y x;rw [norm_sub_rev] at H;linarith
  have hr:0< r:=lt_of_lt_of_le (by positivity) hlow
  have hu:r≤2*R:=by dsimp [R,r];have H:=norm_sub_le x y;linarith
  have hdiff:|R-r|≤‖x‖:=by
    apply abs_le.mpr
    constructor
    · dsimp [R,r];linarith [norm_sub_le x y]
    · dsimp [R,r];have h:=norm_sub_norm_le y x;rw [norm_sub_rev] at h;linarith
  have hj:|x j|≤‖x‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hjy:|y j|≤ R:=by simpa [R,Real.norm_eq_abs] using PiLp.norm_apply_le y j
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
  have hden:(R/2)^n≤ r^n:=pow_le_pow_left₀ (by positivity) hlow _
  have hdenpos:0<(R/2)^n:=by positivity
  have hn:0< R^n:=by positivity
  have hrn:0< r^n:=by positivity
  have hdiffEq:classicalKernel j (x-y)-classicalKernel j (-y)=
      ((rieszConstant d*(x j/r^n - y j*(R^n-r^n)/(r^n*R^n)):ℝ):ℂ):=by
    simp only [classicalKernel,PiLp.sub_apply,PiLp.neg_apply,norm_neg]
    change ((rieszConstant d*(x j-y j)/r^n:ℝ):ℂ)-((rieszConstant d*(-y j)/R^n:ℝ):ℂ)=_
    rw [←Complex.ofReal_sub,Complex.ofReal_inj]
    field_simp [hrn.ne',hn.ne']
    ring
  rw [hdiffEq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (rieszConstant_pos d)]
  calc
    _≤ rieszConstant d*(|x j/r^n|+|y j*(R^n-r^n)/(r^n*R^n)|):=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (rieszConstant_pos d).le
    _≤ rieszConstant d*(‖x‖/(R/2)^n + R*(‖x‖*(n:ℝ)*(2*R)^d)/((R/2)^n*R^n)):=by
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

theorem radialTail_integrable {d:ℕ} (hd:0< d):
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
    have hp:0< r.1:=r.property
    change (Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ)) r.1=
      (ENNReal.ofReal (r.1^(d-1))).toReal • g r
    rw [ENNReal.toReal_ofReal (pow_nonneg hp.le _),smul_eq_mul]
    by_cases hr:r.1∈Ioi (1:ℝ)
    · simp only [Set.indicator_of_mem hr,g,radialTail]
      rw [←Real.rpow_natCast,←Real.rpow_add hp]
      congr 1
      rw [Nat.cast_sub (by omega : 1≤ d)]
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

/-! ## R248.ActualBMO -/

@[expose] public section

/-! True normalized oscillation on Euclidean balls and axis-parallel
cubes, first on actual bounded Lebesgue L² inputs. The latter is the
compact truncation class used in the source proof; the extension to all
bounded functions modulo constants must be justified separately. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

inductive GeometricBasis | ball | cube deriving DecidableEq
inductive OscExponent | one | two deriving DecidableEq

def geometricRegion {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ):Set (Space d):=
  match b with
  | .ball=>Metric.closedBall c r
  | .cube=>{x|∀ j:Fin d,|x j-c j| ≤ r}

theorem geometricRegion_closed {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ):
    IsClosed (geometricRegion b c r):=by
  cases b with
  | ball=>exact Metric.isClosed_closedBall
  | cube=>
    have he:geometricRegion GeometricBasis.cube c r=⋂ j:Fin d,{x:Space d| |x j-c j| ≤ r}:=by
      ext x;simp [geometricRegion]
    rw [he];apply isClosed_iInter;intro j
    exact isClosed_le ((EuclideanSpace.proj j).continuous.sub continuous_const).abs continuous_const

theorem geometricRegion_contains_ball {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ):
    Metric.ball c r⊆geometricRegion b c r:=by
  cases b with
  | ball=>exact Metric.ball_subset_closedBall
  | cube=>
    intro x hx j
    have hh:‖x-c‖< r:=by simpa [Metric.mem_ball,dist_eq_norm] using hx
    have hj:‖(x-c) j‖ ≤ ‖x-c‖:=PiLp.norm_apply_le _ _
    exact (by simpa [Real.norm_eq_abs,PiLp.sub_apply] using hj.trans hh.le)

theorem geometricRegion_bounded {d:ℕ} (b:GeometricBasis) (c:Space d) {r:ℝ} (hr:0 ≤ r):
    geometricRegion b c r⊆Metric.closedBall c (r*Real.sqrt d):=by
  cases b with
  | ball=>
    -- For d=0 the space is trivial; otherwise sqrt d≥1.
    cases d with
    | zero=>intro x hx;have he:x=c:=Subsingleton.elim _ _;rw [he];simp [Metric.mem_closedBall,hr]
    | succ d=>
      apply Metric.closedBall_subset_closedBall
      have h:1 ≤ Real.sqrt (d+1:ℕ):=by
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        norm_num
      exact le_mul_of_one_le_right hr h
  | cube=>
    intro x hx
    change dist x c ≤ r*Real.sqrt d
    rw [dist_eq_norm,EuclideanSpace.norm_eq]
    have hh:(∑ j:Fin d,‖(x-c) j‖^2) ≤ r^2*(d:ℝ):=by
      calc
        _ ≤ ∑ j:Fin d,r^2:=Finset.sum_le_sum fun j _=>pow_le_pow_left₀ (norm_nonneg _) (by
          simpa [Real.norm_eq_abs,PiLp.sub_apply] using hx j) 2
        _=_:=by simp [mul_comm]
    calc
      _ ≤ Real.sqrt (r^2*(d:ℝ)):=Real.sqrt_le_sqrt hh
      _=r*Real.sqrt d:=by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem region_volume_pos_finite {d:ℕ} (b:GeometricBasis) (c:Space d) (r:ℝ) (hr:0 < r):
    0 < volume (geometricRegion b c r) ∧ volume (geometricRegion b c r)<∞:=by
  exact ⟨(measure_ball_pos volume c hr).trans_le (measure_mono (geometricRegion_contains_ball b c r)),
    (measure_mono (geometricRegion_bounded b c hr.le)).trans_lt ((isCompact_closedBall (x:=c) (r:=r*Real.sqrt d)).measure_lt_top)⟩

def regionVolume {d:ℕ} (S:Set (Space d)):ℝ:=(volume S).toReal

def localMean {d:ℕ} (S:Set (Space d)) (g:L2Space d):ℂ:=
  ((regionVolume S)⁻¹:ℝ) • ∫ x in S,g x

def centeredCoord {d:ℕ} (S:Set (Space d)) (g:L2Space d) (x:Space d):ℂ:=
  g x-localMean S g

def oscillationSq {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (g:ι → L2Space d) (x:Space d):ℝ:=
  ∑ i,‖centeredCoord S (g i) x‖^2

def localOscillation {d:ℕ} {ι:Type*} [Fintype ι] (p:OscExponent) (S:Set (Space d)) (g:ι → L2Space d):ℝ:=
  match p with
  | .one=>(regionVolume S)⁻¹ * ∫ x in S,Real.sqrt (oscillationSq S g x)
  | .two=>Real.sqrt ((regionVolume S)⁻¹ * ∫ x in S,oscillationSq S g x)

theorem oscillationSq_nonneg {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (g:ι → L2Space d) (x:Space d):
    0 ≤ oscillationSq S g x:=Finset.sum_nonneg fun i _=>sq_nonneg _

theorem localOscillation_nonneg {d:ℕ} {ι:Type*} [Fintype ι] (p:OscExponent) (S:Set (Space d)) (g:ι → L2Space d):
    0 ≤ localOscillation p S g:=by
  cases p with
  | one=>exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _=>Real.sqrt_nonneg _)
  | two=>exact Real.sqrt_nonneg _

theorem centeredCoord_memLp_restrict {d:ℕ} (S:Set (Space d)) (hS:volume S<∞) (g:L2Space d):
    MemLp (centeredCoord S g) 2 (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hS⟩
  exact ((Lp.memLp g).restrict S).sub (memLp_const _)

theorem centeredCoord_integrable_restrict {d:ℕ} (S:Set (Space d)) (hS:volume S<∞) (g:L2Space d):
    Integrable (centeredCoord S g) (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hS⟩
  exact (centeredCoord_memLp_restrict S hS g).integrable (by norm_num)

theorem centeredCoord_mean_zero {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S)
    (hpos:0 < volume S) (hfin:volume S<∞) (g:L2Space d):
    ∫ x in S,centeredCoord S g x=0:=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have hI:Integrable (g:Space d → ℂ) (volume.restrict S):=((Lp.memLp g).restrict S).integrable (by norm_num)
  unfold centeredCoord
  rw [integral_sub hI (integrable_const _),integral_const]
  rw [Measure.real,Measure.restrict_apply_univ]
  change (∫ x in S,g x)-(regionVolume S • localMean S g)=0
  have hv:regionVolume S≠0:=(ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  rw [localMean,smul_smul,mul_inv_cancel₀ hv,one_smul,sub_self]

theorem oscillationSq_integrable {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (hS:volume S<∞) (g:ι → L2Space d):
    Integrable (oscillationSq S g) (volume.restrict S):=by
  unfold oscillationSq
  apply integrable_finsetSum
  intro i hi
  exact (centeredCoord_memLp_restrict S hS (g i)).integrable_norm_pow (by norm_num:2≠0)

theorem oscillationRoot_integrable {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (hS:volume S<∞) (g:ι → L2Space d):
    Integrable (fun x=>Real.sqrt (oscillationSq S g x)) (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hS⟩
  have hE:=oscillationSq_integrable S hS g
  apply (hE.add (integrable_const (1:ℝ))).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (oscillationSq S g x)≤ oscillationSq S g x+1
  have H:=Real.sq_sqrt (oscillationSq_nonneg S g x)
  nlinarith [sq_nonneg (Real.sqrt (oscillationSq S g x)-1)]

theorem finite_local_coordinate_le {d:ℕ} {ι:Type*} [Fintype ι] (p:OscExponent) (S:Set (Space d))
    (hS:volume S<∞) (g:ι → L2Space d) (i:ι):
    localOscillation p S (fun _ : Fin 1=>g i) ≤ localOscillation p S g:=by
  have hpoint:∀ x,oscillationSq S (fun _ :Fin 1=>g i) x ≤ oscillationSq S g x:=by
    intro x
    simp only [oscillationSq,Fin.sum_univ_one]
    exact Finset.single_le_sum (f:=fun j=>‖centeredCoord S (g j) x‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  cases p with
  | one=>
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact integral_mono (oscillationRoot_integrable S hS _) (oscillationRoot_integrable S hS _)
      (fun x=>Real.sqrt_le_sqrt (hpoint x))
  | two=>
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    exact integral_mono (oscillationSq_integrable S hS _) (oscillationSq_integrable S hS _) hpoint

def boundedL2Inputs (d:ℕ):Set (L2Space d):={f|∀ᵐ x ∂volume,‖f x‖ ≤ 1}

def truncatedRieszNorm {d:ℕ} (b:GeometricBasis) (p:OscExponent) (j:Fin d):ℝ≥0∞:=
  ⨆ (f:boundedL2Inputs d) (c:Space d) (r:{r:ℝ // 0 < r}),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun _ :Fin 1=>riesz j f.val))

def truncatedRieszVectorNorm (d:ℕ) (b:GeometricBasis) (p:OscExponent):ℝ≥0∞:=
  ⨆ (f:boundedL2Inputs d) (c:Space d) (r:{r:ℝ // 0 < r}),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun j:Fin d=>riesz j f.val))

theorem truncated_scalar_le_vector {d:ℕ} (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    truncatedRieszNorm b p j ≤ truncatedRieszVectorNorm d b p:=by
  unfold truncatedRieszNorm truncatedRieszVectorNorm
  apply iSup_le
  intro f
  apply iSup_le
  intro c
  apply iSup_le
  intro r
  have H:=finite_local_coordinate_le p (geometricRegion b c r.val) (region_volume_pos_finite b c _ r.property).2
    (fun i:Fin d=>riesz i f.val) j
  exact (ENNReal.ofReal_le_ofReal H).trans (le_iSup_of_le f (le_iSup_of_le c (le_iSup_of_le r le_rfl)))

end
end R248.Actual

end

/-! ## R248.ActualBoundedExtension -/

@[expose] public section

/-! Actual bounded-function extension modulo locally constant terms. The
physical integral is normalized by subtracting the kernel at the origin
for the exterior source. No endpoint estimate is used in the construction. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def outerRegion {d:ℕ} (R:ℝ):Set (Space d):={y|R<‖y‖}
def cutoffRegion {d:ℕ} (R:ℝ):Set (Space d):={y|‖y‖≤ R}
def ringRegion {d:ℕ} (R T:ℝ):Set (Space d):={y|R<‖y‖∧‖y‖≤ T}

theorem cutoffRegion_eq_ball {d:ℕ} (R:ℝ):cutoffRegion (d:=d) R=closedBall 0 R:=by
  ext y;simp [cutoffRegion,mem_closedBall,dist_eq_norm]
theorem cutoffRegion_measurable {d:ℕ} (R:ℝ):MeasurableSet (cutoffRegion (d:=d) R):=
  measurableSet_le continuous_norm.measurable measurable_const
theorem outerRegion_measurable {d:ℕ} (R:ℝ):MeasurableSet (outerRegion (d:=d) R):=
  measurableSet_lt measurable_const continuous_norm.measurable
theorem ringRegion_measurable {d:ℕ} (R T:ℝ):MeasurableSet (ringRegion (d:=d) R T):=
  (outerRegion_measurable R).inter (cutoffRegion_measurable T)
theorem cutoffRegion_finite {d:ℕ} (R:ℝ):volume (cutoffRegion (d:=d) R)<∞:=by
  rw [cutoffRegion_eq_ball];exact (isCompact_closedBall (0:Space d) R).measure_lt_top

def cutoff {d:ℕ} (R:ℝ) (f:Space d→ℂ):Space d→ℂ:=(cutoffRegion R).indicator f
def ringCutoff {d:ℕ} (R T:ℝ) (f:Space d→ℂ):Space d→ℂ:=(ringRegion R T).indicator f

theorem cutoff_measurable {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f):
    Measurable (cutoff R f):=hf.indicator (cutoffRegion_measurable R)

theorem cutoff_memLp {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1)
    (p:ℝ≥0∞):MemLp (cutoff R f) p volume:=by
  rw [cutoff,memLp_indicator_iff_restrict (cutoffRegion_measurable R).nullMeasurableSet]
  letI:IsFiniteMeasure (volume.restrict (cutoffRegion (d:=d) R):Measure (Space d)):=⟨by
    rw [Measure.restrict_apply_univ];exact cutoffRegion_finite R⟩
  exact (memLp_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa using hbd x)

def cutoffL2 {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):L2Space d:=
  (cutoff_memLp R hf hbd 2).toLp _

theorem cutoffL2_ae {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):
    cutoffL2 R hf hbd=ᵐ[volume] cutoff R f:=(cutoff_memLp R hf hbd 2).coeFn_toLp

theorem cutoffL2_bounded {d:ℕ} (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):
    cutoffL2 R hf hbd∈boundedL2Inputs d:=by
  change ∀ᵐ x ∂(volume:Measure (Space d)),‖cutoffL2 R hf hbd x‖≤1
  filter_upwards [cutoffL2_ae R hf hbd] with x hx
  rw [hx]
  unfold cutoff
  by_cases H:x∈cutoffRegion R <;> simp [H,hbd x]

theorem ringCutoff_eq_sub {d:ℕ} {R T:ℝ} (hRT:R≤ T) (f:Space d→ℂ):
    ringCutoff R T f=fun y=>cutoff T f y-cutoff R f y:=by
  funext y
  unfold cutoff ringCutoff
  by_cases h1:‖y‖≤ R
  · have h2:‖y‖≤ T:=h1.trans hRT
    have h3:y∉ringRegion R T:=by intro hh;exact (not_lt_of_ge h1) hh.1
    simp [h3,Set.indicator_of_mem (show y∈cutoffRegion T from h2),
      Set.indicator_of_mem (show y∈cutoffRegion R from h1)]
  · have hR:y∉cutoffRegion R:=h1
    by_cases h2:‖y‖≤ T
    · have h3:y∈ringRegion R T:=⟨lt_of_not_ge h1,h2⟩
      simp [h3,hR,Set.indicator_of_mem (show y∈cutoffRegion T from h2)]
    · have h3:y∉ringRegion R T:=fun hh=>h2 hh.2
      have hT:y∉cutoffRegion T:=h2
      simp [h3,hR,hT]

theorem ringCutoff_memLp {d:ℕ} {R T:ℝ} (hRT:R≤ T) {f:Space d→ℂ}
    (hf:Measurable f) (hbd:∀ x,‖f x‖≤1) (p:ℝ≥0∞):MemLp (ringCutoff R T f) p volume:=by
  rw [ringCutoff_eq_sub hRT]
  exact (cutoff_memLp T hf hbd p).sub (cutoff_memLp R hf hbd p)

theorem ringCutoff_L2_sub {d:ℕ} {R T:ℝ} (hRT:R≤ T) {f:Space d→ℂ}
    (hf:Measurable f) (hbd:∀ x,‖f x‖≤1):
    (ringCutoff_memLp hRT hf hbd 2).toLp _=cutoffL2 T hf hbd-cutoffL2 R hf hbd:=by
  apply Lp.ext
  filter_upwards [(ringCutoff_memLp hRT hf hbd 2).coeFn_toLp,cutoffL2_ae T hf hbd,cutoffL2_ae R hf hbd,
    Lp.coeFn_sub (cutoffL2 T hf hbd) (cutoffL2 R hf hbd)] with y h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3,ringCutoff_eq_sub hRT]

def tailCorrection {d:ℕ} (j:Fin d) (R:ℝ) (f:Space d→ℂ) (x:Space d):ℂ:=
  ∫ y in outerRegion R,(classicalKernel j (x-y)-classicalKernel j (-y))*f y

def localExtended {d:ℕ} (j:Fin d) (R:ℝ) {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ x,‖f x‖≤1) (x:Space d):ℂ:=
  riesz j (cutoffL2 R hf hbd) x+tailCorrection j R f x

theorem kernelDiff_measurable {d:ℕ} (j:Fin d) {f:Space d→ℂ} (hf:Measurable f):
    Measurable (fun z:Space d×Space d=>(classicalKernel j (z.1-z.2)-classicalKernel j (-z.2))*f z.2):=
  (((classicalKernel_measurable j).comp (measurable_fst.sub measurable_snd)).sub
    ((classicalKernel_measurable j).comp measurable_snd.neg)).mul (hf.comp measurable_snd)

theorem tailCorrection_measurable {d:ℕ} (j:Fin d) (R:ℝ) {f:Space d→ℂ} (hf:Measurable f):
    Measurable (tailCorrection j R f):=
  ((kernelDiff_measurable j hf).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (outerRegion R))).measurable

theorem tail_integrable {d:ℕ} (hd:0< d) (j:Fin d) {R:ℝ} (hR:1≤ R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤ R):
    IntegrableOn (fun y=>(classicalKernel j (x-y)-classicalKernel j (-y))*f y) (outerRegion R):=by
  apply (((radialTail_integrable hd).const_mul (kernelDecayConstant d*‖x‖)).restrict (s:=outerRegion (d:=d) R)).mono'
    ((((classicalKernel_measurable j).comp (measurable_const.sub measurable_id)).sub
      ((classicalKernel_measurable j).comp measurable_id.neg)).mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (outerRegion_measurable (d:=d) R)] with y hy
  have hyR: R<‖y‖:=hy
  have hy0:y≠0:=norm_pos_iff.mp (by linarith)
  have hY:‖y‖∈Ioi (1:ℝ):=lt_of_le_of_lt hR hyR
  change ‖(classicalKernel j (x-y)-classicalKernel j (-y))*f y‖≤_
  rw [norm_mul,radialTail,indicator_of_mem hY,show (-(d:ℝ)-1)= -((d+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  calc
    _≤‖classicalKernel j (x-y)-classicalKernel j (-y)‖:=mul_le_of_le_one_right (norm_nonneg _) (hbd y)
    _≤ kernelDecayConstant d*‖x‖/‖y‖^(d+1):=classicalKernel_difference_decay j x y hy0 (hx.trans hyR.le)
    _=_:=by ring

theorem tailCorrection_bound {d:ℕ} (hd:0< d) (j:Fin d) {R:ℝ} (hR:1≤ R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤ R):
    ‖tailCorrection j R f x‖≤ kernelDecayConstant d*‖x‖*∫ y : Space d in outerRegion R,radialTail d ‖y‖:=by
  unfold tailCorrection
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (((radialTail_integrable hd).const_mul (kernelDecayConstant d*‖x‖)).restrict (s:=outerRegion (d:=d) R))
  filter_upwards [ae_restrict_mem (outerRegion_measurable (d:=d) R)] with y hy
  have hyR: R<‖y‖:=hy
  have hy0:y≠0:=norm_pos_iff.mp (by linarith)
  have hY:‖y‖∈Ioi (1:ℝ):=lt_of_le_of_lt hR hyR
  change ‖(classicalKernel j (x-y)-classicalKernel j (-y))*f y‖≤_
  rw [norm_mul,radialTail,indicator_of_mem hY,show (-(d:ℝ)-1)= -((d+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  calc
    _≤‖classicalKernel j (x-y)-classicalKernel j (-y)‖:=mul_le_of_le_one_right (norm_nonneg _) (hbd y)
    _≤ kernelDecayConstant d*‖x‖/‖y‖^(d+1):=classicalKernel_difference_decay j x y hy0 (hx.trans hyR.le)
    _=_:=by ring

theorem ring_integrable_kernel_origin {d:ℕ} (j:Fin d) {R T:ℝ} (hR:0< R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    IntegrableOn (fun y=>classicalKernel j (-y)*f y) (ringRegion R T):=by
  letI:IsFiniteMeasure (volume.restrict (ringRegion (d:=d) R T):Measure (Space d)):=⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show ringRegion (d:=d) R T⊆cutoffRegion T from fun _ h=>h.2)).trans_lt (cutoffRegion_finite T)⟩
  apply (integrable_const (rieszConstant d/R^d)).mono'
    (((classicalKernel_measurable j).comp measurable_neg).mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (ringRegion_measurable (d:=d) R T)] with y hy
  change ‖classicalKernel j (-y)*f y‖≤_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hbd y)).trans
    (classicalKernel_far_norm j (-y) hR (by simpa using hy.1.le))

theorem ring_integrable_kernel_x {d:ℕ} (j:Fin d) {R T:ℝ} (hR:0< R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤ R):
    IntegrableOn (fun y=>classicalKernel j (x-y)*f y) (ringRegion R T):=by
  letI:IsFiniteMeasure (volume.restrict (ringRegion (d:=d) R T):Measure (Space d)):=⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show ringRegion (d:=d) R T⊆cutoffRegion T from fun _ h=>h.2)).trans_lt (cutoffRegion_finite T)⟩
  apply (integrable_const (rieszConstant d/(R/2)^d)).mono'
    (((classicalKernel_measurable j).comp (measurable_const.sub measurable_id)).mul hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (ringRegion_measurable (d:=d) R T)] with y hy
  change ‖classicalKernel j (x-y)*f y‖≤_
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hbd y)).trans
  apply classicalKernel_far_norm _ _ (by positivity)
  have H:=norm_sub_norm_le y x
  rw [norm_sub_rev] at H
  change R/2≤‖x-y‖
  linarith [hy.1]

theorem tailCorrection_split {d:ℕ} (hd:0< d) (j:Fin d) {R T:ℝ} (hR:1≤ R) (hRT:R≤ T)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d) (hx:2*‖x‖≤ R):
    tailCorrection j R f x =
      (∫ y in ringRegion R T,classicalKernel j (x-y)*f y) -
      (∫ y in ringRegion R T,classicalKernel j (-y)*f y)+tailCorrection j T f x:=by
  let h:Space d→ℂ:=fun y=>(classicalKernel j (x-y)-classicalKernel j (-y))*f y
  have hsplit:ringRegion (d:=d) R T∪outerRegion T=outerRegion R:=by
    ext y;constructor
    · rintro (hy|hy)
      · exact hy.1
      · exact lt_of_le_of_lt hRT hy
    · intro hy
      by_cases hyT:‖y‖≤ T
      · exact Or.inl ⟨hy,hyT⟩
      · exact Or.inr (lt_of_not_ge hyT)
  have hdis:Disjoint (ringRegion (d:=d) R T) (outerRegion T):=Set.disjoint_left.mpr (fun y h1 h2=>(not_lt_of_ge h1.2) h2)
  have hI:=tail_integrable hd j hR hf hbd x hx
  have h1:IntegrableOn h (ringRegion R T):=hI.mono_set (fun _ h=>h.1)
  have h2:IntegrableOn h (outerRegion T):=hI.mono_set (fun y h=>lt_of_le_of_lt hRT h)
  unfold tailCorrection
  rw [←hsplit, setIntegral_union hdis (outerRegion_measurable T) h1 h2]
  have h3:=ring_integrable_kernel_x j (R:=R) (T:=T) (by linarith : 0< R) hf hbd x hx
  have h4:=ring_integrable_kernel_origin j (R:=R) (T:=T) (by linarith : 0< R) hf hbd
  rw [←integral_sub h3 h4]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by dsimp [h];ring

theorem localExtended_ae_overlap {d:ℕ} (hd:0< d) (j:Fin d) {R T:ℝ} (hR:1≤ R) (hRT:R≤ T)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    ∀ᵐ x ∂(volume:Measure (Space d)), 2*‖x‖≤ R →
      localExtended j T hf hbd x-localExtended j R hf hbd x=
      ∫ y in ringRegion R T,classicalKernel j (-y)*f y:=by
  let g:=ringCutoff R T f
  have hgM:Measurable g:=hf.indicator (ringRegion_measurable R T)
  have hg:Integrable g:=memLp_one_iff_integrable.mp (ringCutoff_memLp hRT hf hbd 1)
  have hg2:MemLp g 2 volume:=ringCutoff_memLp hRT hf hbd 2
  have he:=riesz_ae_classical_off_support j hg hgM hg2
  rw [show hg2.toLp g=cutoffL2 T hf hbd-cutoffL2 R hf hbd from ringCutoff_L2_sub hRT hf hbd] at he
  change ∀ᵐ x ∂volume, _ at he
  have hlin:riesz j (cutoffL2 T hf hbd-cutoffL2 R hf hbd)=riesz j (cutoffL2 T hf hbd)-riesz j (cutoffL2 R hf hbd):=
    (rieszCLM j).map_sub _ _
  rw [hlin] at he
  filter_upwards [he,Lp.coeFn_sub (riesz j (cutoffL2 T hf hbd)) (riesz j (cutoffL2 R hf hbd))] with x hE heC
  intro hx
  have hsep:∀ y,g y≠0→R/2≤‖x-y‖:=by
    intro y hy
    have hyR:y∈ringRegion R T:=by
      by_contra H
      exact hy (indicator_of_notMem H f)
    have H:=norm_sub_norm_le y x
    rw [norm_sub_rev] at H
    linarith [hyR.1]
  have HH:=hE ⟨R/2,by linarith,hsep⟩
  rw [heC,Pi.sub_apply,convolution_commute_source] at HH
  have hInt:convolution (classicalKernel j) g x=∫ y in ringRegion R T,classicalKernel j (x-y)*f y:=by
    rw [convolution_commute_source,←integral_indicator (ringRegion_measurable (d:=d) R T)]
    apply integral_congr_ae
    filter_upwards with y
    unfold g ringCutoff
    by_cases h:y∈ringRegion R T <;> simp [h]
  have Htail:=tailCorrection_split hd j hR hRT hf hbd x hx
  rw [convolution_commute_source] at hInt
  rw [hInt] at HH
  unfold localExtended
  rw [Htail]
  linear_combination HH

end
end R248.Actual

end

/-! ## R248.ActualLocalExtensionLimit -/

@[expose] public section

/-! The centered local extension is the strong local L² limit of the
physical compactly supported truncations modulo constants. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def tailMass (d:ℕ) (R:ℝ):ℝ:=∫ y : Space d in outerRegion R,radialTail d ‖y‖

theorem tailMass_nonneg (d:ℕ) (R:ℝ):0≤ tailMass d R:=by
  unfold tailMass
  apply integral_nonneg
  intro y
  change 0≤ radialTail d ‖y‖
  unfold radialTail
  by_cases hy:‖y‖∈Ioi (1:ℝ)
  · rw [indicator_of_mem hy]
    positivity
  · rw [indicator_of_notMem hy]

theorem tailMass_tendsto {d:ℕ} (hd:0< d) (R:ℝ):
    Tendsto (fun n:ℕ=>tailMass d (R+n)) atTop (𝓝 0):=by
  unfold tailMass
  simp_rw [←integral_indicator (outerRegion_measurable (d:=d) _)]
  suffices H:Tendsto (fun (n:ℕ)=>∫ y:Space d,(outerRegion (R+n)).indicator (fun y=>radialTail d ‖y‖) y)
      atTop (𝓝 (∫ _ : Space d,(0:ℝ))) by simpa using H
  refine tendsto_integral_of_dominated_convergence (fun y=>‖radialTail d ‖y‖‖)
    (fun n=>(((radialTail_measurable d).comp continuous_norm.measurable).indicator (outerRegion_measurable (d:=d) _)).aestronglyMeasurable)
    (radialTail_integrable hd).norm ?_ ?_
  · intro n
    filter_upwards with y
    by_cases h:y∈outerRegion (R+n) <;> simp [h]
  · filter_upwards with y
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_gt (‖y‖-R)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnr:(N:ℝ)≤ n:=by exact_mod_cast hn
    have h:y∉outerRegion (R+n):=by intro hy;change R+(n:ℝ)<‖y‖ at hy;linarith
    simp [h]

theorem kernelDecayConstant_nonneg (d:ℕ):0≤ kernelDecayConstant d:=by unfold kernelDecayConstant;have :=rieszConstant_pos d;positivity

theorem localExtended_memLp {d:ℕ} (hd:0< d) (j:Fin d) {R:ℝ} (hR:1≤ R)
    {S:Set (Space d)} (hS:MeasurableSet S) (hSf:volume S<∞) (hSR:∀ x∈S,2*‖x‖≤ R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    MemLp (localExtended j R hf hbd) 2 (volume.restrict S):=by
  unfold localExtended
  apply ((Lp.memLp (riesz j (cutoffL2 R hf hbd))).restrict S).add
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hSf⟩
  apply (memLp_const (kernelDecayConstant d*(R/2)*tailMass d R)).mono'
    (tailCorrection_measurable j R hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with x hx
  have H:=tailCorrection_bound hd j hR hf hbd x (hSR x hx)
  change ‖tailCorrection j R f x‖≤ kernelDecayConstant d*‖x‖*tailMass d R at H
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hSR x hx]) (kernelDecayConstant_nonneg d)) (tailMass_nonneg d R))

def extendedLocalLp {d:ℕ} (hd:0< d) (j:Fin d) {R:ℝ} (hR:1≤ R)
    {S:Set (Space d)} (hS:MeasurableSet S) (hSf:volume S<∞) (hSR:∀ x∈S,2*‖x‖≤ R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):Lp ℂ 2 (volume.restrict S):=
  (localExtended_memLp hd j hR hS hSf hSR hf hbd).toLp _

def originRingConstant {d:ℕ} (j:Fin d) (R T:ℝ) (f:Space d→ℂ):ℂ:=
  ∫ y in ringRegion R T,classicalKernel j (-y)*f y

def correctedCutoff {d:ℕ} (j:Fin d) (R T:ℝ) {f:Space d→ℂ}
    (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d):ℂ:=
  riesz j (cutoffL2 T hf hbd) x-originRingConstant j R T f

theorem correctedCutoff_memLp {d:ℕ} (j:Fin d) (R T:ℝ)
    {S:Set (Space d)} (hSf:volume S<∞)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    MemLp (correctedCutoff j R T hf hbd) 2 (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hSf⟩
  exact ((Lp.memLp _).restrict S).sub (memLp_const _)

def correctedLocalLp {d:ℕ} (j:Fin d) (R T:ℝ) {S:Set (Space d)} (hSf:volume S<∞)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):Lp ℂ 2 (volume.restrict S):=
  (correctedCutoff_memLp j R T hSf hf hbd).toLp _

theorem extended_minus_corrected_ae {d:ℕ} (hd:0< d) (j:Fin d) {R T:ℝ} (hR:1≤ R) (hRT:R≤ T)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    ∀ᵐ x ∂(volume:Measure (Space d)), 2*‖x‖≤ R →
      localExtended j R hf hbd x-correctedCutoff j R T hf hbd x=tailCorrection j T f x:=by
  filter_upwards [localExtended_ae_overlap hd j hR hRT hf hbd] with x hx
  intro hx1
  have H:=hx hx1
  unfold correctedCutoff originRingConstant
  change riesz j (cutoffL2 T hf hbd) x+tailCorrection j T f x-localExtended j R hf hbd x=_ at H
  linear_combination -H

theorem extendedLocalLp_tendsto {d:ℕ} (hd:0< d) (j:Fin d) {R:ℝ} (hR:1≤ R)
    {S:Set (Space d)} (hS:MeasurableSet S) (hSf:volume S<∞) (hSR:∀ x∈S,2*‖x‖≤ R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    Tendsto (fun n:ℕ=>correctedLocalLp j R (R+n) hSf hf hbd) atTop
      (𝓝 (extendedLocalLp hd j hR hS hSf hSR hf hbd)):=by
  let μ:Measure (Space d):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using hSf⟩
  let G:=extendedLocalLp hd j hR hS hSf hSR hf hbd
  let F:ℕ→Lp ℂ 2 μ:=fun n=>correctedLocalLp j R (R+n) hSf hf hbd
  let u:Lp ℂ 2 μ:=(memLp_const (1:ℂ)).toLp _
  let B:ℕ→ℝ:=fun n=>kernelDecayConstant d*(R/2)*tailMass d (R+n)
  have hdiff:∀ n,‖F n-G‖≤ B n*‖u‖:=by
    intro n
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hRT:R≤ R+(n:ℝ):=le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hAE:=ae_restrict_of_ae (extended_minus_corrected_ae hd j hR hRT hf hbd) (s:=S)
    filter_upwards [hAE,ae_restrict_mem hS,Lp.coeFn_sub (F n) G,
      (localExtended_memLp hd j hR hS hSf hSR hf hbd).coeFn_toLp,
      (correctedCutoff_memLp j R (R+n) hSf hf hbd).coeFn_toLp,
      (memLp_const (1:ℂ) (μ:=μ) (p:=2)).coeFn_toLp] with x hE hx hs hG hF hu
    rw [hs,Pi.sub_apply,show G x=localExtended j R hf hbd x from hG,
      show F n x=correctedCutoff j R (R+n) hf hbd x from hF,show u x=1 from hu,norm_one,mul_one,norm_sub_rev,hE (hSR x hx)]
    have H:=tailCorrection_bound hd j (by linarith : 1≤ R+(n:ℝ)) hf hbd x ((hSR x hx).trans hRT)
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hSR x hx]) (kernelDecayConstant_nonneg d)) (tailMass_nonneg d _))
  have hB:Tendsto (fun n=>B n*‖u‖) atTop (𝓝 0):=by
    unfold B
    simpa using ((tendsto_const_nhds (x:=kernelDecayConstant d*(R/2))).mul (tailMass_tendsto hd R)).mul
      (tendsto_const_nhds (x:=‖u‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) hdiff hB

end
end R248.Actual

end

/-! ## R248.ActualRieszDivergence -/

@[expose] public section

/-! Actual vector L² energy and Riesz divergence. The contraction constant
is exactly one, with no dimension factor from summing coordinates. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem finite_lp_sum_ae {d:ℕ} {ι:Type*} (s:Finset ι) (f:ι→L2Space d):
    (∑ i∈s,f i: L2Space d)=ᵐ[volume] fun x=>∑ i∈s,f i x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx
    exact hx
  | insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),ih] with x hx hx'
    rw [hx,Pi.add_apply,hx']

def rieszDivergence {d:ℕ} (A:Fin d→L2Space d):L2Space d:=
  ∑ j:Fin d,riesz j (A j)

theorem riesz_divergence_fourier_ae {d:ℕ} (A:Fin d→L2Space d):
    R493.actualFourierL2 d (rieszDivergence A)=ᵐ[volume]
      fun ξ=>∑ j:Fin d,multiplier j ξ*(R493.actualFourierL2 d (A j)) ξ:=by
  classical
  unfold rieszDivergence
  rw [map_sum]
  have H:∀ᵐ ξ ∂(volume:Measure (Space d)),∀ j,
      (R493.actualFourierL2 d (riesz j (A j))) ξ=multiplier j ξ*(R493.actualFourierL2 d (A j)) ξ:=by
    rw [ae_all_iff]
    intro j
    rw [riesz_fourier]
    exact frequencyMultiply_ae _ _ _ _
  filter_upwards [finite_lp_sum_ae Finset.univ (fun j=>R493.actualFourierL2 d (riesz j (A j))),H] with ξ h1 h2
  rw [h1]
  exact Finset.sum_congr rfl (fun j _=>h2 j)

theorem riesz_divergence_pointwise_sq {d:ℕ} (ξ:Space d) (a:Fin d→ℂ):
    ‖∑ j:Fin d,multiplier j ξ*a j‖^2≤∑ j:Fin d,‖a j‖^2:=by
  calc
    _≤(∑ j:Fin d,‖multiplier j ξ*a j‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _=(∑ j:Fin d,‖multiplier j ξ‖*‖a j‖)^2:=by simp only [norm_mul]
    _≤(∑ j:Fin d,‖multiplier j ξ‖^2)*(∑ j:Fin d,‖a j‖^2):=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _≤_:=mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (multiplier_vector_sq_le ξ)

theorem riesz_divergence_energy_le {d:ℕ} (A:Fin d→L2Space d):
    ‖rieszDivergence A‖^2≤∑ j:Fin d,‖A j‖^2:=by
  let F:=R493.actualFourierL2 d (rieszDivergence A)
  let G:Fin d→L2Space d:=fun j=>R493.actualFourierL2 d (A j)
  rw [←(R493.actualFourierL2 d).norm_map (rieszDivergence A)]
  change ‖F‖^2≤_
  have hG:∀ j,‖A j‖=‖G j‖:=fun j=>(R493.actualFourierL2 d).norm_map (A j) |>.symm
  simp only [hG]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  apply integral_mono_ae (l2_norm_sq_integrable F) (integrable_finsetSum _ (fun _ _=>l2_norm_sq_integrable _))
  filter_upwards [riesz_divergence_fourier_ae A] with ξ hξ
  change ‖F ξ‖^2≤∑ j:Fin d,‖G j ξ‖^2
  rw [show F ξ=∑ j:Fin d,multiplier j ξ*G j ξ from hξ]
  exact riesz_divergence_pointwise_sq ξ _

theorem riesz_divergence_pairing {d:ℕ} (A:Fin d→L2Space d) (f:L2Space d):
    inner ℂ (rieszDivergence A) f= -∑ j:Fin d,inner ℂ (A j) (riesz j f):=by
  unfold rieszDivergence
  rw [sum_inner,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _=>riesz_skew_adjoint j _ _)

end
end R248.Actual

end

/-! ## R248.ActualBMOAtoms -/

@[expose] public section

/-! Exact local quadratic oscillation duality with supported, mean-zero
Lebesgue L² vector atoms. No abstract operator-norm bridge is assumed. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem regionVolume_pos {d:ℕ} (S:Set (Space d)) (hp:0 < volume S) (hf:volume S<∞):
    0 < regionVolume S:=ENNReal.toReal_pos hp.ne' hf.ne

theorem finite_local_osc_one_le_two {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d))
    (hpos:0 < volume S) (hfin:volume S<∞) (g:ι → L2Space d):
    localOscillation .one S g ≤ localOscillation .two S g:=by
  let μ:Measure (Space d):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by simp [μ,hfin]⟩
  let v:=regionVolume S
  have hv:0 < v:=regionVolume_pos S hpos hfin
  let h:Space d → ℝ:=fun x=>Real.sqrt (oscillationSq S g x)
  let E:=oscillationSq S g
  have hH:Integrable h μ:=oscillationRoot_integrable S hfin g
  have hE:Integrable E μ:=oscillationSq_integrable S hfin g
  have hs:∀ x,h x^2=E x:=fun x=>Real.sq_sqrt (oscillationSq_nonneg S g x)
  let a:=v⁻¹*∫ x,h x ∂μ
  have ha:0 ≤ a:=mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _=>Real.sqrt_nonneg _)
  have hI:Integrable (fun x=>h x^2) μ:=hE.congr (Eventually.of_forall fun x=>(hs x).symm)
  have hn:0 ≤ ∫ x,(h x-a)^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have he:(fun x=>(h x-a)^2)=(fun x=>(h x^2-2*a*h x)+a^2):=by ext x;ring
  have hSub:Integrable (fun x=>h x^2-2*a*h x) μ:=hI.sub (hH.const_mul (2*a))
  rw [he,integral_add hSub (integrable_const (a^2)),integral_sub hI (hH.const_mul (2*a)),
    integral_const_mul,integral_const] at hn
  simp only [Measure.real,μ,Measure.restrict_apply_univ] at hn
  change 0 ≤ (∫ x,h x^2 ∂μ)-2*a*(∫ x,h x ∂μ)+v*a^2 at hn
  have haeq:a*v=∫ x,h x ∂μ:=by dsimp [a];field_simp
  have hsq:a^2 ≤ v⁻¹*(∫ x,E x ∂μ):=by
    -- This is the actual mean-square inequality on the probability-normalized set.
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hv).mpr
    rw [show (∫ x,h x^2 ∂μ)=∫ x,E x ∂μ from integral_congr_ae (Eventually.of_forall hs)] at hn
    rw [←haeq] at hn
    nlinarith
  change a ≤ Real.sqrt (v⁻¹*∫ x,E x ∂μ)
  exact (Real.le_sqrt ha (mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun x=>oscillationSq_nonneg S g x))).mpr hsq

def centeredIndicatorMem {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):
    MemLp (S.indicator (centeredCoord S g)) 2 volume :=
  (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (centeredCoord_memLp_restrict S hfin g)

def centeredL2 {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):L2Space d:=
  (centeredIndicatorMem S hS hfin g).toLp (S.indicator (centeredCoord S g))

theorem centeredL2_ae {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):
    centeredL2 S hS hfin g=ᵐ[volume] S.indicator (centeredCoord S g):=
  (centeredIndicatorMem S hS hfin g).coeFn_toLp

theorem centeredL2_energy {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):
    ‖centeredL2 S hS hfin g‖^2=∫ x in S,‖centeredCoord S g x‖^2:=by
  rw [l2_norm_sq_integral,←integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [centeredL2_ae S hS hfin g] with x hx
  rw [hx]
  by_cases h:x∈S <;> simp [h]

theorem centeredL2_integral_zero {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hpos:0 < volume S)
    (hfin:volume S<∞) (g:L2Space d):
    ∫ x in S,centeredL2 S hS hfin g x=0:=by
  rw [←centeredCoord_mean_zero S hS hpos hfin g]
  apply integral_congr_ae
  have h:=ae_restrict_of_ae (s:=S) (centeredL2_ae S hS hfin g)
  filter_upwards [h,ae_restrict_mem hS] with x hx hmem
  rw [hx,Set.indicator_of_mem hmem]

theorem centeredL2_inner_self_of_original {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S)
    (hpos:0 < volume S) (hfin:volume S<∞) (g:L2Space d):
    inner ℂ (centeredL2 S hS hfin g) g= (∫ x in S,‖centeredCoord S g x‖^2:ℝ):=by
  rw [L2.inner_def]
  let μ:Measure (Space d):=volume.restrict S
  let a:=localMean S g
  let u:=centeredCoord S g
  have hA:Integrable (fun x=>star (u x)) μ:=
    (centeredCoord_integrable_restrict S hfin g).norm.mono' (continuous_star.comp_aestronglyMeasurable (centeredCoord_integrable_restrict S hfin g).aestronglyMeasurable) (Eventually.of_forall fun x=>by simp [u])
  have hU:Integrable (fun x=>‖u x‖^2) μ:=(centeredCoord_memLp_restrict S hfin g).integrable_norm_pow (by norm_num:2≠0)
  have hQ:Integrable (fun x=>(‖u x‖^2:ℝ):Space d → ℂ) μ:=hU.ofReal
  have he:(∫ x,inner ℂ (centeredL2 S hS hfin g x) (g x))=
      ∫ x in S,((‖u x‖^2:ℝ):ℂ)+a*star (u x):=by
    rw [←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [centeredL2_ae S hS hfin g] with x hx
    rw [RCLike.inner_apply,hx]
    by_cases hm:x∈S
    · simp only [Set.indicator_of_mem hm]
      change g x*star (u x)=((‖u x‖^2:ℝ):ℂ)+a*star (u x)
      rw [show g x=u x+a from by dsimp [u,centeredCoord,a];ring,add_mul]
      congr 1
      change u x*(starRingEnd ℂ) (u x)=_
      rw [Complex.mul_conj',←Complex.ofReal_pow]
    · simp [hm]
  rw [he,integral_add hQ (hA.const_mul _),integral_const_mul]
  have hzero:∫ x in S,star (u x)=0:=by
    change (∫ x in S,(starRingEnd ℂ) (u x))=0
    rw [integral_conj,show (∫ x in S,u x)=0 from centeredCoord_mean_zero S hS hpos hfin g,map_zero]
  rw [hzero,mul_zero,add_zero]
  norm_cast

def IsBMOAtom {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (A:ι → L2Space d):Prop:=
  (∀ i,∀ᵐ x ∂volume,x∉S → A i x=0) ∧ 
  (∀ i,∫ x in S,A i x=0) ∧ 
  ∑ i,‖A i‖^2 ≤ (regionVolume S)⁻¹

theorem actual_oscillation_atom {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d))
    (hS:MeasurableSet S) (hpos:0 < volume S) (hfin:volume S<∞) (g:ι → L2Space d):
    ∃ A:ι → L2Space d,IsBMOAtom S A ∧ 
      ∑ i,inner ℂ (A i) (g i)=(localOscillation .two S g:ℂ):=by
  classical
  let v:=regionVolume S
  have hv:0 < v:=regionVolume_pos S hpos hfin
  let M:=localOscillation .two S g
  have hM:0 ≤ M:=localOscillation_nonneg .two S g
  by_cases hm:M=0
  · refine ⟨fun _=>0,⟨?_,?_,?_⟩,?_⟩
    · intro i
      filter_upwards [Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx _
      exact hx
    · intro i
      have h:=ae_restrict_of_ae (s:=S) (Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d)))
      rw [integral_congr_ae h];simp
    · simp [inv_nonneg.mpr hv.le,v]
    · simp [show localOscillation .two S g=0 from hm]
  · let b:ℝ:=(v*M)⁻¹
    have hb:0 < b:=inv_pos.mpr (mul_pos hv (lt_of_le_of_ne hM (Ne.symm hm)))
    let A:ι → L2Space d:=fun i=>(b:ℂ) • centeredL2 S hS hfin (g i)
    have hMs:M^2=v⁻¹*∫ x in S,oscillationSq S g x:=Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _=>oscillationSq_nonneg S g _))
    have hsum:(∑ i,‖centeredL2 S hS hfin (g i)‖^2)=v*M^2:=by
      simp_rw [centeredL2_energy]
      rw [←integral_finsetSum _ (fun i _=>(centeredCoord_memLp_restrict S hfin (g i)).integrable_norm_pow (by norm_num:2≠0))]
      change (∫ x in S,oscillationSq S g x)=v*M^2
      rw [hMs,←mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
    have hA:∀ i,A i=ᵐ[volume] fun x=>(b:ℂ)*S.indicator (centeredCoord S (g i)) x:=by
      intro i
      filter_upwards [Lp.coeFn_smul (b:ℂ) (centeredL2 S hS hfin (g i)),centeredL2_ae S hS hfin (g i)] with x h1 h2
      change ((b:ℂ) • centeredL2 S hS hfin (g i)) x=_
      rw [h1,Pi.smul_apply,h2,smul_eq_mul]
    refine ⟨A,⟨?_,?_,?_⟩,?_⟩
    · intro i
      filter_upwards [hA i] with x hx hxnot
      rw [hx,Set.indicator_of_notMem hxnot,mul_zero]
    · intro i
      have H:=ae_restrict_of_ae (s:=S) (hA i)
      rw [integral_congr_ae H,integral_const_mul]
      have hi:(∫ x in S,S.indicator (centeredCoord S (g i)) x)=0:=by
        rw [←centeredCoord_mean_zero S hS hpos hfin (g i)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hS] with x hx
        exact Set.indicator_of_mem hx _
      rw [hi,mul_zero]
    · simp only [A,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,mul_pow,←Finset.mul_sum,hsum]
      change b^2*(v*M^2) ≤ v⁻¹
      have he:b^2*(v*M^2)=v⁻¹:=by dsimp [b];field_simp [hv.ne',hm] <;> ring
      exact he.le
    · simp only [A,inner_smul_left,Complex.conj_ofReal,centeredL2_inner_self_of_original S hS hpos hfin,←Finset.mul_sum]
      have he:(∑ i,(∫ x in S,‖centeredCoord S (g i) x‖^2:ℝ):ℂ)=((v*M^2:ℝ):ℂ):=by
        rw [←Complex.ofReal_sum]
        congr 1
        rw [←integral_finsetSum _ (fun i _=>(centeredCoord_memLp_restrict S hfin (g i)).integrable_norm_pow (by norm_num:2≠0))]
        change (∫ x in S,oscillationSq S g x)=_
        rw [hMs,←mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
      rw [he,←Complex.ofReal_mul]
      congr 1
      change b*(v*M^2)=M
      dsimp [b]
      field_simp [hv.ne',hm] <;> ring

end
end R248.Actual

end

/-! ## R248.ActualExtendedOscillation -/

@[expose] public section

/-! Strong local L² continuity and exact equality of oscillations under
local representatives differing by constants. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2200000

variable {d:ℕ}
variable (S:Set (Space d)) (hS:MeasurableSet S)

def localLift (f:Lp ℂ 2 (volume.restrict S)):L2Space d:=
  ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (Lp.memLp f)).toLp (S.indicator f)

theorem localLift_ae (f:Lp ℂ 2 (volume.restrict S)):
    localLift S hS f=ᵐ[volume.restrict S] f:=by
  have H:=ae_restrict_of_ae (s:=S) (((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp)
  filter_upwards [H,ae_restrict_mem hS] with x hx hxS
  exact hx.trans (indicator_of_mem hxS _)

def restrictedMean (f:Lp ℂ 2 (volume.restrict S)):ℂ:=
  (regionVolume S)⁻¹ • ∫ x in S,f x

theorem restrictedMean_continuous (hfin:volume S<∞):
    Continuous (restrictedMean S):=by
  let μ:Measure (Space d):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using hfin⟩
  let u:Lp ℂ 2 μ:=Lp.const 2 μ 1
  have hEq:∀ f:Lp ℂ 2 μ,inner ℂ u f=∫ x,f x ∂μ:=by
    intro f
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p:=2) μ (1:ℂ)] with x hx
    rw [RCLike.inner_apply,show u x=1 from hx,map_one,mul_one]
  unfold restrictedMean
  have he:(fun f:Lp ℂ 2 μ=>∫ x,f x ∂μ)=fun f=>inner ℂ u f:=funext fun f=>(hEq f).symm
  change Continuous (fun f:Lp ℂ 2 μ=>(regionVolume S)⁻¹ • ∫ x,f x ∂μ)
  have hcont:Continuous (fun f:Lp ℂ 2 μ=>inner ℂ u f):=continuous_const.inner continuous_id
  rw [←he] at hcont
  exact hcont.const_smul ((regionVolume S)⁻¹)

def restrictedCentered (hfin:volume S<∞) (f:Lp ℂ 2 (volume.restrict S)):Lp ℂ 2 (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  exact f-Lp.const 2 (volume.restrict S) (restrictedMean S f)

theorem restrictedCentered_ae (hfin:volume S<∞) (f:Lp ℂ 2 (volume.restrict S)):
    restrictedCentered S hfin f=ᵐ[volume.restrict S] fun x=>f x-restrictedMean S f:=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have h:=Lp.coeFn_sub f (Lp.const 2 (volume.restrict S) (restrictedMean S f))
  filter_upwards [h,Lp.coeFn_const (p:=2) (volume.restrict S) (restrictedMean S f)] with x hx hy
  change (f-Lp.const 2 (volume.restrict S) (restrictedMean S f)) x=_
  rw [hx,Pi.sub_apply]
  exact congrArg (fun y=>f x-y) hy

theorem restrictedCentered_continuous (hfin:volume S<∞):
    Continuous (restrictedCentered S hfin):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  change Continuous (fun f:Lp ℂ 2 (volume.restrict S)=>f-Lp.constL 2 (volume.restrict S) ℝ (restrictedMean S f))
  exact continuous_id.sub ((Lp.constL 2 (volume.restrict S) ℝ).continuous.comp (restrictedMean_continuous S hfin))

theorem generic_l2_norm_sq {μ:Measure (Space d)} (f:Lp ℂ 2 μ):‖f‖^2=∫ x,‖f x‖^2 ∂μ:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem localOscillation_ae_add_constant {ι:Type*} [Fintype ι] (hpos:0< volume S) (hfin:volume S<∞)
    (p:OscExponent) (f g:ι→L2Space d) (c:ι→ℂ)
    (he:∀ i,f i=ᵐ[volume.restrict S] fun x=>g i x+c i):
    localOscillation p S f=localOscillation p S g:=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have hv:regionVolume S≠0:=(regionVolume_pos S hpos hfin).ne'
  have hMean:∀ i,localMean S (f i)=localMean S (g i)+c i:=by
    intro i
    unfold localMean
    rw [integral_congr_ae (he i),integral_add (((Lp.memLp (g i)).restrict S).integrable (by norm_num))
        (integrable_const _),integral_const,Measure.real,Measure.restrict_apply_univ,smul_add]
    change (regionVolume S)⁻¹ • (∫ x in S,g i x)+(regionVolume S)⁻¹ • (regionVolume S • c i)=_
    rw [smul_smul,inv_mul_cancel₀ hv,one_smul]
  have hCoord:∀ i,centeredCoord S (f i)=ᵐ[volume.restrict S] centeredCoord S (g i):=by
    intro i
    filter_upwards [he i] with x hx
    unfold centeredCoord
    rw [hx,hMean]
    abel
  have hE:oscillationSq S f=ᵐ[volume.restrict S] oscillationSq S g:=by
    have H:=ae_all_iff.2 hCoord
    filter_upwards [H] with x hx
    unfold oscillationSq
    exact Finset.sum_congr rfl fun i _=>congrArg (fun z:ℂ=>‖z‖^2) (hx i)
  cases p with
  | one=>
    simp only [localOscillation]
    have H:(fun x=>Real.sqrt (oscillationSq S f x))=ᵐ[volume.restrict S] (fun x=>Real.sqrt (oscillationSq S g x)):=hE.mono (fun x hx=>congrArg Real.sqrt hx)
    rw [integral_congr_ae H]
  | two=>
    simp only [localOscillation]
    rw [integral_congr_ae hE]

theorem localLift_osc_two_formula {ι:Type*} [Fintype ι] (hfin:volume S<∞)
    (f:ι→Lp ℂ 2 (volume.restrict S)):
    localOscillation .two S (fun i=>localLift S hS (f i))=
      Real.sqrt ((regionVolume S)⁻¹*∑ i,‖restrictedCentered S hfin (f i)‖^2):=by
  have hM:∀ i,localMean S (localLift S hS (f i))=restrictedMean S (f i):=by
    intro i
    unfold localMean restrictedMean
    rw [integral_congr_ae (localLift_ae S hS (f i))]
  have hCoord:∀ i,centeredCoord S (localLift S hS (f i))=ᵐ[volume.restrict S] restrictedCentered S hfin (f i):=by
    intro i
    filter_upwards [localLift_ae S hS (f i),restrictedCentered_ae S hfin (f i)] with x hx hy
    unfold centeredCoord
    rw [hx,hM,hy]
  have hSum:(∫ x in S,oscillationSq S (fun i=>localLift S hS (f i)) x)=
      ∑ i,‖restrictedCentered S hfin (f i)‖^2:=by
    unfold oscillationSq
    rw [integral_finsetSum _ (fun i _=>(centeredCoord_memLp_restrict S hfin (localLift S hS (f i))).integrable_norm_pow (by norm_num:2≠0))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [generic_l2_norm_sq]
    have H:(fun x=>‖centeredCoord S (localLift S hS (f i)) x‖^2)=ᵐ[volume.restrict S]
        (fun x=>‖restrictedCentered S hfin (f i) x‖^2):=(hCoord i).mono (fun x hx=>congrArg (fun z:ℂ=>‖z‖^2) hx)
    exact integral_congr_ae H
  change Real.sqrt ((regionVolume S)⁻¹* (∫ x in S,oscillationSq S (fun i=>localLift S hS (f i)) x))=_
  rw [hSum]

theorem localLift_osc_two_continuous {ι:Type*} [Fintype ι] (hfin:volume S<∞):
    Continuous (fun f:ι→Lp ℂ 2 (volume.restrict S)=>localOscillation .two S (fun i=>localLift S hS (f i))):=by
  simp_rw [localLift_osc_two_formula S hS hfin]
  exact Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_finsetSum _ fun i _=>((restrictedCentered_continuous S hfin).comp (continuous_apply i)).norm.pow 2))

end
end R248.Actual

end

/-! ## R248.ActualFullNorm -/

@[expose] public section

/-! Genuine all bounded measurable inputs, not just the truncated L²
norm. Overlap invariance identifies all admissible cutoffs modulo a
constant in each coordinate. -/
namespace R248.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def BoundedData (d:ℕ):Type:= {f:Space d→ℂ // Measurable f ∧ ∀ x,‖f x‖≤1}

def admissibleCutoffs {d:ℕ} (S:Set (Space d)):Type:={R:ℝ // 1≤ R ∧ ∀ x∈S,2*‖x‖≤ R}

def fullLocalRep {d:ℕ} (hd:0< d) (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0< r})
    (f:BoundedData d) (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):L2Space d:=
  localLift (geometricRegion b c r.val) (geometricRegion_closed b c r.val).measurableSet
    (extendedLocalLp hd j R.property.1 (geometricRegion_closed b c r.val).measurableSet
      (region_volume_pos_finite b c r.val r.property).2 R.property.2 f.property.1 f.property.2)

def fullRieszNorm {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):ℝ≥0∞:=
  ⨆ (f:BoundedData d) (c:Space d) (r:{r:ℝ // 0< r}) (R:admissibleCutoffs (geometricRegion b c r.val)),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun _:Fin 1=>fullLocalRep hd b c r f R j))

def fullRieszVectorNorm {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent):ℝ≥0∞:=
  ⨆ (f:BoundedData d) (c:Space d) (r:{r:ℝ // 0< r}) (R:admissibleCutoffs (geometricRegion b c r.val)),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f R))

theorem fullLocalRep_ae {d:ℕ} (hd:0< d) (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0< r})
    (f:BoundedData d) (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):
    fullLocalRep hd b c r f R j=ᵐ[volume.restrict (geometricRegion b c r.val)]
      localExtended j R.val f.property.1 f.property.2:=by
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hfin:volume S<∞:=(region_volume_pos_finite b c r.val r.property).2
  have H:=localLift_ae S hS (extendedLocalLp hd j R.property.1 hS hfin R.property.2 f.property.1 f.property.2)
  exact H.trans (localExtended_memLp hd j R.property.1 hS hfin R.property.2 f.property.1 f.property.2).coeFn_toLp

theorem admissibleCutoffs_nonempty {d:ℕ} (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0< r}):
    Nonempty (admissibleCutoffs (geometricRegion b c r.val)):=by
  refine ⟨⟨max 1 (2*(‖c‖+r.val*Real.sqrt d)),le_max_left _ _,?_⟩⟩
  intro x hx
  have H:‖x-c‖≤ r.val*Real.sqrt d:=by
    simpa [Metric.mem_closedBall,dist_eq_norm] using geometricRegion_bounded b c r.property.le hx
  have Hn:=norm_add_le (x-c) c
  rw [sub_add_cancel] at Hn
  exact (by linarith : 2*‖x‖≤2*(‖c‖+r.val*Real.sqrt d)).trans (le_max_right _ _)

theorem fullLocalRep_overlap_osc {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent)
    (c:Space d) (r:{r:ℝ // 0< r}) (f:BoundedData d)
    (R T:admissibleCutoffs (geometricRegion b c r.val)):
    localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f T)=
      localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f R):=by
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hP:=region_volume_pos_finite b c r.val r.property
  have hOrdered (U V:admissibleCutoffs S) (hUV:U.val≤ V.val):
      localOscillation p S (fullLocalRep hd b c r f V)=localOscillation p S (fullLocalRep hd b c r f U):=by
    apply localOscillation_ae_add_constant S hP.1 hP.2 p _ _
      (fun j=>originRingConstant j U.val V.val f.val)
    intro i
    have hE:=ae_restrict_of_ae (s:=S) (localExtended_ae_overlap hd i U.property.1 hUV f.property.1 f.property.2)
    filter_upwards [hE,ae_restrict_mem hS,fullLocalRep_ae hd b c r f U i,fullLocalRep_ae hd b c r f V i] with x he hx hu hv
    rw [hv,hu]
    have H:=he (U.property.2 x hx)
    unfold originRingConstant
    linear_combination H
  rcases le_total R.val T.val with h|h
  · exact hOrdered R T h
  · exact (hOrdered T R h).symm

theorem full_scalar_le_vector {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    fullRieszNorm hd b p j≤ fullRieszVectorNorm hd b p:=by
  unfold fullRieszNorm fullRieszVectorNorm
  apply iSup_le;intro f
  apply iSup_le;intro c
  apply iSup_le;intro r
  apply iSup_le;intro R
  have H:=finite_local_coordinate_le p (geometricRegion b c r.val) (region_volume_pos_finite b c _ r.property).2
    (fullLocalRep hd b c r f R) j
  exact (ENNReal.ofReal_le_ofReal H).trans (le_iSup_of_le f (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl))))

theorem full_vector_of_truncated_two_bound {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent)
    {L:ℝ} (hL:0≤ L) (h:truncatedRieszVectorNorm d b .two≤ ENNReal.ofReal L):
    fullRieszVectorNorm hd b p≤ ENNReal.ofReal L:=by
  unfold fullRieszVectorNorm
  apply iSup_le;intro f
  apply iSup_le;intro c
  apply iSup_le;intro r
  apply iSup_le;intro R
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hP:=region_volume_pos_finite b c r.val r.property
  let μ:Measure (Space d):=volume.restrict S
  let F:ℕ→Fin d→Lp ℂ 2 μ:=fun n j=>correctedLocalLp j R.val (R.val+n) hP.2 f.property.1 f.property.2
  let G:Fin d→Lp ℂ 2 μ:=fun j=>extendedLocalLp hd j R.property.1 hS hP.2 R.property.2 f.property.1 f.property.2
  have hT:Tendsto F atTop (𝓝 G):=tendsto_pi_nhds.mpr (fun j=>extendedLocalLp_tendsto hd j R.property.1 hS hP.2 R.property.2 f.property.1 f.property.2)
  have hOsc:Tendsto (fun n=>localOscillation .two S (fun j=>localLift S hS (F n j))) atTop
      (𝓝 (localOscillation .two S (fullLocalRep hd b c r f R))):=
    ((localLift_osc_two_continuous S hS hP.2).continuousAt.tendsto.comp hT)
  have hN:∀ n,localOscillation .two S (fun j=>localLift S hS (F n j))≤ L:=by
    intro n
    let g:=cutoffL2 (R.val+n) f.property.1 f.property.2
    have hgb:g∈boundedL2Inputs d:=cutoffL2_bounded _ f.property.1 f.property.2
    have hEq:=localOscillation_ae_add_constant S hP.1 hP.2 .two
        (fun j=>localLift S hS (F n j)) (fun j:Fin d=>riesz j g)
        (fun j=> -originRingConstant j R.val (R.val+n) f.val)
        (by
          intro i
          have H:=localLift_ae S hS (F n i)
          have hF: F n i=ᵐ[μ] correctedCutoff i R.val (R.val+n) f.property.1 f.property.2:=
             (correctedCutoff_memLp i R.val (R.val+n) hP.2 f.property.1 f.property.2).coeFn_toLp
          exact (H.trans hF).mono (fun x hx=>by rw [hx];rfl))
    rw [hEq]
    have hSup:ENNReal.ofReal (localOscillation .two S (fun j:Fin d=>riesz j g))≤ truncatedRieszVectorNorm d b .two:=
      le_iSup_of_le (⟨g,hgb⟩:boundedL2Inputs d) (le_iSup_of_le c (le_iSup_of_le r le_rfl))
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp (hSup.trans h)
  have hTwo:=le_of_tendsto hOsc (Eventually.of_forall hN)
  apply ENNReal.ofReal_le_ofReal
  cases p with
  | two=>exact hTwo
  | one=>exact (finite_local_osc_one_le_two S hP.1 hP.2 _).trans hTwo

theorem supported_L2_actual_extension {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent) (j:Fin d)
    (c:Space d) (r:{r:ℝ // 0< r}) (f:L2Space d) (hf:f∈boundedL2Inputs d)
    {B:ℝ} (hSupp:∀ᵐ x ∂volume,B<‖x‖→f x=0):
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun _:Fin 1=>riesz j f))≤ fullRieszNorm hd b p j:=by
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hP:=region_volume_pos_finite b c r.val r.property
  let g:Space d→ℂ:=(cutoffRegion B ∩ {x|‖f x‖≤1}).indicator f
  have hgM:Measurable g:=(Lp.stronglyMeasurable f).measurable.indicator
      ((cutoffRegion_measurable B).inter (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const))
  have hgB:∀ x,‖g x‖≤1:=by
    intro x
    unfold g
    by_cases hx:x∈cutoffRegion B ∩ {x:Space d|‖f x‖≤1}
    · rw [indicator_of_mem hx]
      exact hx.2
    · simp [hx]
  have hfg:g=ᵐ[volume] f:=by
    filter_upwards [hf,hSupp] with x hx hs
    unfold g
    by_cases h:‖x‖≤ B
    · exact indicator_of_mem (show x∈cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from ⟨h,hx⟩) _
    · rw [indicator_of_notMem (show x∉cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from fun H=>h H.1),hs (lt_of_not_ge h)]
  let G:BoundedData d:=⟨g,hgM,hgB⟩
  obtain ⟨R₀⟩:=admissibleCutoffs_nonempty b c r
  let R:admissibleCutoffs S:=⟨max R₀.val B,R₀.property.1.trans (le_max_left _ _),fun x hx=>(R₀.property.2 x hx).trans (le_max_left _ _)⟩
  have hCut:cutoffL2 R.val hgM hgB=f:=by
    apply Lp.ext
    filter_upwards [cutoffL2_ae R.val hgM hgB,hfg] with x hx hgf
    rw [hx]
    unfold cutoff
    by_cases h:x∈cutoffRegion R.val
    · rw [indicator_of_mem h,hgf]
    · have hOut:x∉cutoffRegion B:=fun H=>h (show ‖x‖≤ R.val from (show ‖x‖≤ B from H).trans (le_max_right _ _))
      have hz:g x=0:=indicator_of_notMem (show x∉cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from fun H=>hOut H.1) _
      rw [indicator_of_notMem h,←hgf,hz]
  have hTail:∀ x,tailCorrection j R.val g x=0:=by
    intro x
    unfold tailCorrection
    rw [integral_eq_zero_of_ae]
    filter_upwards [ae_restrict_mem (outerRegion_measurable (d:=d) R.val)] with y hy
    have hOut:y∉cutoffRegion B:=fun H=>not_lt_of_ge ((show ‖y‖≤ B from H).trans (le_max_right _ _)) hy
    have hz:g y=0:=indicator_of_notMem (show y∉cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from fun H=>hOut H.1) _
    rw [hz,mul_zero]
    rfl
  have hAE:fullLocalRep hd b c r G R j=ᵐ[volume.restrict S] riesz j f:=by
    filter_upwards [fullLocalRep_ae hd b c r G R j] with x hx
    change _=localExtended j R.val hgM hgB x at hx
    rw [hx]
    unfold localExtended
    rw [hCut,hTail,add_zero]
  have hEq:=localOscillation_ae_add_constant S hP.1 hP.2 p (fun _:Fin 1=>fullLocalRep hd b c r G R j)
      (fun _:Fin 1=>riesz j f) (fun _=>0) (fun _=>hAE.mono (fun x hx=>by dsimp only;rw [hx,add_zero]))
  unfold fullRieszNorm
  rw [←hEq]
  exact le_iSup_of_le G (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl)))

end
end R248.Actual

end
