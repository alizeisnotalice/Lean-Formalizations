module

public import R248.ActualIntervalDerivatives
public import R245.ActualBoundedCore
public import Mathlib.MeasureTheory.Integral.Pi
public import R245.ActualLowerComplete

/-! ## R248.ActualCubeDensity -/

@[expose] public section

/-! The genuine product cube probability density and true separable
Gaussian heat density, including exact diagonal logarithmic curvature. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def unitCube (d:ℕ):Set (R245.HeatSpace d):={y|∀ j,y j∈intervalI}

theorem unitCube_measurable (d:ℕ):MeasurableSet (unitCube d):=by
  have H:unitCube d=⋂ j:Fin d,(fun y:R245.HeatSpace d=>y j)⁻¹' intervalI:=by ext y;simp [unitCube]
  rw [H]
  exact MeasurableSet.iInter fun i=>measurableSet_Icc.preimage (measurable_pi_apply i)

def uniformInterval (x:ℝ):ℝ:=intervalI.indicator (fun _=>(1/2:ℝ)) x

def cubeUniform {d:ℕ} (y:R245.HeatSpace d):ℝ:=∏ i:Fin d,uniformInterval (y i)

theorem uniformInterval_measurable:Measurable uniformInterval:=measurable_const.indicator measurableSet_Icc

theorem uniformInterval_nonneg (x:ℝ):0≤ uniformInterval x:=by
  unfold uniformInterval
  by_cases hx:x∈intervalI <;> simp [hx]

theorem uniformInterval_le (x:ℝ):uniformInterval x≤1/2:=by
  unfold uniformInterval
  by_cases hx:x∈intervalI <;> simp [hx]

theorem cubeUniform_measurable (d:ℕ):Measurable (cubeUniform (d:=d)):=by
  unfold cubeUniform
  exact Finset.measurable_prod _ (fun i _=>uniformInterval_measurable.comp (measurable_pi_apply i))

theorem cubeUniform_nonneg {d:ℕ} (y:R245.HeatSpace d):0≤ cubeUniform y:=
  Finset.prod_nonneg fun i _=>uniformInterval_nonneg (y i)

theorem cubeUniform_indicator {d:ℕ} (y:R245.HeatSpace d):
    cubeUniform y=(unitCube d).indicator (fun _=>(1/2:ℝ)^d) y:=by
  unfold cubeUniform uniformInterval
  by_cases hy:y∈unitCube d
  · rw [indicator_of_mem hy]
    simp_rw [show ∀ j:Fin d,(intervalI.indicator (fun _=>(1/2:ℝ))) (y j)=1/2 from fun i=>indicator_of_mem (hy i) _]
    simp
  · rw [indicator_of_notMem hy]
    have H:∃ i:Fin d,y i∉intervalI:=by simpa [unitCube] using hy
    obtain ⟨i,hi⟩:=H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

theorem uniformInterval_integrable:Integrable uniformInterval:=by
  have hi:IntegrableOn (fun _:ℝ=>(1/2:ℝ)) intervalI:=
    integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact eNorm_ne_top)
  exact hi.integrable_indicator (show MeasurableSet intervalI from measurableSet_Icc)

theorem uniformInterval_mass:∫ x,uniformInterval x=1:=by
  unfold uniformInterval
  rw [integral_indicator (show MeasurableSet intervalI from measurableSet_Icc),integral_const,intervalI,Measure.real,Measure.restrict_apply_univ,volume_Icc]
  norm_num

theorem cubeUniform_mass (d:ℕ):∫ y:R245.HeatSpace d,cubeUniform y=1:=by
  unfold cubeUniform
  rw [integral_fintype_prod_volume_eq_prod]
  simp [uniformInterval_mass]

theorem cubeUniform_integrable (d:ℕ):Integrable (cubeUniform (d:=d)):=by
  unfold cubeUniform
  exact (Integrable.fin_nat_prod (fun i:Fin d=>uniformInterval_integrable))

theorem cubeUniform_le_one {d:ℕ} (y:R245.HeatSpace d):cubeUniform y≤1:=by
  unfold cubeUniform
  have H:(∏ i:Fin d,uniformInterval (y i))≤∏ _ : Fin d,(1:ℝ):=
    Finset.prod_le_prod₀ (fun i _=>uniformInterval_nonneg _) (fun i _=>(uniformInterval_le _).trans (by norm_num))
  simpa using H

def cubeDensity {d:ℕ} (t:ℝ) (x:R245.HeatSpace d):ℝ:=∏ i:Fin d,intervalDensity t (x i)
def cubeScore {d:ℕ} (t:ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=intervalScore t (x i)

theorem intervalDensity_heat_integral (t x:ℝ):
    intervalDensity t x=∫ y,R245.heat1 t x y*uniformInterval y:=by
  unfold uniformInterval
  have he:(fun y=>R245.heat1 t x y*intervalI.indicator (fun _=>(1/2:ℝ)) y)=
      intervalI.indicator (fun y=>R245.heat1 t x y*(1/2:ℝ)):=by
    funext y
    by_cases hy:y∈intervalI <;> simp [hy]
  rw [he,integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  simp_rw [oneHeat1_eq,mul_assoc,integral_const_mul,integral_mul_const]
  unfold intervalDensity postMoment intervalPref
  simp only [pow_zero,one_mul]
  ring

theorem cubeDensity_heatR {d:ℕ} (t:ℝ) (ht:0< t) (x:R245.HeatSpace d):
    R245.heatR t cubeUniform x=cubeDensity t x:=by
  rw [R245.heatR,if_neg ht.ne']
  unfold cubeDensity cubeUniform R245.heatKernel
  simp_rw [←Finset.prod_mul_distrib]
  have H:=integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (fun i:Fin d=>fun y:ℝ=>R245.heat1 t (x i) y*uniformInterval y)
  exact H.trans (Finset.prod_congr rfl fun i hi=>(intervalDensity_heat_integral t (x i)).symm)

theorem cubeDensity_pos {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d):0< cubeDensity t x:=
  Finset.prod_pos fun i _=>intervalDensity_pos ht (x i)

theorem intervalDensity_integrable {t:ℝ} (ht:0< t):Integrable (intervalDensity t):=by
  have hM:Measurable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2):=by
    apply Measurable.mul
    · unfold R245.heat1;fun_prop
    · exact uniformInterval_measurable.comp measurable_snd
  have hI:Integrable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2) (volume.prod volume):=by
    apply (integrable_prod_iff' hM.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y=>by
        have H:Integrable (fun x=>R245.heat1 t x y):=by
          exact (R245.heat1_integrable t y ht).congr (Eventually.of_forall fun x=>R245.heat1_symm t y x)
        change Integrable (fun x=>R245.heat1 t x y*uniformInterval y)
        exact H.mul_const _
    · have H:∀ y:ℝ,∫ x:ℝ,‖R245.heat1 t x y*uniformInterval y‖=uniformInterval y:=by
        intro y
        simp_rw [Real.norm_of_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)),
          integral_mul_const,←R245.heat1_symm t y]
        rw [R245.heat1_mass t y ht,one_mul]
      simp_rw [H]
      exact uniformInterval_integrable
  have h:=hI.integral_prod_left
  exact h.congr (Eventually.of_forall fun x=>(intervalDensity_heat_integral t x).symm)

theorem intervalDensity_mass {t:ℝ} (ht:0< t):∫ x,intervalDensity t x=1:=by
  have hM:Measurable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2):=by
    apply Measurable.mul
    · unfold R245.heat1;fun_prop
    · exact uniformInterval_measurable.comp measurable_snd
  have hI:Integrable (fun z:ℝ×ℝ=>R245.heat1 t z.1 z.2*uniformInterval z.2) (volume.prod volume):=by
    apply (integrable_prod_iff' hM.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y=>by
        have H:Integrable (fun x=>R245.heat1 t x y):=by exact (R245.heat1_integrable t y ht).congr (Eventually.of_forall fun x=>R245.heat1_symm t y x)
        change Integrable (fun x=>R245.heat1 t x y*uniformInterval y)
        exact H.mul_const _
    · have H:∀ y:ℝ,∫ x:ℝ,‖R245.heat1 t x y*uniformInterval y‖=uniformInterval y:=by
        intro y
        simp_rw [Real.norm_of_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)),
          integral_mul_const,←R245.heat1_symm t y]
        rw [R245.heat1_mass t y ht,one_mul]
      simp_rw [H]
      exact uniformInterval_integrable
  simp_rw [intervalDensity_heat_integral t]
  rw [integral_integral_swap hI]
  simp_rw [integral_mul_const,←R245.heat1_symm t]
  simp_rw [R245.heat1_mass t _ ht,one_mul]
  exact uniformInterval_mass

theorem cubeDensity_mass {d:ℕ} {t:ℝ} (ht:0< t):∫ x:R245.HeatSpace d,cubeDensity t x=1:=by
  unfold cubeDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp [intervalDensity_mass ht]

theorem cubeDensity_integrable {d:ℕ} {t:ℝ} (ht:0< t):Integrable (cubeDensity (d:=d) t):=by
  unfold cubeDensity
  exact (Integrable.fin_nat_prod (fun i:Fin d=>intervalDensity_integrable ht))

theorem cubeDensity_log_formula {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d):
    Real.log (cubeDensity t x)=∑ i:Fin d,Real.log (intervalDensity t (x i)):=by
  unfold cubeDensity
  exact Real.log_prod fun i _=>(intervalDensity_pos ht (x i)).ne'

theorem cubeDensity_log_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (j:Fin d):
    HasDerivAt (fun h=>Real.log (cubeDensity t (R245.coordLine x j h))) (cubeScore t j x) 0:=by
  have he:(fun h=>Real.log (cubeDensity t (R245.coordLine x j h)))=
      fun h=>(∑ i∈Finset.univ.erase j,Real.log (intervalDensity t (x i)))+Real.log (intervalDensity t (x j+h)):=by
    funext h
    rw [cubeDensity_log_formula ht,←Finset.sum_erase_add _ _ (Finset.mem_univ j),R245.coordLine_same]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hn:i≠j:=Finset.ne_of_mem_erase hi
    simp [R245.coordLine,hn]
  rw [he]
  have H:= (interval_logDensity_hasDerivAt ht (x j)).comp_of_eq (0:ℝ) (hasDerivAt_const 0 (x j) |>.add (hasDerivAt_id 0)) (by simp)
  simp only [Function.comp_def,id_eq,zero_add,mul_one] at H
  simpa [Function.comp_def,cubeScore,intervalScore] using H.const_add (∑ i∈Finset.univ.erase j,Real.log (intervalDensity t (x i)))

theorem cubeScore_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (i j:Fin d):
    HasDerivAt (fun h=>cubeScore t j (R245.coordLine x i h))
      (if i=j then -posteriorCurvature t (x j) else 0) 0:=by
  by_cases hj:i=j
  · subst j
    simp only [if_pos rfl,cubeScore,R245.coordLine_same]
    have H:=(intervalScore_hasDerivAt ht (x i)).comp_of_eq (0:ℝ) ((hasDerivAt_const 0 (x i)).add (hasDerivAt_id 0)) (by simp)
    simpa [Function.comp_def] using H
  · simp [cubeScore,R245.coordLine,Ne.symm hj,hj]
    exact hasDerivAt_const _ _

end
end R248.Actual

end

/-! ## R248.ActualPosteriorBounds -/

@[expose] public section

/-! Polynomial Gaussian envelope for the true one-dimensional posterior
and its derivatives, allowing actual global integration by parts. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem postVariance_nonneg (t x:ℝ):0≤ postVariance t x:=by
  let m:=postMean t x
  have hp:=postMoment_zero_pos t x
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  have h1:IntegrableOn (fun y=>y*rawGaussian t x y) intervalI:=by simpa using moment_integrable t 1 x
  have h2:=moment_integrable t 2 x
  have he:(∫ y in intervalI,(y-m)^2*rawGaussian t x y)=
    postMoment t 2 x-2*m*postMoment t 1 x+m^2*postMoment t 0 x:=by
    unfold postMoment
    simp only [pow_zero,pow_one,one_mul]
    have hA:IntegrableOn (fun y=>y^2*rawGaussian t x y-2*m*(y*rawGaussian t x y)) intervalI:=h2.sub (h1.const_mul (2*m))
    rw [←integral_const_mul,←integral_const_mul,←integral_sub h2 (h1.const_mul (2*m)),←integral_add hA (h0.const_mul (m^2))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by ring
  have hn:0≤∫ y in intervalI,(y-m)^2*rawGaussian t x y:=integral_nonneg fun y=>mul_nonneg (sq_nonneg _) (rawGaussian_pos t x y).le
  rw [he] at hn
  have hm:m*postMoment t 0 x=postMoment t 1 x:=by dsimp [m,postMean];field_simp [hp.ne']
  have H:0≤ postMoment t 2 x-m^2*postMoment t 0 x:=by
    nlinarith [congrArg (fun z=>2*m*z) hm]
  unfold postVariance
  apply (div_nonneg H hp.le).trans_eq
  dsimp [m]
  field_simp [hp.ne'] <;> ring

theorem posteriorCurvature_le {t:ℝ} (ht:0< t) (x:ℝ):posteriorCurvature t x≤1/(2*t):=by
  unfold posteriorCurvature
  exact sub_le_self _ (div_nonneg (postVariance_nonneg t x) (by positivity))

theorem intervalScore_abs_le {t:ℝ} (ht:0< t) (x:ℝ):
    |intervalScore t x|≤(1+|x|)/(2*t):=by
  unfold intervalScore
  rw [abs_div,abs_of_pos (show 0<2*t by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm:|postMean t x|≤1:=abs_le.mpr (postMean_bounds t x)
  exact (abs_sub _ _).trans (add_le_add_left hm _)

theorem intervalPosterior_abs_le {t:ℝ} (ht:0< t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤ M) (hbd:∀ y,|q y|≤ M) (x:ℝ):|intervalPosterior t q x|≤ M:=by
  unfold intervalPosterior intervalHeatReal intervalW
  have hP:=intervalPref_pos ht
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  rw [abs_div,abs_mul,abs_of_pos hP,abs_of_pos (mul_pos hP (postMoment_zero_pos t x))]
  apply (div_le_iff₀ (mul_pos hP (postMoment_zero_pos t x))).mpr
  calc
    _≤ intervalPref t*(∫ y in intervalI,M*rawGaussian t x y):=by
      apply mul_le_mul_of_nonneg_left _ hP.le
      rw [←Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (h0.const_mul M)
      filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rawGaussian_pos t x y),mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd y) (rawGaussian_pos t x y).le
    _=_:=by
      rw [integral_const_mul]
      unfold postMoment
      simp only [pow_zero,one_mul]
      ring

theorem intervalHeatGradReal_abs_le {t:ℝ} (ht:0< t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤ M) (hbd:∀ y,|q y|≤ M) (x:ℝ):
    |intervalHeatGradReal t q x|≤ intervalW t x*(M*(1+|x|)/(2*t)):=by
  unfold intervalHeatGradReal intervalW
  have hP:=intervalPref_pos ht
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  rw [abs_mul,abs_of_pos hP]
  calc
    _≤ intervalPref t*(∫ y in intervalI,(M*(1+|x|)/(2*t))*rawGaussian t x y):=by
      apply mul_le_mul_of_nonneg_left _ hP.le
      rw [←Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (h0.const_mul _)
      filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_of_pos (show 0<2*t by positivity),abs_of_pos (rawGaussian_pos t x y)]
      have hy1:|y|≤1:=abs_le.mpr hy
      have H:|y-x|/(2*t)≤(1+|x|)/(2*t):=div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add_left hy1 _)) (by positivity)
      calc
        _≤((1+|x|)/(2*t)*rawGaussian t x y)*M:=
          mul_le_mul (mul_le_mul_of_nonneg_right H (rawGaussian_pos t x y).le) (hbd y) (abs_nonneg _) (mul_nonneg (div_nonneg (by positivity) (by positivity)) (rawGaussian_pos t x y).le)
        _=_:=by ring
    _=_:=by rw [integral_const_mul];unfold postMoment;simp only [pow_zero,one_mul];ring

theorem intervalPosteriorDeriv_abs_le {t:ℝ} (ht:0< t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤ M) (hbd:∀ y,|q y|≤ M) (x:ℝ):
    |intervalPosteriorDeriv t q x|≤ M*(1+|x|)/t:=by
  have hw:=intervalW_pos ht x
  unfold intervalPosteriorDeriv
  calc
    _≤|intervalHeatGradReal t q x/intervalW t x|+|intervalScore t x*intervalPosterior t q x|:=abs_sub _ _
    _≤ M*(1+|x|)/(2*t)+(1+|x|)/(2*t)*M:=by
      rw [abs_div,abs_of_pos hw,abs_mul]
      apply add_le_add
      · apply (div_le_iff₀ hw).mpr
        exact (intervalHeatGradReal_abs_le ht hq hM hbd x).trans_eq (by ring)
      · exact mul_le_mul (intervalScore_abs_le ht x) (intervalPosterior_abs_le ht hq hM hbd x)
          (abs_nonneg _) (by positivity)
    _=_:=by ring

theorem intervalW_gaussian_bound {t:ℝ} (ht:0< t) (x:ℝ):
    intervalW t x≤(2*intervalPref t*Real.exp (1/(4*t)))*Real.exp (-x^2/(8*t)):=by
  have hP:=intervalPref_pos ht
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  have hPt:∀ y∈intervalI,rawGaussian t x y≤ Real.exp (1/(4*t))*Real.exp (-x^2/(8*t)):=by
    intro y hy
    have hy1:|y|≤1:=abs_le.mpr hy
    have hy2:y^2≤1:=by rw [←sq_abs y];simpa using pow_le_pow_left₀ (abs_nonneg y) hy1 2
    unfold rawGaussian
    rw [←Real.exp_add,show 1/(4*t)+(-x^2/(8*t))=(1-x^2/2)/(4*t) by ring]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (x-2*y)]
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on h0
    (integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact eNorm_ne_top)) measurableSet_Icc hPt) hP.le)
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,intervalI,volume_Icc,
    show (1:ℝ)-(-1)=2 by norm_num,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  linarith

set_option maxHeartbeats 1200000 in
theorem intervalW_poly_integrable {t:ℝ} (ht:0< t):
    Integrable (fun x:ℝ=>intervalW t x*(1+|x|)^2):=by
  let B:=2*intervalPref t*Real.exp (1/(4*t))
  let c:=1/(8*t)
  have hc:0< c:=by dsimp [c];positivity
  have h0:Integrable (fun x:ℝ=>Real.exp (-c*x^2)):=integrable_exp_neg_mul_sq hc
  have h2:Integrable (fun x:ℝ=>x^2*Real.exp (-c*x^2)):=by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hc (s:=2) (by norm_num)
  have hW:Continuous (intervalW t):=continuous_iff_continuousAt.mpr fun x=>(intervalW_hasDerivAt ht x).continuousAt
  have hB:0≤ B:=by dsimp [B];have :=intervalPref_pos ht;positivity
  have hS:Continuous (fun x:ℝ=>(1+|x|)^2):=(continuous_const.add continuous_abs).pow 2
  have hI:Integrable (fun x:ℝ=>2*B*(Real.exp (-c*x^2)+x^2*Real.exp (-c*x^2))):=(h0.add h2).const_mul (2*B)
  have hm:AEStronglyMeasurable (fun x:ℝ=>intervalW t x*(1+|x|)^2):=(hW.mul hS).aestronglyMeasurable
  apply hI.mono' hm
  filter_upwards with x
  change ‖intervalW t x*(1+|x|)^2‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (intervalW_pos ht x).le (sq_nonneg _))]
  have hP:(1+|x|)^2≤2*(1+x^2):=by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have hWb:=intervalW_gaussian_bound ht x
  rw [show -x^2/(8*t)= -c*x^2 by dsimp [c];ring] at hWb
  change intervalW t x≤ B*Real.exp (-c*x^2) at hWb
  calc
    _≤(B*Real.exp (-c*x^2))*(2*(1+x^2)):=
      mul_le_mul hWb hP (sq_nonneg _) (by positivity)
    _=_:=by ring

end
end R248.Actual

end

/-! ## R248.ActualWeightedOne -/

@[expose] public section

/-! Actual one-variable weighted adjoint energy identity. First prove a
general analytic identity by genuine global integration by parts, then
instantiate all hypotheses using the true interval heat posterior. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem weighted_derivative_energy_identity
    (w w1 w2 m m1:ℝ→ℝ) (hw:∀ x,0< w x)
    (hW1:∀ x,HasDerivAt w1 (w2 x) x) (hm:∀ x,HasDerivAt m (m1 x) x)
    (hA:Integrable (fun x=>w x*(m1 x)^2))
    (hB:Integrable (fun x=>2*m x*m1 x*w1 x))
    (hC:Integrable (fun x=>(w1 x)^2/w x*(m x)^2))
    (hD:Integrable (fun x=>(m x)^2*w2 x))
    (hP:Integrable (fun x=>(m x)^2*w1 x)):
    (∫ x,(w1 x*m x+w x*m1 x)^2/w x)=
      (∫ x,w x*(m1 x)^2)+∫ x,((w1 x)^2/w x-w2 x)*(m x)^2:=by
  have IBP:=integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=fun x=>(m x)^2) (u':=fun x=>2*m x*m1 x)
    (v:=w1) (v':=w2)
    (fun x _=>by convert (hm x).fun_pow 2 using 1;ring) (fun x _=>hW1 x) hD hB hP
  change (∫ x,m x^2*w2 x)= -∫ x,2*m x*m1 x*w1 x at IBP
  have he:(fun x=>(w1 x*m x+w x*m1 x)^2/w x)=
      (fun x=>w x*(m1 x)^2+2*m x*m1 x*w1 x+(w1 x)^2/w x*(m x)^2):=by
    funext x;field_simp [(hw x).ne'] <;> ring
  have he2:(fun x=>((w1 x)^2/w x-w2 x)*(m x)^2)=
      (fun x=>(w1 x)^2/w x*(m x)^2-(m x)^2*w2 x):=by
    funext x;ring
  have hAB:Integrable (fun x=>w x*(m1 x)^2+2*m x*m1 x*w1 x):=hA.add hB
  rw [he,he2,integral_add hAB hC,integral_add hA hB,integral_sub hC hD,IBP]
  ring

theorem intervalPosterior_curvature_energy {t:ℝ} (ht:0< t) {q:ℝ→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,|q y|≤ M):
    Integrable (fun x=>intervalW t x*posteriorCurvature t x*(intervalPosterior t q x)^2) ∧
    (∫ x,intervalW t x*posteriorCurvature t x*(intervalPosterior t q x)^2)≤
      ∫ x,(intervalHeatGradReal t q x)^2/intervalW t x:=by
  let w:=intervalW t
  let w1:=intervalW1 t
  let w2:=intervalW2 t
  let m:=intervalPosterior t q
  let m1:=intervalPosteriorDeriv t q
  let K:=1+M+M/t+1/(2*t)
  let S:ℝ→ℝ:=fun x=>1+|x|
  let E:ℝ→ℝ:=fun x=>w x*(S x)^2
  have hK:1≤ K:=by dsimp [K];linarith [div_nonneg hM ht.le,div_pos zero_lt_one (show 0<2*t by positivity)]
  have hK0:0< K:=by linarith
  have hMK:M≤ K:=by dsimp [K];linarith [div_nonneg hM ht.le,div_pos zero_lt_one (show 0<2*t by positivity)]
  have hMt:M/t≤ K:=by dsimp [K];linarith [div_pos zero_lt_one (show 0<2*t by positivity)]
  have hKt:1/(2*t)≤ K:=by dsimp [K];linarith [div_nonneg hM ht.le]
  have hS:∀ x,1≤ S x:=fun x=>le_add_of_nonneg_right (abs_nonneg _)
  have hS0:∀ x,0≤ S x:=fun x=>(zero_le_one:0≤(1:ℝ)).trans (hS x)
  have hw:∀ x,0< w x:=intervalW_pos ht
  have hm:∀ x,HasDerivAt m (m1 x) x:=intervalPosterior_hasDerivAt ht hq hM hbd
  have hW:Continuous w:=continuous_iff_continuousAt.mpr fun x=>(intervalW_hasDerivAt ht x).continuousAt
  have hW1:Continuous w1:=continuous_iff_continuousAt.mpr fun x=>(intervalW1_hasDerivAt ht x).continuousAt
  have hM0:Continuous m:=continuous_iff_continuousAt.mpr fun x=>(hm x).continuousAt
  have hM1:Measurable m1:=by
    rw [←show deriv m=m1 from funext fun x=>(hm x).deriv]
    exact measurable_deriv _
  have hW2:Measurable w2:=by
    rw [←show deriv w1=w2 from funext fun x=>(intervalW1_hasDerivAt ht x).deriv]
    exact measurable_deriv _
  have hE:Integrable E:=intervalW_poly_integrable ht
  have hmBd:∀ x,|m x|≤ K:=fun x=>(intervalPosterior_abs_le ht hq hM hbd x).trans hMK
  have hm1Bd:∀ x,|m1 x|≤ K*S x:=fun x=>by
    have h:=intervalPosteriorDeriv_abs_le ht hq hM hbd x
    have H:M*(1+|x|)/t=M/t*S x:=by dsimp [S];ring
    rw [H] at h
    exact h.trans (mul_le_mul_of_nonneg_right hMt (hS0 x))
  have hScore:∀ x,|intervalScore t x|≤ K*S x:=fun x=>by
    have H:=intervalScore_abs_le ht x
    rw [show (1+|x|)/(2*t)=1/(2*t)*S x by dsimp [S];ring] at H
    exact H.trans (mul_le_mul_of_nonneg_right hKt (hS0 x))
  have hw1Bd:∀ x,|w1 x|≤ w x*K*S x:=by
    intro x
    change |w x*intervalScore t x|≤_
    rw [abs_mul,abs_of_pos (hw x),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hScore x) (hw x).le
  have hw2Bd:∀ x,|w2 x|≤2*K^2*E x:=by
    intro x
    change |w x*((intervalScore t x)^2-posteriorCurvature t x)|≤_
    rw [abs_mul,abs_of_pos (hw x)]
    have hsc:(intervalScore t x)^2≤(K*S x)^2:=by
      rw [←sq_abs (intervalScore t x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hScore x) 2
    have hk:|posteriorCurvature t x|≤ K:=by
      rw [abs_of_nonneg (posteriorCurvature_nonneg ht x)]
      exact (posteriorCurvature_le ht x).trans hKt
    calc
      _≤ w x*(|(intervalScore t x)^2|+|posteriorCurvature t x|):=mul_le_mul_of_nonneg_left (abs_sub _ _) (hw x).le
      _≤ w x*((K*S x)^2+K):=by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (add_le_add hsc hk) (hw x).le
      _≤ w x*((K*S x)^2+(K*S x)^2):=by
        apply mul_le_mul_of_nonneg_left (add_le_add_right _ _) (hw x).le
        have HH:K≤ K*S x:=le_mul_of_one_le_right hK0.le (hS x)
        have KK:1≤ K*S x:=hK.trans HH
        exact HH.trans (by nlinarith [sq_nonneg (K*S x-1)])
      _=_:=by dsimp [E];ring
  have hBound:∀ {f:ℝ→ℝ},Measurable f→(∀ x,|f x|≤2*K^4*E x)→Integrable f:=by
    intro f hf hbd2
    apply (hE.const_mul (2*K^4)).mono' hf.aestronglyMeasurable
    exact Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hbd2 x
  have hA:Integrable (fun x=>w x*(m1 x)^2):=by
    apply hBound (hW.measurable.mul (hM1.pow_const (2:ℕ)))
    intro x
    change |w x*(m1 x)^2|≤_
    rw [abs_mul,abs_of_pos (hw x),abs_pow]
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hm1Bd x) 2
    calc
      _≤ w x*(K*S x)^2:=mul_le_mul_of_nonneg_left H (hw x).le
      _=K^2*E x:=by dsimp [E];ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw x).le (sq_nonneg _))
        nlinarith [sq_nonneg (K^2-1),pow_le_pow_left₀ zero_le_one hK 2]
  have hB:Integrable (fun x=>2*m x*m1 x*w1 x):=by
    apply hBound (((measurable_const.mul hM0.measurable).mul hM1).mul hW1.measurable)
    intro x
    change |2*m x*m1 x*w1 x|≤_
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _≤2*K*(K*S x)*(w x*K*S x):=by
        apply mul_le_mul
        · apply mul_le_mul (mul_le_mul_of_nonneg_left (hmBd x) (by norm_num)) (hm1Bd x) (abs_nonneg _) (by positivity)
        · exact hw1Bd x
        · exact abs_nonneg _
        · exact mul_nonneg (mul_nonneg (by norm_num) hK0.le) (mul_nonneg hK0.le (hS0 x))
      _=2*K^3*E x:=by dsimp [E];ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw x).le (sq_nonneg _))
        have H : K^3 ≤ K^4:=calc
          K^3≤ K^3*K:=le_mul_of_one_le_right (pow_nonneg hK0.le 3) hK
          _=K^4:=(pow_succ K 3).symm
        linarith [H,pow_nonneg hK0.le 4]
  have hC:Integrable (fun x=>(w1 x)^2/w x*(m x)^2):=by
    apply hBound (((hW1.measurable.pow_const (2:ℕ)).div hW.measurable).mul (hM0.measurable.pow_const (2:ℕ)))
    intro x
    have H: (w1 x)^2/w x=w x*(intervalScore t x)^2:=by
      change (w x*intervalScore t x)^2/w x=_
      field_simp [(hw x).ne'] <;> ring
    change |(w1 x)^2/w x*(m x)^2|≤_
    rw [H,abs_mul,abs_mul,abs_of_pos (hw x),abs_pow,abs_pow]
    calc
      _≤ w x*(K*S x)^2*K^2:=by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hScore x) 2) (hw x).le
        · exact pow_le_pow_left₀ (abs_nonneg _) (hmBd x) 2
        · exact sq_nonneg _
        · exact mul_nonneg (hw x).le (sq_nonneg _)
      _=K^4*E x:=by dsimp [E];ring
      _≤_:=by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hK0.le _) (mul_nonneg (hw x).le (sq_nonneg _))) (by norm_num)
  have hD:Integrable (fun x=>(m x)^2*w2 x):=by
    apply hBound ((hM0.measurable.pow_const (2:ℕ)).mul hW2)
    intro x
    change |(m x)^2*w2 x|≤_
    rw [abs_mul,abs_pow]
    calc
      _≤ K^2*(2*K^2*E x):=by
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hmBd x) 2) (hw2Bd x) (abs_nonneg _) (sq_nonneg _)
      _=_:=by ring
  have hP:Integrable (fun x=>(m x)^2*w1 x):=by
    apply hBound ((hM0.measurable.pow_const (2:ℕ)).mul hW1.measurable)
    intro x
    change |(m x)^2*w1 x|≤_
    rw [abs_mul,abs_pow]
    calc
      _≤ K^2*(w x*K*S x):=by
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hmBd x) 2) (hw1Bd x) (abs_nonneg _) (sq_nonneg _)
      _≤ K^2*(w x*K*(S x)^2):=by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x).le hK0.le)
        nlinarith [hS x, sq_nonneg (S x-1)]
      _=K^3*E x:=by dsimp [E];ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw x).le (sq_nonneg _))
        have H : K^3 ≤ K^4:=calc
          K^3≤ K^3*K:=le_mul_of_one_le_right (pow_nonneg hK0.le 3) hK
          _=K^4:=(pow_succ K 3).symm
        linarith [H,pow_nonneg hK0.le 4]
  have H:=weighted_derivative_energy_identity w w1 w2 m m1 hw (intervalW1_hasDerivAt ht) hm hA hB hC hD hP
  have hCurv:∀ x,((w1 x)^2/w x-w2 x)*(m x)^2=w x*posteriorCurvature t x*m x^2:=by
    intro x
    rw [show (w1 x)^2/w x-w2 x=w x*posteriorCurvature t x from intervalW2_ident t x ht]
  refine ⟨?_,?_⟩
  · apply (hC.sub hD).congr
    exact Eventually.of_forall fun x=>by
      change (w1 x)^2/w x*(m x)^2-(m x)^2*w2 x=w x*posteriorCurvature t x*m x^2
      rw [←hCurv];ring
  · have hHe:∀ x,w1 x*m x+w x*m1 x=intervalHeatGradReal t q x:=fun x=>intervalPosterior_grad_product t x ht q
    simp_rw [hHe,hCurv] at H
    rw [H]
    change (∫ x,w x*posteriorCurvature t x*m x^2)≤(∫ x,w x*m1 x^2)+∫ x,w x*posteriorCurvature t x*m x^2
    exact le_add_of_nonneg_left (integral_nonneg fun x=>mul_nonneg (hw x).le (sq_nonneg _))

end
end R248.Actual

end

/-! ## R248.ActualIntervalCurvatureEnergy -/

@[expose] public section

/-! Real normalized posterior curvature energy budget, fully derived from
the actual Hardy estimate and actual global integration by parts. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem intervalGrad_weighted_integrable {t:ℝ} (ht:0< t) {q:ℝ→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,|q y|≤ M):
    Integrable (fun x=>(intervalHeatGradReal t q x)^2/intervalW t x):=by
  have hW:Continuous (intervalW t):=continuous_iff_continuousAt.mpr fun x=>(intervalW_hasDerivAt ht x).continuousAt
  have hg:Measurable (intervalHeatGradReal t q):=by
    rw [←show deriv (intervalHeatReal t q)=intervalHeatGradReal t q from funext fun x=>
      (intervalHeatReal_hasDerivAt ht hq hM hbd x).deriv]
    exact measurable_deriv _
  let c:=M/(2*t)
  have hc:0≤ c:=by dsimp [c];positivity
  apply ((intervalW_poly_integrable ht).const_mul (c^2)).mono'
    ((hg.pow_const (2:ℕ)).div hW.measurable).aestronglyMeasurable
  filter_upwards with x
  have hw:=intervalW_pos ht x
  change ‖(intervalHeatGradReal t q x)^2/intervalW t x‖≤_
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hw.le)]
  have hR:=intervalHeatGradReal_abs_le ht hq hM hbd x
  have hb:|intervalHeatGradReal t q x|≤ intervalW t x*(c*(1+|x|)):=by
    exact hR.trans_eq (by dsimp [c];ring)
  have hS:(intervalHeatGradReal t q x)^2≤(intervalW t x*(c*(1+|x|)))^2:=by
    rw [←sq_abs (intervalHeatGradReal t q x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc
    _≤(intervalW t x*(c*(1+|x|)))^2/intervalW t x:=div_le_div_of_nonneg_right hS hw.le
    _=_:=by field_simp [hw.ne'] <;> ring

theorem normalized_interval_curvature_budget {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M)
    (hbd:∀ y,|q y|≤ M):
    ∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x:ℝ,ENNReal.ofReal (intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2)≤
      ((ENNReal.ofReal (nearWeightConstant⁻¹)*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2)/2)*
        intervalInputEnergy (fun y=>(q y:ℂ)):=by
  let Q:ℝ→ℂ:=fun y=>q y
  have hQ:Measurable Q:=Complex.measurable_ofReal.comp hq
  have hQb:∀ y,‖Q y‖≤ M:=fun y=>by simpa [Q,Complex.norm_real,Real.norm_eq_abs] using hbd y
  have H:=true_interval_hardy hQ hM hQb
  calc
    _≤∫⁻ t in Ioc (0:ℝ) 1,(1/2:ℝ≥0∞)*∫⁻ x:ℝ,intervalHardyDensity Q t x:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have Ht:=intervalPosterior_curvature_energy ht.1 hq hM hbd
      have HD:Integrable (fun x=>intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2):=by
        apply (Ht.1.const_mul (1/2)).congr
        exact Eventually.of_forall fun x=>by dsimp only;rw [intervalW_eq_density];ring
      have Hn:0≤ᵐ[(volume:Measure ℝ)] (fun x=>intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2):=
        Eventually.of_forall fun x=>mul_nonneg (mul_nonneg (intervalDensity_pos ht.1 x).le (posteriorCurvature_nonneg ht.1 x)) (sq_nonneg _)
      have hWn:0≤ᵐ[(volume:Measure ℝ)] (fun x=>(intervalHeatGradReal t q x)^2/intervalW t x):=
        Eventually.of_forall fun x=>div_nonneg (sq_nonneg _) (intervalW_pos ht.1 x).le
      rw [←ofReal_integral_eq_lintegral_ofReal HD Hn]
      have hId:(fun x=>intervalHardyDensity Q t x)=(fun x=>ENNReal.ofReal ((intervalHeatGradReal t q x)^2/intervalW t x)):=by
        funext x
        unfold intervalHardyDensity Q
        rw [intervalHeatGradReal_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [hId,←ofReal_integral_eq_lintegral_ofReal (intervalGrad_weighted_integrable ht.1 hq hM hbd) hWn]
      rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num,←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hEq:(∫ x,intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2)=
          (1/2)*(∫ x,intervalW t x*posteriorCurvature t x*(intervalPosterior t q x)^2):=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by dsimp only;rw [intervalW_eq_density];ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left Ht.2 (by norm_num)
    _=(1/2:ℝ≥0∞)*∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x:ℝ,intervalHardyDensity Q t x:=by
      apply lintegral_const_mul
      exact (intervalHardyDensity_measurable hQ).lintegral_prod_right' (ν:=volume)
    _≤_:=by
      apply (mul_le_mul_right H (1/2:ℝ≥0∞)).trans
      change (1/2:ℝ≥0∞)*((ENNReal.ofReal nearWeightConstant⁻¹*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2)*intervalInputEnergy Q)≤_
      rw [show intervalInputEnergy (fun y=>(q y:ℂ))=intervalInputEnergy Q from rfl]
      simp only [div_eq_mul_inv]
      ring_nf
      exact le_rfl

end
end R248.Actual

end

/-! ## R248.ActualCubeLaw -/

@[expose] public section

/-! Genuine conditional law of a uniform cube source under normalized
Gaussian heat propagation, factorization at a coordinate, actual
conditional averaging and a scalar Jensen receiver. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 450000

def intervalLaw (t x y:ℝ):ℝ:=R245.heat1 t x y*uniformInterval y/intervalDensity t x

def cubeLaw {d:ℕ} (t:ℝ) (x y:R245.HeatSpace d):ℝ:=
  R245.heatKernel d t x y*cubeUniform y/cubeDensity t x

def cubePosterior {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ:=
  ∫ y,cubeLaw t x y*q y

theorem intervalLaw_nonneg {t:ℝ} (ht:0< t) (x y:ℝ):0≤ intervalLaw t x y:=by
  unfold intervalLaw
  exact div_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)) (intervalDensity_pos ht x).le

theorem cubeLaw_nonneg {d:ℕ} {t:ℝ} (ht:0< t) (x y:R245.HeatSpace d):0≤ cubeLaw t x y:=by
  unfold cubeLaw
  exact div_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (cubeUniform_nonneg _)) (cubeDensity_pos ht x).le

theorem intervalLaw_integrable {t:ℝ} (ht:0< t) (x:ℝ):Integrable (intervalLaw t x):=by
  have hM:Measurable (fun y=>R245.heat1 t x y*uniformInterval y):=by
    apply Measurable.mul _ uniformInterval_measurable
    unfold R245.heat1;fun_prop
  have H:Integrable (fun y=>R245.heat1 t x y*uniformInterval y):=by
    apply ((R245.heat1_integrable t x ht).div_const 2).mono' hM.aestronglyMeasurable
    filter_upwards with y
    change ‖R245.heat1 t x y*uniformInterval y‖≤ R245.heat1 t x y/2
    rw [Real.norm_of_nonneg (mul_nonneg (R245.heat1_nonneg _ _ _) (uniformInterval_nonneg _)),←mul_one_div]
    exact mul_le_mul_of_nonneg_left (uniformInterval_le _) (R245.heat1_nonneg _ _ _)
  exact H.div_const _

theorem intervalLaw_mass {t:ℝ} (ht:0< t) (x:ℝ):∫ y,intervalLaw t x y=1:=by
  unfold intervalLaw
  rw [integral_div,←intervalDensity_heat_integral,div_self (intervalDensity_pos ht x).ne']

theorem cubeLaw_integrable {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d):Integrable (cubeLaw t x):=by
  have hM:Measurable (fun y=>R245.heatKernel d t x y*cubeUniform y):=
    (R245.heatKernel_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul (cubeUniform_measurable d)
  have H:Integrable (fun y=>R245.heatKernel d t x y*cubeUniform y):=by
    apply (R245.heatKernel_integrable t x ht).mono' hM.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (cubeUniform_nonneg _))]
    exact mul_le_of_le_one_right (R245.heatKernel_nonneg _ _ _) (cubeUniform_le_one _)
  exact H.div_const _

theorem cubeLaw_mass {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d):∫ y,cubeLaw t x y=1:=by
  unfold cubeLaw
  rw [integral_div]
  have H:∫ y,R245.heatKernel d t x y*cubeUniform y=cubeDensity t x:=by
    rw [←cubeDensity_heatR t ht,R245.heatR,if_neg ht.ne']
  rw [H,div_self (cubeDensity_pos ht x).ne']

theorem cubeDensity_joint_measurable (d:ℕ):
    Measurable (fun z:ℝ×R245.HeatSpace d=>cubeDensity z.1 z.2):=by
  have hI:Measurable (fun p:ℝ×ℝ=>intervalDensity p.1 p.2):=by
    have H:(fun p:ℝ×ℝ=>intervalDensity p.1 p.2)=fun p=>intervalW p.1 p.2/2:=funext fun p=>by rw [intervalW_eq_density];ring
    rw [H];exact (intervalW_joint_measurable).div_const _
  let F:Fin d→ℝ×R245.HeatSpace d→ℝ:=fun i z=>intervalDensity z.1 (z.2 i)
  have hF:∀ i,Measurable (F i):=by
    intro i
    let G:ℝ×R245.HeatSpace d→ℝ×ℝ:=fun z=>(z.1,z.2 i)
    have hG:Measurable G:=measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    simpa only [Function.comp_def,G,F] using hI.comp hG
  change Measurable (fun z=>∏ i:Fin d,F i z)
  exact Finset.measurable_prod _ (fun i _=>hF i)

theorem cubeLaw_joint_measurable (d:ℕ):
    Measurable (fun z:ℝ×R245.HeatSpace d×R245.HeatSpace d=>cubeLaw z.1 z.2.1 z.2.2):=by
  let E:ℝ×R245.HeatSpace d×R245.HeatSpace d→ℝ×R245.HeatSpace d:=fun z=>(z.1,z.2.1)
  have hE:Measurable E:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let Y:ℝ×R245.HeatSpace d×R245.HeatSpace d→R245.HeatSpace d:=fun z=>z.2.2
  have hY:Measurable Y:=measurable_snd.comp measurable_snd
  have hK:Measurable (fun z:ℝ×R245.HeatSpace d×R245.HeatSpace d=>R245.heatKernel d z.1 z.2.1 z.2.2):=R245.heatKernel_measurable
  have H:Measurable (fun z=>R245.heatKernel d z.1 z.2.1 z.2.2*cubeUniform (Y z)/cubeDensity (E z).1 (E z).2):=
    (hK.mul ((cubeUniform_measurable d).comp hY)).div ((cubeDensity_joint_measurable d).comp hE)
  simpa only [cubeLaw,E,Y] using H

theorem cubePosterior_joint_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun z:ℝ×R245.HeatSpace d=>cubePosterior z.1 q z.2):=by
  let E:(ℝ×R245.HeatSpace d)×R245.HeatSpace d→ℝ×R245.HeatSpace d×R245.HeatSpace d:=fun z=>(z.1.1,(z.1.2,z.2))
  have hE:Measurable E:=(measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have H0:=((cubeLaw_joint_measurable d).comp hE).fun_mul (hq.comp measurable_snd)
  have H:Measurable (fun z:(ℝ×R245.HeatSpace d)×R245.HeatSpace d=>cubeLaw z.1.1 z.1.2 z.2*q z.2):=by
    simpa only [Function.comp_def,E] using H0
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem cubePosterior_integrable_source {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,|q y|≤ M):
    Integrable (fun y=>cubeLaw t x y*q y):=by
  let E:R245.HeatSpace d→ℝ×R245.HeatSpace d×R245.HeatSpace d:=fun y=>(t,(x,y))
  have hE:Measurable E:=measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm:Measurable (cubeLaw t x):=by simpa only [E,Function.comp_def] using (cubeLaw_joint_measurable d).comp hE
  apply ((cubeLaw_integrable ht x).const_mul M).mono' (hm.mul hq).aestronglyMeasurable
  filter_upwards with y
  change ‖cubeLaw t x y*q y‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeLaw_nonneg ht x y),mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd _) (cubeLaw_nonneg ht x y)

theorem cubePosterior_abs_le {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,|q y|≤ M):
    |cubePosterior t q x|≤ M:=by
  unfold cubePosterior
  rw [←Real.norm_eq_abs]
  calc
    _≤∫ y,M*cubeLaw t x y:=by
      apply norm_integral_le_of_norm_le ((cubeLaw_integrable ht x).const_mul M)
      exact Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeLaw_nonneg ht x y),mul_comm];exact mul_le_mul_of_nonneg_right (hbd _) (cubeLaw_nonneg ht x y)
    _=_:=by rw [integral_const_mul,cubeLaw_mass ht, mul_one]

theorem cubePosterior_eq_heat_div {d:ℕ} {t:ℝ} (ht:0< t) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):
    cubePosterior t q x=R245.heatR t (fun y=>cubeUniform y*q y) x/cubeDensity t x:=by
  unfold cubePosterior cubeLaw
  rw [R245.heatR,if_neg ht.ne',←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by ring

def splitCoord {n:ℕ} (i:Fin (n+1)) :
    R245.HeatSpace (n+1) ≃ᵐ ℝ×R245.HeatSpace n:=MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i

theorem splitCoord_preserving {n:ℕ} (i:Fin (n+1)):MeasurePreserving (splitCoord i) volume
    ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))):=
  volume_preserving_piFinSuccAbove (fun _=>ℝ) i

theorem splitCoord_symm_same {n:ℕ} (i:Fin (n+1)) (s:ℝ) (v:R245.HeatSpace n):
    (splitCoord i).symm (s,v) i=s:=by
  simp [splitCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem splitCoord_symm_other {n:ℕ} (i:Fin (n+1)) (s:ℝ) (v:R245.HeatSpace n) (j:Fin n):
    (splitCoord i).symm (s,v) (i.succAbove j)=v j:=by
  simp [splitCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem cubeUniform_split {n:ℕ} (i:Fin (n+1)) (s:ℝ) (y:R245.HeatSpace n):
    cubeUniform ((splitCoord i).symm (s,y))=uniformInterval s*cubeUniform y:=by
  unfold cubeUniform
  rw [i.prod_univ_succAbove]
  simp only [splitCoord_symm_same,splitCoord_symm_other]

theorem cubeDensity_split {n:ℕ} (i:Fin (n+1)) (t s:ℝ) (x:R245.HeatSpace n):
    cubeDensity t ((splitCoord i).symm (s,x))=intervalDensity t s*cubeDensity t x:=by
  unfold cubeDensity
  rw [i.prod_univ_succAbove]
  simp only [splitCoord_symm_same,splitCoord_symm_other]

theorem cubeKernel_split {n:ℕ} (i:Fin (n+1)) (t s u:ℝ) (x y:R245.HeatSpace n):
    R245.heatKernel (n+1) t ((splitCoord i).symm (s,x)) ((splitCoord i).symm (u,y))=
      R245.heat1 t s u*R245.heatKernel n t x y:=by
  unfold R245.heatKernel
  rw [i.prod_univ_succAbove]
  simp only [splitCoord_symm_same,splitCoord_symm_other]

theorem cubeLaw_split {n:ℕ} (i:Fin (n+1)) (t s u:ℝ) (x y:R245.HeatSpace n):
    cubeLaw t ((splitCoord i).symm (s,x)) ((splitCoord i).symm (u,y))=
      intervalLaw t s u*cubeLaw t x y:=by
  unfold cubeLaw intervalLaw
  rw [cubeKernel_split,cubeDensity_split,cubeUniform_split]
  ring

theorem intervalPosterior_law_eq {t:ℝ} (ht:0< t) (x:ℝ) (q:ℝ→ℝ):
    intervalPosterior t q x=∫ y,intervalLaw t x y*q y:=by
  unfold intervalPosterior intervalHeatReal intervalLaw uniformInterval
  have he:(fun y=>R245.heat1 t x y*intervalI.indicator (fun _=>(1/2:ℝ)) y/intervalDensity t x*q y)=
      intervalI.indicator (fun y=>R245.heat1 t x y*(1/2)/intervalDensity t x*q y):=by
    funext y;by_cases hy:y∈intervalI <;> simp [hy]
  rw [he,integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  simp_rw [oneHeat1_eq,show intervalDensity t x=intervalW t x/2 by rw [intervalW_eq_density];ring]
  have H:(fun y=>intervalPref t*rawGaussian t x y*(1/2)/(intervalW t x/2)*q y)=
      fun y=>(intervalPref t/intervalW t x)*(rawGaussian t x y*q y):=by
    funext y
    field_simp [(intervalW_pos ht x).ne'] <;> ring
  rw [H,integral_const_mul]
  ring

theorem weightedJensen_square {α:Type*} [MeasurableSpace α] {μ:Measure α}
    {p f:α→ℝ} (hp:∀ x,0≤ p x) (hpm:∫ x,p x ∂μ=1)
    (hI:Integrable p μ) (h1:Integrable (fun x=>p x*f x) μ)
    (h2:Integrable (fun x=>p x*f x^2) μ):
    (∫ x,p x*f x ∂μ)^2≤∫ x,p x*f x^2 ∂μ:=by
  let m:=∫ x,p x*f x ∂μ
  have he:(∫ x,p x*(f x-m)^2 ∂μ)=
    (∫ x,p x*f x^2 ∂μ)-2*m*m+m^2:=by
    let H:α→ℝ:=fun x=>p x*f x^2-2*m*(p x*f x)
    have hH:Integrable H μ:=h2.sub (h1.const_mul (2*m))
    have he:(fun x=>p x*(f x-m)^2)=(fun x=>H x+m^2*p x):=funext fun x=>by dsimp [H];ring
    rw [he,integral_add hH (hI.const_mul (m^2))]
    unfold H
    rw [integral_sub h2 (h1.const_mul (2*m)),integral_const_mul,integral_const_mul,hpm,mul_one]
  have nonneg:0≤∫ x,p x*(f x-m)^2 ∂μ:=integral_nonneg fun x=>mul_nonneg (hp x) (sq_nonneg _)
  rw [he] at nonneg
  change m^2≤_
  nlinarith

end
end R248.Actual

end

/-! ## R248.ActualCoordinateIBP -/

@[expose] public section

/-! Genuine complete-coordinate integration by parts in finite product
Lebesgue space. The bridge works with actual line derivatives and
integrability; the weighted applications instantiate all hypotheses. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def CoordDeriv {d:ℕ} (i:Fin d) (f f1:R245.HeatSpace d→ℝ):Prop:=
  ∀ x,HasDerivAt (fun h=>f (R245.coordLine x i h)) (f1 x) 0

theorem coordDeriv_const {d:ℕ} (i:Fin d) (c:ℝ):CoordDeriv i (fun _=>c) (fun _=>0):=fun _=>hasDerivAt_const _ _

theorem coordDeriv_add {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1):CoordDeriv i (fun y=>f y+g y) (fun y=>f1 y+g1 y):=fun x=>(hf x).add (hg x)

theorem coordDeriv_sub {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1):CoordDeriv i (fun y=>f y-g y) (fun y=>f1 y-g1 y):=fun x=>(hf x).sub (hg x)

theorem coordDeriv_mul {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1):
    CoordDeriv i (fun y=>f y*g y) (fun y=>f1 y*g y+f y*g1 y):=by
  intro x
  simpa only [R245.coordLine_zero] using (hf x).fun_mul (hg x)

theorem coordDeriv_div {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1) (hg0:∀ x,g x≠0):
    CoordDeriv i (fun y=>f y/g y) (fun y=>(f1 y*g y-f y*g1 y)/(g y)^2):=by
  intro x
  have H:=(hf x).fun_div (hg x) (by simpa using hg0 x)
  simpa only [R245.coordLine_zero] using H

theorem coordDeriv_sq {d:ℕ} {i:Fin d} {f f1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1):CoordDeriv i (fun y=>f y^2) (fun y=>2*f y*f1 y):=by
  intro x
  have H:=(hf x).fun_pow 2
  simpa only [R245.coordLine_zero,show (2:ℕ)-1=1 by norm_num,pow_one,Nat.cast_ofNat] using H

theorem coordDeriv_unique {d:ℕ} {i:Fin d} {f g h:R245.HeatSpace d→ℝ}
    (hg:CoordDeriv i f g) (hh:CoordDeriv i f h):g=h:=funext fun x=>(hg x).unique (hh x)

theorem splitCoord_shift {n:ℕ} (i:Fin (n+1)) (s h:ℝ) (v:R245.HeatSpace n):
    R245.coordLine ((splitCoord i).symm (s,v)) i h=(splitCoord i).symm (s+h,v):=by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp only [R245.coordLine_same,splitCoord_symm_same]
  · intro j
    have hn:i.succAbove j≠i:=Fin.succAbove_ne _ _
    simp [R245.coordLine,hn,splitCoord_symm_other]

theorem coordDeriv_section {n:ℕ} {i:Fin (n+1)} {f f1:R245.HeatSpace (n+1)→ℝ}
    (hf:CoordDeriv i f f1) (v:R245.HeatSpace n) (s:ℝ):
    HasDerivAt (fun a=>f ((splitCoord i).symm (a,v))) (f1 ((splitCoord i).symm (s,v))) s:=by
  have H:=hf ((splitCoord i).symm (s,v))
  simp_rw [splitCoord_shift] at H
  have HH:=H.comp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simpa [Function.comp_def] using HH

theorem coord_global_IBP {n:ℕ} (i:Fin (n+1))
    {u u1 v v1:R245.HeatSpace (n+1)→ℝ}
    (hu:CoordDeriv i u u1) (hv:CoordDeriv i v v1)
    (hA:Integrable (fun x=>u x*v1 x))
    (hB:Integrable (fun x=>u1 x*v x))
    (hC:Integrable (fun x=>u x*v x)):
    ∫ x,u x*v1 x= -∫ x,u1 x*v x:=by
  let E:=splitCoord i
  let μ:Measure (ℝ×R245.HeatSpace n):=volume.prod volume
  have hE:MeasurePreserving E.symm μ volume:=(splitCoord_preserving i).symm
  have hA':Integrable (fun z:ℝ×R245.HeatSpace n=>u (E.symm z)*v1 (E.symm z)) μ:=
    (hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hA
  have hB':Integrable (fun z:ℝ×R245.HeatSpace n=>u1 (E.symm z)*v (E.symm z)) μ:=
    (hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hB
  have hC':Integrable (fun z:ℝ×R245.HeatSpace n=>u (E.symm z)*v (E.symm z)) μ:=
    (hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hC
  rw [←hE.integral_comp E.symm.measurableEmbedding (fun x=>u x*v1 x),
    ←hE.integral_comp E.symm.measurableEmbedding (fun x=>u1 x*v x),
    integral_prod_symm _ hA',integral_prod_symm _ hB',←integral_neg]
  apply integral_congr_ae
  filter_upwards [hA'.prod_left_ae,hB'.prod_left_ae,hC'.prod_left_ae] with y ha hb hc
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _=>coordDeriv_section hu y s) (fun s _=>coordDeriv_section hv y s) ha hb hc

end
end R248.Actual

end

/-! ## R248.ActualCubeProbability -/

@[expose] public section

/-! Actual normalized cube probability, product splitting and the bounded
integral interfaces used for the tensorized interval Poincare inequality. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def intervalProb:Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (uniformInterval x))
def cubeProb (d:ℕ):Measure (R245.HeatSpace d):=volume.withDensity (fun x=>ENNReal.ofReal (cubeUniform x))

instance intervalProb_probability:IsProbabilityMeasure intervalProb:=by
  constructor
  rw [intervalProb,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal uniformInterval_integrable (Eventually.of_forall uniformInterval_nonneg),
      uniformInterval_mass,ENNReal.ofReal_one]

instance cubeProb_probability (d:ℕ):IsProbabilityMeasure (cubeProb d):=by
  constructor
  rw [cubeProb,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (cubeUniform_integrable d) (Eventually.of_forall cubeUniform_nonneg),
      cubeUniform_mass,ENNReal.ofReal_one]

theorem intervalProb_eq:intervalProb=(1/2:ℝ≥0∞) • volume.restrict intervalI:=by
  unfold intervalProb uniformInterval
  have hf:(fun x:ℝ=>ENNReal.ofReal (intervalI.indicator (fun _=>(1/2:ℝ)) x))=
    intervalI.indicator (fun _=>(1/2:ℝ≥0∞)):=funext fun x=>by
      by_cases hx:x∈intervalI
      · simp [hx,one_div,ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ))]
      · simp [hx]
  rw [hf,withDensity_indicator (show MeasurableSet intervalI from measurableSet_Icc),withDensity_const]

theorem cubeProb_integral_eq {d:ℕ} (f:R245.HeatSpace d→ℝ):
    ∫ x,f x ∂cubeProb d=∫ x,cubeUniform x*f x:=by
  let H:R245.HeatSpace d→ℝ≥0:=fun x=>Real.toNNReal (cubeUniform x)
  have hH:Measurable H:=((cubeUniform_measurable d).real_toNNReal)
  have he:(fun x:R245.HeatSpace d=>ENNReal.ofReal (cubeUniform x))=(fun x=>(H x:ℝ≥0∞)):=funext fun x=>rfl
  rw [cubeProb,he,integral_withDensity_eq_integral_smul hH]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change (↑(H x):ℝ)*f x=cubeUniform x*f x
    rw [show (↑(H x):ℝ)=cubeUniform x from Real.coe_toNNReal _ (cubeUniform_nonneg _)]

theorem cubeProb_split {n:ℕ} (i:Fin (n+1)):
    MeasurePreserving (splitCoord i) (cubeProb (n+1)) (intervalProb.prod (cubeProb n)):=by
  let E:=splitCoord i
  have hE:=splitCoord_preserving i
  refine ⟨E.measurable,?_⟩
  unfold cubeProb intervalProb
  rw [prod_withDensity (uniformInterval_measurable.ennreal_ofReal) ((cubeUniform_measurable n).ennreal_ofReal)]
  ext s hs
  rw [Measure.map_apply E.measurable hs,withDensity_apply _ (E.measurable hs),withDensity_apply _ hs,
    ←lintegral_indicator (E.measurable hs),←lintegral_indicator hs,
    ←hE.lintegral_comp_emb E.measurableEmbedding]
  apply lintegral_congr
  intro x
  by_cases hx:E x∈s
  · have hx':splitCoord i x∈s:=hx
    simp only [indicator_of_mem hx,indicator_of_mem hx',indicator_of_mem (show x∈E ⁻¹' s from hx)]
    have H:=cubeUniform_split i (E x).1 (E x).2
    change cubeUniform (E.symm (E x))=uniformInterval (E x).1*cubeUniform (E x).2 at H
    rw [MeasurableEquiv.symm_apply_apply] at H
    rw [H,ENNReal.ofReal_mul (uniformInterval_nonneg _)]
  · have hx':splitCoord i x∉s:=hx
    simp [hx,hx',show x∉E ⁻¹' s from hx]

theorem bounded_prob_integrable {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):Integrable f μ:=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hb x)

theorem bounded_prob_mean_abs_le {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):|∫ x,f x ∂μ|≤ M:=by
  rw [←Real.norm_eq_abs]
  calc
    _≤∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫ _x,M ∂μ:=integral_mono (bounded_prob_integrable hf hM hb).norm (integrable_const _) (fun x=>by simpa only [Real.norm_eq_abs] using hb x)
    _=_:=by simp

theorem probability_Jensen_square {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):
    (∫ x,f x ∂μ)^2≤∫ x,f x^2 ∂μ:=by
  have hI:Integrable f μ:=bounded_prob_integrable hf hM hb
  have hI2:Integrable (fun x=>f x^2) μ:=bounded_prob_integrable (hf.pow_const (2:ℕ)) (sq_nonneg M)
    (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have H:=weightedJensen_square (p:=fun _=>1) (μ:=μ) (f:=f) (fun _=>zero_le_one)
    (by simp) (integrable_const _) (by simpa only [one_mul] using hI) (by simpa only [one_mul] using hI2)
  simpa only [one_mul] using H

end
end R248.Actual

end

/-! ## R248.ActualIntervalPoincare -/

@[expose] public section

/-! Elementary sharp-order interval Poincare, with true uniform
probability measure. Uses actual one-variable FTC, no abstract assumed
Poincare constant. The harmless constant 4 suffices for the manuscript. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem intervalProb_ae_mem:∀ᵐ x ∂intervalProb,x∈intervalI:=by
  rw [intervalProb_eq]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem intervalProb_integral_eq (g:ℝ→ℝ):
    ∫ x,g x ∂intervalProb=(1/2:ℝ)*∫ x in intervalI,g x:=by
  rw [intervalProb_eq,integral_smul_measure]
  norm_num [smul_eq_mul,ENNReal.toReal_div]

def realVariance {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:α→ℝ):ℝ:=
    (∫ x,(f x)^2 ∂μ)-(∫ x,f x ∂μ)^2

theorem realVariance_centered {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):
    realVariance μ f=∫ x,(f x-∫ y,f y ∂μ)^2 ∂μ:=by
  let m:=∫ x,f x ∂μ
  have hI:=bounded_prob_integrable hf hM hb (μ:=μ)
  have hI2:=bounded_prob_integrable (μ:=μ) (hf.pow_const (2:ℕ)) (sq_nonneg M)
      (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have he:(fun x=>(f x-m)^2)=(fun x=>f x^2-2*m*f x+m^2):=funext fun x=>by ring
  unfold realVariance
  change _=∫ x,(f x-m)^2 ∂μ
  rw [he]
  have hQ:Integrable (fun x=>f x^2-2*m*f x) μ:=hI2.sub (hI.const_mul (2*m))
  rw [integral_add hQ (integrable_const (m^2)),integral_sub hI2 (hI.const_mul (2*m)),
    integral_const_mul,integral_const]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  change (∫ x,f x^2 ∂μ)-m^2=(∫ x,f x^2 ∂μ)-2*m*m+m^2
  ring

theorem interval_pair_diff {f D:ℝ→ℝ} (hD:Measurable D) {B:ℝ} (hB:0≤ B) (hDb:∀ x,|D x|≤ B)
    (hder:∀ x,HasDerivAt f (D x) x) {s u:ℝ} (hs:s∈intervalI) (hu:u∈intervalI):
    (f s-f u)^2≤4*(∫ v,D v^2 ∂intervalProb):=by
  let I:=intervalI
  have hA:IntegrableOn D I:=by
    apply (integrableOn_const (C:=B) (by simp [I,intervalI,Real.volume_Icc] : volume I≠∞)).mono'
      hD.aestronglyMeasurable
    exact Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hDb x
  have hI:IntervalIntegrable D volume s u:=by
    apply (intervalIntegrable_iff).mpr (hA.mono_set _)
    intro x hx
    have H:=uIoc_subset_uIcc hx
    have hi:uIcc s u⊆I:=Set.uIcc_subset_Icc hs hu
    exact hi H
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hder x) hI
  have h1:|f s-f u|≤∫ v in I,|D v|:=by
    rw [abs_sub_comm,←H,←Real.norm_eq_abs]
    have h0:=intervalIntegral.norm_integral_le_integral_norm_uIoc (f:=D) (a:=s) (b:=u) (μ:=volume)
    apply h0.trans
    simp only [Real.norm_eq_abs]
    apply setIntegral_mono_set hA.abs (Eventually.of_forall fun x=>abs_nonneg _) ?_
    exact Eventually.of_forall fun x hx=>Set.uIcc_subset_Icc hs hu (uIoc_subset_uIcc hx)
  have h2:∫ v in I,|D v|=2*∫ v,|D v| ∂intervalProb:=by
    rw [intervalProb_integral_eq]
    ring
  have hJ:=probability_Jensen_square (μ:=intervalProb) (continuous_abs.measurable.comp hD) hB (fun x=>by simpa using hDb x)
  change (∫ v,|D v| ∂intervalProb)^2≤∫ v,|D v|^2 ∂intervalProb at hJ
  simp_rw [sq_abs] at hJ
  have hP:0≤∫ v,|D v| ∂intervalProb:=integral_nonneg fun _=>abs_nonneg _
  have h3:=pow_le_pow_left₀ (abs_nonneg _) (h1.trans_eq h2) 2
  rw [sq_abs] at h3
  nlinarith

theorem interval_poincare {f D:ℝ→ℝ} (hf:Measurable f) (hD:Measurable D)
    {M B:ℝ} (hM:0≤ M) (hB:0≤ B) (hb:∀ x,|f x|≤ M) (hDb:∀ x,|D x|≤ B)
    (hder:∀ x,HasDerivAt f (D x) x):
    realVariance intervalProb f≤4*(∫ v,D v^2 ∂intervalProb):=by
  rw [realVariance_centered hf hM hb]
  let E:=4*(∫ v,D v^2 ∂intervalProb)
  let m:=∫ y,f y ∂intervalProb
  have hm:=bounded_prob_mean_abs_le (μ:=intervalProb) hf hM hb
  have hA:Integrable (fun x=>(f x-m)^2) intervalProb:=by
    apply bounded_prob_integrable ((hf.sub_const m).pow_const (2:ℕ)) (sq_nonneg (2*M))
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by unfold m;linarith [hb x,hm])) 2
  calc
    _≤∫ _x,E ∂intervalProb:=by
      apply integral_mono_ae hA (integrable_const E)
      filter_upwards [intervalProb_ae_mem] with x hx
      have hF:Measurable (fun y=>f x-f y):=measurable_const.sub hf
      have hFb:∀ y,|f x-f y|≤2*M:=fun y=>(abs_sub _ _).trans (by linarith [hb x,hb y])
      have hJ:=probability_Jensen_square (μ:=intervalProb) hF (by positivity) hFb
      rw [integral_sub (integrable_const _) (bounded_prob_integrable hf hM hb),integral_const] at hJ
      simp only [probReal_univ,smul_eq_mul,one_mul] at hJ
      apply hJ.trans
      have hI:=bounded_prob_integrable (μ:=intervalProb) (hF.pow_const (2:ℕ)) (sq_nonneg (2*M))
        (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hFb y) 2)
      calc
        _≤∫ _y,E ∂intervalProb:=by
          apply integral_mono_ae hI (integrable_const E)
          filter_upwards [intervalProb_ae_mem] with y hy
          exact interval_pair_diff hD hB hDb hder hx hy
        _=_:=by simp
    _=_:=by simp [E]

end
end R248.Actual

end

/-! ## R248.ActualCubePoincare -/

@[expose] public section

/-! Dimension-free tensorization of the true interval Poincare inequality.
The conditional averages are actual uniform-coordinate integrals, and
their derivatives are justified by bounded dominated differentiation. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem coordLine_shift_add {d:ℕ} (x:R245.HeatSpace d) (i:Fin d) (h k:ℝ):
    R245.coordLine (R245.coordLine x i h) i k=R245.coordLine x i (h+k):=by
  funext j
  by_cases hj:j=i <;> simp [R245.coordLine,hj] <;> ring

theorem coordDeriv_at_shift {d:ℕ} {f D:R245.HeatSpace d→ℝ} {i:Fin d}
    (hD:CoordDeriv i f D) (x:R245.HeatSpace d) (h:ℝ):
    HasDerivAt (fun k=>f (R245.coordLine x i k)) (D (R245.coordLine x i h)) h:=by
  have H:=hD (R245.coordLine x i h)
  simp_rw [coordLine_shift_add] at H
  have HH:=H.comp_of_eq h ((hasDerivAt_id h).sub_const h) (by simp)
  convert! HH using 1
  · funext y
    simp only [Function.comp_def,id_eq]
    rw [show h+(y-h)=y by ring]
  · ring

theorem splitCoord_other_shift {n:ℕ} (i:Fin (n+1)) (j:Fin n) (s h:ℝ) (v:R245.HeatSpace n):
    R245.coordLine ((splitCoord i).symm (s,v)) (i.succAbove j) h=
      (splitCoord i).symm (s,R245.coordLine v j h):=by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp [R245.coordLine,Ne.symm (Fin.succAbove_ne i j),splitCoord_symm_same]
  · intro l
    by_cases hl:l=j
    · subst l;simp [R245.coordLine_same,splitCoord_symm_other]
    · have hne:i.succAbove l≠i.succAbove j:=fun he=>hl (Fin.succAbove_right_injective he)
      simp [R245.coordLine,hne,hl,splitCoord_symm_other]

def cubeSectionMean {n:ℕ} (i:Fin (n+1)) (f:R245.HeatSpace (n+1)→ℝ) (v:R245.HeatSpace n):ℝ:=
    ∫ s:ℝ,f ((splitCoord i).symm (s,v)) ∂intervalProb

theorem cubeSectionMean_measurable {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f):
    Measurable (cubeSectionMean i f):=by
  have H:Measurable (fun p:R245.HeatSpace n×ℝ=>f ((splitCoord i).symm (p.2,p.1))):=
    hf.comp ((splitCoord i).symm.measurable.comp (measurable_snd.prodMk measurable_fst))
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem cubeSectionMean_abs_le {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f)
    {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M) (v:R245.HeatSpace n):|cubeSectionMean i f v|≤ M:=by
  exact bounded_prob_mean_abs_le (hf.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))) hM (fun _=>hb _)

theorem cubeSectionMean_coordDeriv {n:ℕ} (i:Fin (n+1)) (j:Fin n)
    {f D:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f) (hD:Measurable D)
    {M B:ℝ} (hM:0≤ M) (hB:0≤ B) (hb:∀ x,|f x|≤ M) (hDb:∀ x,|D x|≤ B)
    (hder:CoordDeriv (i.succAbove j) f D):
    CoordDeriv j (cubeSectionMean i f) (cubeSectionMean i D):=by
  intro v
  let G:=fun h (s:ℝ)=>f ((splitCoord i).symm (s,R245.coordLine v j h))
  let G':=fun h (s:ℝ)=>D ((splitCoord i).symm (s,R245.coordLine v j h))
  have hm:∀ u:ℝ,Measurable (G u):=fun u=>hf.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hm':∀ u:ℝ,Measurable (G' u):=fun u=>hD.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hd:∀ u s:ℝ,HasDerivAt (fun h=>G h s) (G' u s) u:=by
    intro u s
    have H:=coordDeriv_at_shift hder ((splitCoord i).symm (s,v)) u
    simpa only [G,G',splitCoord_other_shift] using H
  obtain ⟨_,H⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=intervalProb)
      (F:=G) (F':=G') (x₀:=0) (bound:=fun _=>B) (s:=Metric.ball 0 1) (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
      (Eventually.of_forall fun u=>(hm u).aestronglyMeasurable)
      (bounded_prob_integrable (hm 0) hM (fun _=>hb _)) (hm' 0).aestronglyMeasurable
      (Eventually.of_forall fun s u _=>by rw [Real.norm_eq_abs];exact hDb _)
      (integrable_const B) (Eventually.of_forall fun s u _=>hd u s)
  simpa only [G,G',cubeSectionMean,R245.coordLine_zero] using H

theorem cubeProb_section_integral {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ}
    (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):
    ∫ x,f x ∂cubeProb (n+1)=∫ v,cubeSectionMean i f v ∂cubeProb n:=by
  let E:=splitCoord i
  have H:Integrable (fun p:ℝ×R245.HeatSpace n=>f (E.symm p)) (intervalProb.prod (cubeProb n)):=
    bounded_prob_integrable (hf.comp E.symm.measurable) hM (fun _=>hb _)
  rw [←(cubeProb_split i).symm.integral_comp E.symm.measurableEmbedding f,integral_prod_symm _ H]
  exact rfl

theorem cubeSectionMean_jensen_integral {n:ℕ} (i:Fin (n+1)) {f:R245.HeatSpace (n+1)→ℝ}
    (hf:Measurable f) {M:ℝ} (hM:0≤ M) (hb:∀ x,|f x|≤ M):
    ∫ v,(cubeSectionMean i f v)^2 ∂cubeProb n≤∫ x,f x^2 ∂cubeProb (n+1):=by
  rw [cubeProb_section_integral i (hf.pow_const (2:ℕ)) (sq_nonneg M)
    (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)]
  have h1:=bounded_prob_integrable (μ:=cubeProb n) ((cubeSectionMean_measurable i hf).pow_const (2:ℕ)) (sq_nonneg M)
    (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (cubeSectionMean_abs_le i hf hM hb v) 2)
  have h2:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i (hf.pow_const (2:ℕ))) (sq_nonneg M)
    (cubeSectionMean_abs_le i (hf.pow_const (2:ℕ)) (sq_nonneg M) (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2))
  apply integral_mono h1 h2
  intro v
  exact probability_Jensen_square (μ:=intervalProb)
    (hf.comp ((splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const))) hM (fun _=>hb _)

theorem cube_poincare (d:ℕ) (f:R245.HeatSpace d→ℝ) (D:Fin d→R245.HeatSpace d→ℝ)
    (hf:Measurable f) (hD:∀ i,Measurable (D i)) (M B:ℝ) (hM:0≤ M) (hB:0≤ B)
    (hb:∀ x,|f x|≤ M) (hDb:∀ i x,|D i x|≤ B)
    (hder:∀ i,CoordDeriv i f (D i)):
    realVariance (cubeProb d) f≤4*∑ i:Fin d,∫ x,D i x^2 ∂cubeProb d:=by
  induction d with
  | zero =>
    have he:f=(fun _=>f 0):=funext fun x=>congrArg f (Subsingleton.elim x 0)
    rw [he]
    simp [realVariance]
  | succ n ih =>
    let i:Fin (n+1):=0
    let E:=splitCoord i
    let F:=cubeSectionMean i f
    let D':Fin n→R245.HeatSpace n→ℝ:=fun j=>cubeSectionMean i (D (i.succAbove j))
    have hF:=cubeSectionMean_measurable i hf
    have hFbd:=cubeSectionMean_abs_le i hf hM hb
    have hD' (j:Fin n):Measurable (D' j):=cubeSectionMean_measurable i (hD _)
    have hD'bd (j:Fin n):∀ v,|D' j v|≤ B:=cubeSectionMean_abs_le i (hD _) hB (hDb _)
    have hD'der (j:Fin n):CoordDeriv j F (D' j):=
      cubeSectionMean_coordDeriv i j hf (hD _) hM hB hb (hDb _) (hder _)
    have hInd:=ih F D' hF hD' hFbd hD'bd hD'der
    have hDec:realVariance (cubeProb (n+1)) f=
        (∫ v,realVariance intervalProb (fun s=>f (E.symm (s,v))) ∂cubeProb n)+realVariance (cubeProb n) F:=by
      have hf2:∀ x,|f x^2|≤ M^2:=fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      unfold realVariance
      rw [cubeProb_section_integral i (hf.pow_const (2:ℕ)) (sq_nonneg M) hf2,cubeProb_section_integral i hf hM hb]
      have hA:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i (hf.pow_const (2:ℕ))) (sq_nonneg M)
        (cubeSectionMean_abs_le i (hf.pow_const (2:ℕ)) (sq_nonneg M) hf2)
      have hB2:=bounded_prob_integrable (μ:=cubeProb n) (hF.pow_const (2:ℕ)) (sq_nonneg M)
        (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hFbd v) 2)
      change _=(∫ v,cubeSectionMean i (fun x=>f x^2) v-F v^2 ∂cubeProb n)+_
      rw [integral_sub hA hB2];ring
    have hOne:(∫ v,realVariance intervalProb (fun s=>f (E.symm (s,v))) ∂cubeProb n)≤
      4*(∫ x,D i x^2 ∂cubeProb (n+1)):=by
      have hff:∀ x,|f x^2|≤ M^2:=fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      have hdd:∀ x,|(D i x)^2|≤ B^2:=fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hDb i x) 2
      rw [cubeProb_section_integral i ((hD i).pow_const (2:ℕ)) (sq_nonneg B) hdd,←integral_const_mul]
      have hA:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i (hf.pow_const (2:ℕ))) (sq_nonneg M)
        (cubeSectionMean_abs_le i (hf.pow_const (2:ℕ)) (sq_nonneg M) hff)
      have hB2:=bounded_prob_integrable (μ:=cubeProb n) (hF.pow_const (2:ℕ)) (sq_nonneg M)
        (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hFbd v) 2)
      have hI:Integrable (fun v=>realVariance intervalProb (fun s=>f (E.symm (s,v)))) (cubeProb n):=hA.sub hB2
      have hJ:=bounded_prob_integrable (μ:=cubeProb n) (cubeSectionMean_measurable i ((hD i).pow_const (2:ℕ))) (sq_nonneg B)
        (cubeSectionMean_abs_le i ((hD i).pow_const (2:ℕ)) (sq_nonneg B) hdd)
      apply integral_mono hI (hJ.const_mul 4)
      intro v
      exact interval_poincare
        (hf.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const)))
        ((hD i).comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const)))
        hM hB (fun _=>hb _) (fun _=>hDb i _) (fun s=>coordDeriv_section (hder i) v s)
    have hRest:∑ j:Fin n,∫ v,D' j v^2 ∂cubeProb n≤
        ∑ j:Fin n,∫ x,D (i.succAbove j) x^2 ∂cubeProb (n+1):=
      Finset.sum_le_sum (fun j _=>cubeSectionMean_jensen_integral i (hD _) hB (hDb _))
    rw [hDec,Fin.sum_univ_succAbove _ i]
    exact (add_le_add hOne (hInd.trans (mul_le_mul_of_nonneg_left hRest (by norm_num)))).trans_eq (by ring)

end
end R248.Actual

end

/-! ## R248.ActualGaussianScore -/

@[expose] public section

/-! Actual Gaussian coordinate score orthogonality, including off-diagonal
terms, and a dimension-free Bessel receiver for any bounded real datum. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem heat1_centered_first {t:ℝ} (ht:0< t) (x:ℝ):
    ∫ y,(y-x)*R245.heat1 t x y=0:=by
  have H:=R245.heat1_gauss_moment_one t 0 x ht le_rfl
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  simp at H
  simp_rw [sub_mul]
  rw [integral_sub hI ((R245.heat1_integrable t x ht).const_mul x),integral_const_mul,R245.heat1_mass t x ht,mul_one,H,sub_self]

theorem heat1_centered_integrable {t:ℝ} (ht:0< t) (x:ℝ):
    Integrable (fun y=>(y-x)*R245.heat1 t x y):=by
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  have he : (fun y=>(y-x)*R245.heat1 t x y) = (fun y=>y*R245.heat1 t x y) - (fun y=>x*R245.heat1 t x y) := by
    funext y; rw [Pi.sub_apply,sub_mul]
  rw [he]
  exact hI.sub ((R245.heat1_integrable t x ht).const_mul x)

theorem heat1_centered_second_integrable {t:ℝ} (ht:0< t) (x:ℝ):
    Integrable (fun y=>(y-x)^2*R245.heat1 t x y):=by
  have hI2:Integrable (fun y=>y^2*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 2
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  apply ((hI2.sub (hI.const_mul (2*x))).add ((R245.heat1_integrable t x ht).const_mul (x^2))).congr
  exact Eventually.of_forall fun y=>by simp only [Pi.add_apply,Pi.sub_apply];ring

theorem heat1_centered_second {t:ℝ} (ht:0< t) (x:ℝ):
    ∫ y,(y-x)^2*R245.heat1 t x y=2*t:=by
  have H1:=R245.heat1_gauss_moment_one t 0 x ht le_rfl
  have H2:=R245.heat1_gauss_moment_two t 0 x ht le_rfl
  simp at H1 H2
  have hI2:Integrable (fun y=>y^2*R245.heat1 t x y):=by simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 2
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  have he:(fun y=>(y-x)^2*R245.heat1 t x y)=(fun y=>y^2*R245.heat1 t x y-(2*x)*(y*R245.heat1 t x y)+x^2*R245.heat1 t x y):=funext fun y=>by ring
  rw [he]
  have hA:Integrable (fun y=>y^2*R245.heat1 t x y-(2*x)*(y*R245.heat1 t x y)):=hI2.sub (hI.const_mul (2*x))
  rw [integral_add hA ((R245.heat1_integrable t x ht).const_mul (x^2)),
    integral_sub hI2 (hI.const_mul (2*x)),integral_const_mul,integral_const_mul,R245.heat1_mass t x ht,H1,H2]
  ring

def gaussianPairFactor {d:ℕ} (t:ℝ) (x:R245.HeatSpace d) (i j k:Fin d) (y:ℝ):ℝ:=
    (if k=i then y-x k else 1)*(if k=j then y-x k else 1)*R245.heat1 t (x k) y

theorem gaussianPairFactor_integrable {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (i j k:Fin d):
    Integrable (gaussianPairFactor t x i j k):=by
  change Integrable (fun y=>(if k=i then y-x k else 1)*(if k=j then y-x k else 1)*R245.heat1 t (x k) y)
  by_cases hi:k=i <;> by_cases hj:k=j
  · simpa only [if_pos hi,if_pos hj,←pow_two] using heat1_centered_second_integrable ht (x k)
  · simpa only [if_pos hi,if_neg hj,mul_one] using heat1_centered_integrable ht (x k)
  · simpa only [if_neg hi,if_pos hj,one_mul] using heat1_centered_integrable ht (x k)
  · simpa only [if_neg hi,if_neg hj,one_mul] using R245.heat1_integrable t (x k) ht

theorem gaussianPairFactor_integral {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (i j k:Fin d):
    ∫ y,gaussianPairFactor t x i j k y=if k=i then (if k=j then 2*t else 0) else (if k=j then 0 else 1):=by
  by_cases hi:k=i <;> by_cases hj:k=j
  · simpa only [gaussianPairFactor,if_pos hi,if_pos hj,←pow_two] using heat1_centered_second ht (x k)
  · simpa only [gaussianPairFactor,if_pos hi,if_neg hj,mul_one] using heat1_centered_first ht (x k)
  · simpa only [gaussianPairFactor,if_neg hi,if_pos hj,one_mul] using heat1_centered_first ht (x k)
  · simpa only [gaussianPairFactor,if_neg hi,if_neg hj,one_mul] using R245.heat1_mass t (x k) ht

theorem gaussianPairKernel_eq {d:ℕ} (t:ℝ) (x y:R245.HeatSpace d) (i j:Fin d):
    (∏ k:Fin d,gaussianPairFactor t x i j k (y k))=
      (y i-x i)*(y j-x j)*R245.heatKernel d t x y:=by
  unfold gaussianPairFactor R245.heatKernel
  simp_rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

theorem gaussianPairKernel_integrable {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (i j:Fin d):
    Integrable (fun y=>(y i-x i)*(y j-x j)*R245.heatKernel d t x y):=by
  have H:Integrable (fun y:R245.HeatSpace d=>∏ k:Fin d,gaussianPairFactor t x i j k (y k)):=by
    exact (Integrable.fin_nat_prod (fun k:Fin d=>gaussianPairFactor_integrable ht x i j k))
  apply H.congr
  exact Eventually.of_forall (fun y=>gaussianPairKernel_eq t x y i j)

theorem gaussianPairKernel_integral {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (i j:Fin d):
    ∫ y,(y i-x i)*(y j-x j)*R245.heatKernel d t x y=if i=j then 2*t else 0:=by
  simp_rw [←gaussianPairKernel_eq]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [gaussianPairFactor_integral ht]
  by_cases hij:i=j
  · subst j
    have H:∀ k:Fin d,(if k=i then (if k=i then 2*t else 0) else (if k=i then 0 else 1))=(if k=i then 2*t else 1):=fun k=>by by_cases hk:k=i <;> simp [hk]
    simp_rw [H]
    simp [Finset.prod_ite_eq']
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij])

def gaussianLinearScore {d:ℕ} (x y:R245.HeatSpace d) (v:Fin d→ℝ):ℝ:=
    ∑ i,v i*(y i-x i)

theorem gaussianLinearScore_integrable_sq {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (v:Fin d→ℝ):
    Integrable (fun y=>(gaussianLinearScore x y v)^2*R245.heatKernel d t x y):=by
  let F:=fun i j:Fin d=>fun y:R245.HeatSpace d=>v i*v j*((y i-x i)*(y j-x j)*R245.heatKernel d t x y)
  have hI (i j:Fin d):Integrable (F i j):=(gaussianPairKernel_integrable ht x i j).const_mul _
  apply (integrable_finsetSum Finset.univ (fun i _=>integrable_finsetSum Finset.univ (fun j _=>hI i j))).congr
  exact Eventually.of_forall fun y=>by
    dsimp only
    unfold F gaussianLinearScore
    symm
    rw [pow_two,Finset.sum_mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _;ring

theorem gaussianLinearScore_moment {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (v:Fin d→ℝ):
    ∫ y,(gaussianLinearScore x y v)^2*R245.heatKernel d t x y=2*t*∑ i,(v i)^2:=by
  let F:=fun i j:Fin d=>fun y:R245.HeatSpace d=>v i*v j*((y i-x i)*(y j-x j)*R245.heatKernel d t x y)
  have hI (i j:Fin d):Integrable (F i j):=(gaussianPairKernel_integrable ht x i j).const_mul _
  have he:∀ y:R245.HeatSpace d,(gaussianLinearScore x y v)^2*R245.heatKernel d t x y=∑ i,∑ j,F i j y:=by
    intro y
    unfold F gaussianLinearScore
    rw [pow_two,Finset.sum_mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _;ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  have hE:∀ i:Fin d,(∫ y:R245.HeatSpace d,∑ j,F i j y)=∑ j,v i*v j*(if i=j then 2*t else 0):=by
    intro i
    rw [integral_finsetSum _ (fun j _=>hI i j)]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    rw [integral_const_mul,gaussianPairKernel_integral ht]
  simp_rw [hE]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp;ring
  · intro j hj hji;simp [Ne.symm hji]
  · intro hi;exact (hi (Finset.mem_univ i)).elim

end
end R248.Actual

end

/-! ## R248.ActualRealHeatSemigroup -/

@[expose] public section

/-! Actual real heat semigroup derivative factorization, using the
Gaussian bridge and exact first conditional moment (prior R245 tools). -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem real_heat_grad_bridge {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d) (x y:R245.HeatSpace d):
    ∫ z,R245.heatDK t i x z*R245.heatKernel d t z y=R245.heatDK (2*t) i x y:=by
  let m:R245.HeatSpace d:=fun j=>(x j+y j)/2
  have hb:∀ z:R245.HeatSpace d,R245.heatKernel d t x z*R245.heatKernel d t z y=
      R245.heatKernel d (2*t) x y*R245.heatKernel d (t/2) m z:=by
    intro z
    rw [R245.heatKernel_bridge t t _ _ _ ht ht]
    have he:(fun j:Fin d=>(t*x j+t*y j)/(t+t))=m:=by funext j;dsimp [m];field_simp [ht.ne'] <;> ring
    rw [he,show t+t=2*t by ring,show t*t/(2*t)=t/2 by field_simp [ht.ne'] <;> ring]
  have he:∀ z:R245.HeatSpace d,R245.heatDK t i x z*R245.heatKernel d t z y=
      (R245.heatKernel d (2*t) x y/(2*t))*((z i-x i)*R245.heatKernel d (t/2) m z):=by
    intro z
    unfold R245.heatDK
    calc
      _=((z i-x i)/(2*t))*(R245.heatKernel d t x z*R245.heatKernel d t z y):=by ring
      _=_:=by rw [hb];ring
  simp_rw [he]
  rw [integral_const_mul]
  have H:∫ z:R245.HeatSpace d,(z i-x i)*R245.heatKernel d (t/2) m z=m i-x i:=by
    simp_rw [sub_mul]
    rw [integral_sub (R245.bridge_moment1_integrable _ _ _ (by positivity)) ((R245.heatKernel_integrable _ _ (by positivity)).const_mul _),
      integral_const_mul,R245.heatKernel_mass _ _ (by positivity),R245.bridge_moment1 _ _ _ (by positivity),mul_one]
  rw [H]
  unfold R245.heatDK m
  field_simp [ht.ne'] <;> ring

theorem real_heat_DK_integrable {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d) (x:R245.HeatSpace d):
    Integrable (R245.heatDK t i x):=by
  have hM:Measurable (R245.heatDK t i x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
  apply ((R245.heatKernel_integrable (2*t) x (by positivity)).const_mul (R245.heatDKEnvelope d t)).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact R245.heatDK_wider_bound t ht i x y

theorem real_heat_grad_semigroup {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {f:R245.HeatSpace d→ℝ} (hf:Integrable f) (hfm:Measurable f) (x:R245.HeatSpace d):
    R245.heatR_DK t (R245.heatR t f) i x=R245.heatR_DK (2*t) f i x:=by
  let D:=R245.heatDK t i x
  let K:=fun z y:R245.HeatSpace d=>R245.heatKernel d t z y
  let B:=R245.heatPref d t
  have hB:0≤ B:=(R245.heatPref_pos d ht).le
  have hD:Measurable D:=by unfold D R245.heatDK R245.heatKernel R245.heat1;fun_prop
  have hK:Measurable (Function.uncurry K):=by unfold K Function.uncurry R245.heatKernel R245.heat1;fun_prop
  have hI:Integrable (fun p:R245.HeatSpace d×R245.HeatSpace d=>D p.1*K p.1 p.2*f p.2) (volume.prod volume):=by
    apply (((real_heat_DK_integrable ht i x).norm.mul_prod hf.norm).const_mul B).mono'
      (((hD.comp measurable_fst).mul hK).mul (hfm.comp measurable_snd)).aestronglyMeasurable
    exact Eventually.of_forall fun p=>by
      change ‖D p.1*K p.1 p.2*f p.2‖≤ B*(‖D p.1‖*‖f p.2‖)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (R245.heatKernel_nonneg _ _ _)]
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (R245.heatKernel_upper t ht p.1 p.2) (norm_nonneg (D p.1))) (norm_nonneg (f p.2))
      exact H.trans_eq (by dsimp [B,R245.heatPref];ring)
  unfold R245.heatR_DK
  simp only [R245.heatR,if_neg ht.ne']
  change (∫ z,D z*(∫ y,K z y*f y))=_
  simp_rw [←integral_const_mul,←mul_assoc]
  rw [integral_integral_swap (f:=fun z y=>D z*K z y*f y) hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    dsimp only
    rw [integral_mul_const,real_heat_grad_bridge ht i x y]

theorem real_heat_reversible_pair {d:ℕ} {t:ℝ} (ht:0< t) {f g:R245.HeatSpace d→ℝ}
    (hf:Integrable f) (hfm:Measurable f) (hgm:Measurable g) {M:ℝ} (hM:0≤ M) (hg:∀ x,|g x|≤ M):
    ∫ x,g x*R245.heatR t f x=∫ y,f y*R245.heatR t g y:=by
  let K:=fun x y:R245.HeatSpace d=>R245.heatKernel d t x y
  have hKm:Measurable (Function.uncurry K):=by unfold K Function.uncurry R245.heatKernel R245.heat1;fun_prop
  have hP:Integrable (fun p:R245.HeatSpace d×R245.HeatSpace d=>K p.1 p.2*|f p.2|) (volume.prod volume):=by
    -- Integrability from normalized Gaussian mass, Tonelli and f ∈ L¹.
    constructor
    · exact (hKm.mul (continuous_abs.measurable.comp (hfm.comp measurable_snd))).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      have he:∀ p:R245.HeatSpace d×R245.HeatSpace d,ENNReal.ofReal ‖K p.1 p.2*|f p.2|‖=
          ENNReal.ofReal (K p.1 p.2)*ENNReal.ofReal |f p.2|:=by
        intro p;rw [Real.norm_of_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (abs_nonneg _)),ENNReal.ofReal_mul (R245.heatKernel_nonneg _ _ _)]
      simp_rw [he]
      have hM:Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>ENNReal.ofReal (K p.1 p.2)*ENNReal.ofReal |f p.2|):=
        ((hKm.ennreal_ofReal).mul ((continuous_abs.measurable.comp (hfm.comp measurable_snd)).ennreal_ofReal))
      rw [lintegral_prod_symm _ hM.aemeasurable]
      have H:∀ y:R245.HeatSpace d,(∫⁻ x,ENNReal.ofReal (K x y)*ENNReal.ofReal |f y|)=ENNReal.ofReal |f y|:=by
        intro y
        have hm:Measurable (fun x:R245.HeatSpace d=>ENNReal.ofReal (K x y)):=by unfold K;exact ((R245.heatKernel_measurable.comp (show Measurable (fun x:R245.HeatSpace d=>(t,(x,y))) from measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal)
        rw [lintegral_mul_const _ hm]
        have he:∀ x:R245.HeatSpace d,K x y=R245.heatKernel d t y x:=fun x=>R245.heatKernel_symm t x y
        simp_rw [he,←ofReal_integral_eq_lintegral_ofReal (R245.heatKernel_integrable t y ht)
          (Eventually.of_forall fun x=>R245.heatKernel_nonneg _ _ _),R245.heatKernel_mass t y ht,ENNReal.ofReal_one,one_mul]
      simp_rw [H]
      simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral
  have hI:Integrable (fun p:R245.HeatSpace d×R245.HeatSpace d=>g p.1*K p.1 p.2*f p.2) (volume.prod volume):=by
    apply (hP.const_mul M).mono'
      ((((hgm.comp measurable_fst).mul hKm).mul (hfm.comp measurable_snd)).aestronglyMeasurable)
    exact Eventually.of_forall fun p=>by
      change ‖g p.1*K p.1 p.2*f p.2‖≤ M*(K p.1 p.2*|f p.2|)
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (R245.heatKernel_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg _) (R245.heatKernel_nonneg _ _ _)) (abs_nonneg _)).trans_eq (by ring)
  simp only [R245.heatR,if_neg ht.ne']
  change (∫ x,g x*(∫ y,K x y*f y))=∫ y,f y*(∫ x,R245.heatKernel d t y x*g x)
  simp_rw [←integral_const_mul,←mul_assoc]
  rw [integral_integral_swap (f:=fun x y=>g x*K x y*f y) hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by dsimp [K];rw [R245.heatKernel_symm t x y];ring

end
end R248.Actual

end

/-! ## R248.ActualGaussianBessel -/

@[expose] public section

/-! Bessel's inequality for the true Gaussian coordinate scores, proved
from their exact covariance and the nonnegative actual squared residual.
No dimension-dependent coordinate estimate enters the receiver. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem gaussianLinearScore_integrable_abs {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (v:Fin d→ℝ):
    Integrable (fun y=>|gaussianLinearScore x y v| *R245.heatKernel d t x y):=by
  have hI:=gaussianLinearScore_integrable_sq ht x v
  have hK:=R245.heatKernel_integrable t x ht
  have hm:Measurable (fun y=>|gaussianLinearScore x y v| *R245.heatKernel d t x y):=by unfold gaussianLinearScore R245.heatKernel R245.heat1;fun_prop
  apply (hK.add hI).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (R245.heatKernel_nonneg _ _ _))]
    have H:|gaussianLinearScore x y v|≤1+(gaussianLinearScore x y v)^2:=by
      nlinarith [sq_nonneg (|gaussianLinearScore x y v|-1/2),sq_abs (gaussianLinearScore x y v)]
    exact (mul_le_mul_of_nonneg_right H (R245.heatKernel_nonneg _ _ _)).trans_eq (by simp only [Pi.add_apply];ring)

theorem gaussianLinearScore_integrable_mul {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (v:Fin d→ℝ)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤ M) (hb:∀ y,|g y|≤ M):
    Integrable (fun y=>R245.heatKernel d t x y*g y*gaussianLinearScore x y v):=by
  have hm:Measurable (gaussianLinearScore x · v):=by unfold gaussianLinearScore;fun_prop
  have hk:Measurable (R245.heatKernel d t x):=by unfold R245.heatKernel R245.heat1;fun_prop
  apply ((gaussianLinearScore_integrable_abs ht x v).const_mul M).mono' ((hk.mul hg).mul hm).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    change ‖R245.heatKernel d t x y*g y*gaussianLinearScore x y v‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (R245.heatKernel_nonneg _ _ _)]
    calc
      _≤(R245.heatKernel d t x y*M)*|gaussianLinearScore x y v|:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y) (R245.heatKernel_nonneg _ _ _)) (abs_nonneg _)
      _=_:=by ring

theorem heatDK_linear_pair {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d) (v:Fin d→ℝ)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤ M) (hb:∀ y,|g y|≤ M):
    ∫ y,R245.heatKernel d t x y*g y*gaussianLinearScore x y v=
      2*t*∑ i,v i*R245.heatR_DK t g i x:=by
  have hI (i:Fin d):Integrable (fun y=>R245.heatDK t i x y*g y):=by
    have hm:Measurable (R245.heatDK t i x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    apply ((real_heat_DK_integrable ht i x).norm.const_mul M).mono' (hm.mul hg).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      change ‖R245.heatDK t i x y*g y‖≤_
      rw [norm_mul,Real.norm_eq_abs (g y)]
      exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)).trans_eq (by ring)
  have he:∀ y:R245.HeatSpace d,R245.heatKernel d t x y*g y*gaussianLinearScore x y v=
      ∑ i:Fin d,2*t*v i*(R245.heatDK t i x y*g y):=by
    intro y
    unfold gaussianLinearScore
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold R245.heatDK
    field_simp [ht.ne'] <;> ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>(hI i).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  unfold R245.heatR_DK
  ring

theorem actual_heat_score_bessel {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤ M) (hb:∀ y,|g y|≤ M):
    ∑ i:Fin d,(R245.heatR_DK t g i x)^2≤(∫ y,R245.heatKernel d t x y*g y^2)/(2*t):=by
  let v:=fun i:Fin d=>R245.heatR_DK t g i x
  let K:=R245.heatKernel d t x
  let L:=fun y=>gaussianLinearScore x y v
  have hI:=R245.heatR_bounded_integrable t ht (hg.pow_const (2:ℕ)) (M^2) (sq_nonneg _)
    (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2) x
  have hJ:=gaussianLinearScore_integrable_mul ht x v hg hM hb
  have hS:=gaussianLinearScore_integrable_sq ht x v
  have hE:0≤∫ y,K y*(g y-L y)^2:=integral_nonneg fun y=>mul_nonneg (R245.heatKernel_nonneg _ _ _) (sq_nonneg _)
  have he:(fun y=>K y*(g y-L y)^2)=(fun y=>K y*g y^2-2*(K y*g y*L y)+L y^2*K y):=funext fun y=>by ring
  rw [he] at hE
  have hQ:Integrable (fun y=>K y*g y^2-2*(K y*g y*L y)):=hI.sub (hJ.const_mul 2)
  rw [integral_add hQ hS,integral_sub hI (hJ.const_mul 2),integral_const_mul] at hE
  change 0≤(∫ y,K y*g y^2)-2*(∫ y,K y*g y*gaussianLinearScore x y v)+
    (∫ y,(gaussianLinearScore x y v)^2*K y) at hE
  rw [show K=R245.heatKernel d t x by rfl,heatDK_linear_pair ht x v hg hM hb,gaussianLinearScore_moment ht x v] at hE
  have hv:∑ i:Fin d,v i*R245.heatR_DK t g i x=∑ i,(v i)^2:=by
    apply Finset.sum_congr rfl;intro i _;unfold v;ring
  rw [hv] at hE
  apply (le_div_iff₀ (by positivity : 0<2*t)).mpr
  change (∑ i:Fin d,(v i)^2)*(2*t)≤_
  linarith

theorem actual_heat_score_bessel_bound {d:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤ M) (hb:∀ y,|g y|≤ M):
    ∑ i:Fin d,(R245.heatR_DK t g i x)^2≤ M^2/(2*t):=by
  refine (actual_heat_score_bessel ht x hg hM hb).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _≤∫ y:R245.HeatSpace d,R245.heatKernel d t x y*M^2:=by
      apply integral_mono
        (R245.heatR_bounded_integrable t ht (hg.pow_const (2:ℕ)) _ (sq_nonneg _)
          (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2) x)
        ((R245.heatKernel_integrable t x ht).mul_const _)
      intro y
      apply mul_le_mul_of_nonneg_left _ (R245.heatKernel_nonneg _ _ _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
    _=_:=by rw [integral_mul_const,R245.heatKernel_mass t x ht,one_mul]

theorem actual_heat_score_vector_bessel {d k:ℕ} {t:ℝ} (ht:0< t) (x:R245.HeatSpace d)
    (g:Fin k→R245.HeatSpace d→ℝ) (hg:∀ i,Measurable (g i))
    {M:ℝ} (hM:0≤ M) (hb:∀ y,∑ i,(g i y)^2≤ M^2):
    ∑ i:Fin k,∑ j:Fin d,(R245.heatR_DK t (g i) j x)^2≤ M^2/(2*t):=by
  have hbd:∀ i y,|g i y|≤ M:=by
    intro i y
    have h:= (Finset.single_le_sum (fun j _=>sq_nonneg (g j y)) (Finset.mem_univ i)).trans (hb y)
    nlinarith [sq_abs (g i y),abs_nonneg (g i y)]
  have hI (i:Fin k):Integrable (fun y=>R245.heatKernel d t x y*(g i y)^2):=
    R245.heatR_bounded_integrable t ht ((hg i).pow_const (2:ℕ)) _ (sq_nonneg _)
      (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hbd i y) 2) x
  calc
    _≤∑ i:Fin k,(∫ y,R245.heatKernel d t x y*(g i y)^2)/(2*t):=
      Finset.sum_le_sum fun i _=>actual_heat_score_bessel ht x (hg i) hM (hbd i)
    _=(∫ y,∑ i:Fin k,R245.heatKernel d t x y*(g i y)^2)/(2*t):=by
      rw [←Finset.sum_div,integral_finsetSum _ (fun i _=>hI i)]
    _≤(∫ y:R245.HeatSpace d,R245.heatKernel d t x y*M^2)/(2*t):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply integral_mono (integrable_finsetSum _ (fun i _=>hI i)) ((R245.heatKernel_integrable t x ht).mul_const _)
      intro y
      dsimp only
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb y) (R245.heatKernel_nonneg _ _ _)
    _=_:=by rw [integral_mul_const,R245.heatKernel_mass t x ht,one_mul]

theorem actual_heat_directional_L1 {d:ℕ} {t:ℝ} (ht:0< t) (y:R245.HeatSpace d) (v:Fin d→ℝ):
    (∫ x,|∑ i,R245.heatDK t i x y*v i|)≤ Real.sqrt (∑ i,(v i)^2/(2*t)):=by
  let L:=fun x=>gaussianLinearScore y x v
  let K:=R245.heatKernel d t y
  have hK:=R245.heatKernel_integrable t y ht
  have hA:Integrable (fun x=>K x* (|L x|/(2*t))):=by
    apply ((gaussianLinearScore_integrable_abs ht y v).const_mul ((2*t)⁻¹)).congr
    exact Eventually.of_forall fun x=>by dsimp [L,K];ring
  have hB:Integrable (fun x=>K x*(|L x|/(2*t))^2):=by
    apply ((gaussianLinearScore_integrable_sq ht y v).const_mul ((2*t)^2)⁻¹).congr
    exact Eventually.of_forall fun x=>by dsimp [L,K];rw [div_pow,sq_abs];ring
  have H:=weightedJensen_square (p:=K) (f:=fun x=>|L x|/(2*t))
    (fun x=>R245.heatKernel_nonneg _ _ _) (R245.heatKernel_mass t y ht) hK hA hB
  have hE:∀ x:R245.HeatSpace d,|∑ i,R245.heatDK t i x y*v i|=K x*(|L x|/(2*t)):=by
    intro x
    have he:(∑ i:Fin d,R245.heatDK t i x y*v i)= -(K x/(2*t))*L x:=by
      unfold R245.heatDK L gaussianLinearScore K
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [R245.heatKernel_symm t x y]
      ring
    rw [he,abs_mul,abs_neg,abs_div,abs_of_nonneg (R245.heatKernel_nonneg _ _ _),abs_of_pos (show 0<2*t by positivity)]
    ring
  have hF:∀ x:R245.HeatSpace d,K x*(|L x|/(2*t))^2=((2*t)^2)⁻¹*((gaussianLinearScore y x v)^2*R245.heatKernel d t y x):=by
    intro x;unfold K L;rw [div_pow,sq_abs];ring
  simp_rw [hF,integral_const_mul,gaussianLinearScore_moment ht y v] at H
  have hN:0≤∫ x,K x*(|L x|/(2*t)):=integral_nonneg fun x=>mul_nonneg (R245.heatKernel_nonneg _ _ _) (by positivity)
  simp_rw [hE]
  apply (Real.le_sqrt hN (Finset.sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (by positivity))).mpr
  rw [←Finset.sum_div]
  exact H.trans_eq (by field_simp [ht.ne'] <;> ring)

end
end R248.Actual

end

/-! ## R248.ActualFiniteProbabilityCS -/

@[expose] public section

/-! Finite-vector integral Cauchy-Schwarz on a genuine probability space.
The proof completes squares and includes the zero-energy case. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem finite_probability_CS {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {k:ℕ} (a b:Fin k→α→ℝ) (ha:∀ i,Measurable (a i)) (hb:∀ i,Measurable (b i))
    {A B:ℝ} (hA:0≤ A) (hB:0≤ B) (haB:∀ i x,|a i x|≤ A) (hbB:∀ i x,|b i x|≤ B):
    |∑ i,∫ x,a i x*b i x ∂μ|≤ Real.sqrt (∑ i,∫ x,(a i x)^2 ∂μ)*Real.sqrt (∑ i,∫ x,(b i x)^2 ∂μ):=by
  let U:=∑ i,∫ x,(a i x)^2 ∂μ
  let V:=∑ i,∫ x,(b i x)^2 ∂μ
  let W:=∑ i,∫ x,a i x*b i x ∂μ
  have hU:0≤ U:=Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hV:0≤ V:=Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hI (i:Fin k):Integrable (fun x=>(a i x)^2) μ:=
    bounded_prob_integrable ((ha i).pow_const (2:ℕ)) (sq_nonneg _) (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (haB i x) 2)
  have hJ (i:Fin k):Integrable (fun x=>(b i x)^2) μ:=
    bounded_prob_integrable ((hb i).pow_const (2:ℕ)) (sq_nonneg _) (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hbB i x) 2)
  have hK (i:Fin k):Integrable (fun x=>a i x*b i x) μ:=
    bounded_prob_integrable ((ha i).mul (hb i)) (mul_nonneg hA hB)
      (fun x=>by rw [abs_mul];exact mul_le_mul (haB i x) (hbB i x) (abs_nonneg _) hA)
  have H:∀ c:ℝ,0≤ U-2*c*W+c^2*V:=by
    intro c
    have h0:∀ i:Fin k,0≤(∫ x,(a i x-c*b i x)^2 ∂μ):=fun i=>integral_nonneg fun _=>sq_nonneg _
    have hE:∀ i:Fin k,(∫ x,(a i x-c*b i x)^2 ∂μ)=
        (∫ x,(a i x)^2 ∂μ)-2*c*(∫ x,a i x*b i x ∂μ)+c^2*(∫ x,(b i x)^2 ∂μ):=by
      intro i
      have he:(fun x=>(a i x-c*b i x)^2)=(fun x=>(a i x)^2-2*c*(a i x*b i x)+c^2*(b i x)^2):=funext fun x=>by ring
      have hQ:Integrable (fun x=>(a i x)^2-2*c*(a i x*b i x)) μ:=(hI i).sub ((hK i).const_mul _)
      rw [he,integral_add hQ ((hJ i).const_mul _),integral_sub (hI i) ((hK i).const_mul _),integral_const_mul,integral_const_mul]
    have hS:0≤∑ i,(∫ x,(a i x-c*b i x)^2 ∂μ):=Finset.sum_nonneg fun i _=>h0 i
    simp_rw [hE,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hS
    exact hS
  have hW:W^2≤ U*V:=by
    by_cases h:V=0
    · have hw:W=0:=by
        by_contra hw
        have H1:=H ((U+1)/(2*W))
        rw [h,mul_zero,add_zero] at H1
        have he:2*((U+1)/(2*W))*W=U+1:=by field_simp [hw] <;> ring
        rw [he] at H1
        linarith
      rw [h,hw];norm_num
    · have hv:0< V:=lt_of_le_of_ne hV (Ne.symm h)
      have H1:=H (W/V)
      have H2:0≤(U-2*(W/V)*W+(W/V)^2*V)*V:=mul_nonneg H1 hv.le
      have he:(U-2*(W/V)*W+(W/V)^2*V)*V=U*V-W^2:=by field_simp [h] <;> ring
      rw [he] at H2
      linarith
  change |W|≤ Real.sqrt U*Real.sqrt V
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hU,Real.sq_sqrt hV]
  exact hW

end
end R248.Actual

end

/-! ## R248.ActualCubePosteriorDerivatives -/

@[expose] public section

/-! Actual cube posterior coordinate derivatives from conditional
covariance. Clipping the coordinate outside the cube does not change
the source law, making all derivative inputs globally bounded. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def clippedCoord {d:ℕ} (i:Fin d) (y:R245.HeatSpace d):ℝ:=max (-1) (min 1 (y i))

theorem clippedCoord_measurable {d:ℕ} (i:Fin d):Measurable (clippedCoord i):=by
  unfold clippedCoord
  exact measurable_const.max (measurable_const.min (measurable_pi_apply i))

theorem clippedCoord_abs_le_one {d:ℕ} (i:Fin d) (y:R245.HeatSpace d):|clippedCoord i y|≤1:=by
  unfold clippedCoord
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clippedCoord_eq_on_cube {d:ℕ} (i:Fin d) {y:R245.HeatSpace d} (hy:y∈unitCube d):
    clippedCoord i y=y i:=by
  have H:=hy i
  unfold clippedCoord
  rw [min_eq_right H.2,max_eq_right H.1]

def cubeInput {d:ℕ} (q:R245.HeatSpace d→ℝ) (y:R245.HeatSpace d):ℝ:=cubeUniform y*q y

theorem cubeInput_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):Measurable (cubeInput q):=
  (cubeUniform_measurable d).mul hq

theorem cubeInput_abs_le {d:ℕ} {q:R245.HeatSpace d→ℝ} {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    ∀ y,|cubeInput q y|≤ M:=by
  intro y
  unfold cubeInput
  rw [abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cubeUniform_le_one _)).trans (hb y)

theorem cubeInput_clip {d:ℕ} (i:Fin d) (q:R245.HeatSpace d→ℝ) (y:R245.HeatSpace d):
    cubeInput (fun y=>clippedCoord i y*q y) y=y i*cubeInput q y:=by
  unfold cubeInput
  dsimp only
  by_cases hy:y∈unitCube d
  · rw [clippedCoord_eq_on_cube i hy];ring
  · rw [cubeUniform_indicator,indicator_of_notMem hy];ring

theorem cubeInput_coord_heat_deriv {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M)
    (x:R245.HeatSpace d):
    R245.heatR_DK t (cubeInput q) i x=
      (R245.heatR t (cubeInput (fun y=>clippedCoord i y*q y)) x-x i*R245.heatR t (cubeInput q) x)/(2*t):=by
  unfold R245.heatR_DK R245.heatDK
  simp only [R245.heatR,if_neg ht.ne']
  have hqB:=cubeInput_abs_le hM hb
  have hqiB:∀ y,|clippedCoord i y*q y|≤ M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have hI:=R245.heatR_bounded_integrable t ht (cubeInput_measurable hq) M hM hqB x
  have hI2:=R245.heatR_bounded_integrable t ht (cubeInput_measurable ((clippedCoord_measurable i).fun_mul hq)) M hM
    (cubeInput_abs_le hM hqiB) x
  rw [←integral_const_mul (x i),←integral_sub hI2 (hI.const_mul _),←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by dsimp only;rw [cubeInput_clip];ring

theorem cubeInput_heat_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q) (t:ℝ):
    Measurable (R245.heatR t (cubeInput q)):=by
  by_cases h:t=0
  · subst t
    have he:(R245.heatR 0 (cubeInput q))=cubeInput q:=funext fun x=>by simp [R245.heatR]
    rw [he];exact cubeInput_measurable hq
  · have hK:Measurable (fun z:R245.HeatSpace d×R245.HeatSpace d=>R245.heatKernel d t z.1 z.2*cubeInput q z.2):=
      ((R245.heatKernel_measurable.comp (measurable_const.prodMk measurable_id)).mul ((cubeInput_measurable hq).comp measurable_snd))
    have he:(R245.heatR t (cubeInput q))=fun x=>∫ y,R245.heatKernel d t x y*cubeInput q y:=funext fun x=>by simp [R245.heatR,h]
    rw [he]
    exact (hK.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem cubeDensity_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d):
    CoordDeriv i (cubeDensity t) (fun x=>cubeDensity t x*cubeScore t i x):=by
  intro x
  have H:=(cubeDensity_log_coord_deriv ht x i).exp
  have he:∀ h:ℝ,Real.exp (Real.log (cubeDensity t (R245.coordLine x i h)))=cubeDensity t (R245.coordLine x i h):=
    fun h=>Real.exp_log (cubeDensity_pos ht _)
  simp_rw [he] at H
  simpa [R245.coordLine_zero] using H

theorem cubePosterior_coordinate_mean {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d) (x:R245.HeatSpace d):
    cubePosterior t (clippedCoord i) x=postMean t (x i):=by
  let g:R245.HeatSpace d→ℝ:=cubeInput (fun _=>1)
  have hg:g=(cubeUniform (d:=d)):=by funext y;unfold g cubeInput;ring
  have hG:CoordDeriv i (R245.heatR t g) (R245.heatR_DK t g i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeInput_measurable measurable_const) 1 zero_le_one
      (cubeInput_abs_le (by norm_num) (fun _=>by norm_num)) x i
  have hG1:(R245.heatR t g)=cubeDensity t:=funext fun y=>by rw [hg,cubeDensity_heatR t ht]
  rw [hG1] at hG
  have he:=congrFun (coordDeriv_unique hG (cubeDensity_coord_deriv ht i)) x
  have H:=cubeInput_coord_heat_deriv ht i (q:=fun _=>1) (M:=1) measurable_const zero_le_one (fun _=>by norm_num) x
  change R245.heatR_DK t g i x=(R245.heatR t (cubeInput (fun y=>clippedCoord i y*1)) x-x i*R245.heatR t g x)/(2*t) at H
  rw [he,hG1] at H
  simp_rw [mul_one] at H
  rw [cubePosterior_eq_heat_div ht]
  unfold cubeInput at H
  have hp:=cubeDensity_pos ht x
  unfold cubeScore intervalScore at H
  field_simp [ht.ne'] at H
  apply (div_eq_iff hp.ne').mpr
  ring_nf at H ⊢
  linarith

def cubePostD {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    (cubePosterior t (fun y=>clippedCoord i y*q y) x-
      cubePosterior t (clippedCoord i) x*cubePosterior t q x)/(2*t)

theorem cubePosterior_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    CoordDeriv i (cubePosterior t q) (cubePostD t q i):=by
  have hG:CoordDeriv i (R245.heatR t (cubeInput q)) (R245.heatR_DK t (cubeInput q) i):=
    fun x=>R245.heatR_coord_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x i
  have hd:=coordDeriv_div hG (cubeDensity_coord_deriv ht i) (fun x=>(cubeDensity_pos ht x).ne')
  have he:(fun x=>R245.heatR t (cubeInput q) x/cubeDensity t x)=cubePosterior t q:=funext fun x=>(cubePosterior_eq_heat_div ht q x).symm
  rw [he] at hd
  intro x
  have H:=hd x
  convert! H using 1
  dsimp only
  rw [cubeInput_coord_heat_deriv ht i hq hM hb,cubePostD,cubePosterior_eq_heat_div ht,
    cubePosterior_coordinate_mean ht]
  rw [cubePosterior_eq_heat_div ht q]
  unfold cubeScore intervalScore cubeInput
  field_simp [ht.ne',(cubeDensity_pos ht x).ne'] <;> ring

def cubePostD2 {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i j:Fin d) (x:R245.HeatSpace d):ℝ:=
    (cubePostD t (fun y=>clippedCoord i y*q y) j x -
      cubePostD t (clippedCoord i) j x*cubePosterior t q x -
      cubePosterior t (clippedCoord i) x*cubePostD t q j x)/(2*t)

theorem cubePostD_coord_deriv {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    CoordDeriv j (cubePostD t q i) (cubePostD2 t q i j):=by
  have hqiB:∀ y,|clippedCoord i y*q y|≤ M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have H1:=cubePosterior_coord_deriv ht j ((clippedCoord_measurable i).fun_mul hq) hM hqiB
  have H2:=cubePosterior_coord_deriv ht j (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i)
  have H3:=cubePosterior_coord_deriv ht j hq hM hb
  intro x
  have H:=((coordDeriv_sub H1 (coordDeriv_mul H2 H3)) x).div_const (2*t)
  convert! H using 1
  dsimp [cubePostD2]
  ring

theorem cubePostD2_symmetric {d:ℕ} (t:ℝ) (i j:Fin d) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):
    cubePostD2 t q i j x=cubePostD2 t q j i x:=by
  unfold cubePostD2 cubePostD
  rw [show (fun y:R245.HeatSpace d=>clippedCoord j y*(clippedCoord i y*q y))=
    (fun y=>clippedCoord i y*(clippedCoord j y*q y)) by funext y;ring,
    show (fun y:R245.HeatSpace d=>clippedCoord j y*clippedCoord i y)=
    (fun y=>clippedCoord i y*clippedCoord j y) by funext y;ring]
  ring

theorem cubePostD_abs_le {d:ℕ} {t:ℝ} (ht:0< t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M) (x:R245.HeatSpace d):
    |cubePostD t q i x|≤ M/t:=by
  have hqiB:∀ y,|clippedCoord i y*q y|≤ M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have h1:=cubePosterior_abs_le ht x ((clippedCoord_measurable i).mul hq) hM hqiB
  have h2:=cubePosterior_abs_le ht x (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i)
  have h3:=cubePosterior_abs_le ht x hq hM hb
  unfold cubePostD
  rw [abs_div,abs_of_pos (show 0<2*t by positivity)]
  have H:=abs_sub (cubePosterior t (fun y=>clippedCoord i y*q y) x)
    (cubePosterior t (clippedCoord i) x*cubePosterior t q x)
  rw [abs_mul] at H
  apply (div_le_div_of_nonneg_right (H.trans (add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one))) (by positivity)).trans_eq
  ring

theorem cubePostD2_abs_le {d:ℕ} {t:ℝ} (ht:0< t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M) (x:R245.HeatSpace d):
    |cubePostD2 t q i j x|≤3*M/(2*t^2):=by
  have hqiB:∀ y,|clippedCoord i y*q y|≤ M:=fun y=>by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (clippedCoord_abs_le_one _ _)).trans (hb y)
  have H1:=cubePostD_abs_le ht j ((clippedCoord_measurable i).mul hq) hM hqiB x
  have H2:=cubePostD_abs_le ht j (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i) x
  have H3:=cubePostD_abs_le ht j hq hM hb x
  have H4:=cubePosterior_abs_le ht x hq hM hb
  have H5:=cubePosterior_abs_le ht x (clippedCoord_measurable i) zero_le_one (clippedCoord_abs_le_one i)
  unfold cubePostD2
  rw [abs_div,abs_of_pos (show 0<2*t by positivity)]
  have H:=abs_sub (cubePostD t (fun y=>clippedCoord i y*q y) j x -
      cubePostD t (clippedCoord i) j x*cubePosterior t q x)
    (cubePosterior t (clippedCoord i) x*cubePostD t q j x)
  have H':|cubePostD t (fun y=>clippedCoord i y*q y) j x -cubePostD t (clippedCoord i) j x*cubePosterior t q x|≤
      M/t+(1/t)*M:=by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add H1 (mul_le_mul H2 H4 (abs_nonneg _) (by positivity))
  have H'':|cubePosterior t (clippedCoord i) x*cubePostD t q j x|≤1*(M/t):=by rw [abs_mul];exact mul_le_mul H5 H3 (abs_nonneg _) zero_le_one
  apply (div_le_div_of_nonneg_right (H.trans (add_le_add H' H'')) (by positivity)).trans_eq
  ring

end
end R248.Actual

end

/-! ## R248.ActualCubeFiber -/

@[expose] public section

/-! Genuine coordinate fiber decomposition of the actual cube posterior,
and its conditional Jensen inequality. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def fiberInput {n:ℕ} (i:Fin (n+1)) (q:R245.HeatSpace (n+1)→ℝ) (v:R245.HeatSpace n) (u:ℝ):ℝ:=
  q ((splitCoord i).symm (u,v))

def fiberMean {n:ℕ} (i:Fin (n+1)) (t s:ℝ) (q:R245.HeatSpace (n+1)→ℝ) (v:R245.HeatSpace n):ℝ:=
  intervalPosterior t (fiberInput i q v) s

theorem fiberInput_measurable {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) (v:R245.HeatSpace n):
    Measurable (fiberInput i q v):=by
  unfold fiberInput
  let E:ℝ→R245.HeatSpace (n+1):=fun u=>(splitCoord i).symm (u,v)
  have hE:Measurable E:=(splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const)
  exact hq.comp hE

theorem intervalLaw_joint_measurable:Measurable (fun z:ℝ×ℝ×ℝ=>intervalLaw z.1 z.2.1 z.2.2):=by
  let E:ℝ×ℝ×ℝ→ℝ×ℝ:=fun z=>(z.1,z.2.1)
  have hE:Measurable E:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp:Measurable (fun p:ℝ×ℝ=>intervalDensity p.1 p.2):=by
    have H:(fun p:ℝ×ℝ=>intervalDensity p.1 p.2)=fun p=>intervalW p.1 p.2/2:=funext fun p=>by rw [intervalW_eq_density];ring
    rw [H];exact intervalW_joint_measurable.div_const _
  have hk:Measurable (fun z:ℝ×ℝ×ℝ=>R245.heat1 z.1 z.2.1 z.2.2):=by
    unfold R245.heat1;fun_prop
  have hu:Measurable (fun z:ℝ×ℝ×ℝ=>uniformInterval z.2.2):=uniformInterval_measurable.comp (measurable_snd.comp measurable_snd)
  have H:Measurable (fun z=>R245.heat1 z.1 z.2.1 z.2.2*uniformInterval z.2.2/intervalDensity (E z).1 (E z).2):=
    (hk.mul hu).div (hp.comp hE)
  simpa only [E,intervalLaw] using H

theorem fiberMean_positive_time_measurable {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ}
    (hq:Measurable q):
    Measurable (fun z:ℝ×ℝ×R245.HeatSpace n=>if 0< z.1 then fiberMean i z.1 z.2.1 q z.2.2 else 0):=by
  let X:=ℝ×ℝ×R245.HeatSpace n
  let E:X×ℝ→ℝ×ℝ×ℝ:=fun z=>(z.1.1,(z.1.2.1,z.2))
  let Y:X×ℝ→R245.HeatSpace (n+1):=fun z=>(splitCoord i).symm (z.2,z.1.2.2)
  have he:Measurable E:=(measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hy:Measurable Y:=(splitCoord i).symm.measurable.comp
    (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hF:Measurable (fun z:X×ℝ=>intervalLaw z.1.1 z.1.2.1 z.2*q ((splitCoord i).symm (z.2,z.1.2.2))):=by
    simpa only [E,Y,Function.comp_def] using ((intervalLaw_joint_measurable.comp he).fun_mul (hq.comp hy))
  have hInt:Measurable (fun z:X=>∫ u,intervalLaw z.1 z.2.1 u*fiberInput i q z.2.2 u):=by
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have H:Measurable (fun z:X=>if 0< z.1 then ∫ u,intervalLaw z.1 z.2.1 u*fiberInput i q z.2.2 u else 0):=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) hInt measurable_const
  convert! H using 1
  funext z
  by_cases ht:0< z.1
  · simp only [if_pos ht,fiberMean,intervalPosterior_law_eq ht]
  · simp [ht]

theorem fiberMean_measurable {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t) (s:ℝ)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q):Measurable (fiberMean i t s q):=by
  let E:R245.HeatSpace n→ℝ×ℝ×R245.HeatSpace n:=fun v=>(t,(s,v))
  have he:Measurable E:=measurable_const.prodMk (measurable_const.prodMk measurable_id)
  simpa [E,Function.comp_def,ht] using (fiberMean_positive_time_measurable i hq).comp he

theorem fiberMean_abs_le {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t) (s:ℝ)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M) (v:R245.HeatSpace n):
    |fiberMean i t s q v|≤ M:=
  intervalPosterior_abs_le ht (fiberInput_measurable i hq v) hM (fun u=>hb _) s

theorem cubePosterior_split {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t) (s:ℝ) (x:R245.HeatSpace n)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    cubePosterior t q ((splitCoord i).symm (s,x))=
      ∫ v,cubeLaw t x v*fiberMean i t s q v:=by
  let E:=splitCoord i
  let f:R245.HeatSpace (n+1)→ℝ:=fun y=>cubeLaw t (E.symm (s,x)) y*q y
  have hf:Integrable f:=cubePosterior_integrable_source ht _ hq hM hb
  have hE:MeasurePreserving E.symm ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))) volume:=
    (splitCoord_preserving i).symm
  have H:Integrable (fun z:ℝ×R245.HeatSpace n=>f (E.symm z)) ((volume:Measure ℝ).prod volume):=(hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hf
  unfold cubePosterior
  change (∫ y,f y)=_
  rw [←hE.integral_comp E.symm.measurableEmbedding f,integral_prod_symm _ H]
  apply integral_congr_ae
  filter_upwards with v
  change (∫ u,cubeLaw t (E.symm (s,x)) (E.symm (u,v))*q (E.symm (u,v)))=_
  simp_rw [show ∀ u,cubeLaw t (E.symm (s,x)) (E.symm (u,v))=intervalLaw t s u*cubeLaw t x v from fun u=>cubeLaw_split i t s u x v]
  have hEq:(fun u=>intervalLaw t s u*cubeLaw t x v*q (E.symm (u,v)))=
    fun u=>cubeLaw t x v*(intervalLaw t s u*fiberInput i q v u):=by funext u;unfold fiberInput E;ring
  rw [hEq,integral_const_mul,←intervalPosterior_law_eq ht];rfl

theorem cubePosterior_fiber_Jensen {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0< t) (s:ℝ) (x:R245.HeatSpace n)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hb:∀ y,|q y|≤ M):
    (cubePosterior t q ((splitCoord i).symm (s,x)))^2≤
      ∫ v,cubeLaw t x v*(fiberMean i t s q v)^2:=by
  have hm:=fiberMean_measurable i ht s hq
  have hmb:=fiberMean_abs_le i ht s hq hM hb
  rw [cubePosterior_split i ht s x hq hM hb]
  exact weightedJensen_square (cubeLaw_nonneg ht x) (cubeLaw_mass ht x) (cubeLaw_integrable ht x)
    (cubePosterior_integrable_source ht x hm hM hmb)
    (cubePosterior_integrable_source ht x (hm.pow_const (2:ℕ)) (sq_nonneg M)
      (fun v=>by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmb v) 2))

end
end R248.Actual

end
