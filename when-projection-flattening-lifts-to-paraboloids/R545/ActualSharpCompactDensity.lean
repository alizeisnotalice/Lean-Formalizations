module
public import R545.ActualUniformBallGeometry
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def sharpRadius (n:ℕ):ℝ:=(1/2:ℝ)^((n+1)^2)
def sharpOuterWeight (n:ℕ):ℝ:=(1/2:ℝ)^n
def sharpBallWeight (d n:ℕ):ℝ:=sharpOuterWeight n*(sharpRadius n)^((d:ℝ)/2)

theorem sharpRadius_pos (n:ℕ):0 < sharpRadius n:=by unfold sharpRadius;positivity
theorem sharpRadius_le_one (n:ℕ):sharpRadius n ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
theorem sharpBallWeight_pos (d n:ℕ):0 < sharpBallWeight d n:=by
  unfold sharpBallWeight sharpOuterWeight;have h:=sharpRadius_pos n;positivity
theorem sharpBallWeight_summable (d:ℕ):Summable (sharpBallWeight d):=by
  have h:Summable sharpOuterWeight:=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply h.of_nonneg_of_le (fun n=>(sharpBallWeight_pos d n).le)
  intro n
  exact mul_le_of_le_one_right (by unfold sharpOuterWeight;positivity)
    (Real.rpow_le_one (sharpRadius_pos n).le (sharpRadius_le_one n) (by positivity))

def sharpTotalWeight (d:ℕ):ℝ:=∑'n,sharpBallWeight d n
theorem sharpTotalWeight_pos (d:ℕ):0 < sharpTotalWeight d:=by
  have H:sharpBallWeight d 0 ≤ sharpTotalWeight d:=(sharpBallWeight_summable d).le_tsum 0
    (fun n _=>(sharpBallWeight_pos d n).le)
  exact (sharpBallWeight_pos d 0).trans_le H

def sharpUnnormalizedLaw (d:ℕ):Measure (EVec d):=
  Measure.sum (fun n=>ENNReal.ofReal (sharpBallWeight d n)•actualUniformBall d (sharpRadius n))
def sharpCompactLaw (d:ℕ):Measure (EVec d):=
  (ENNReal.ofReal (sharpTotalWeight d))⁻¹•sharpUnnormalizedLaw d

theorem sharpUnnormalizedLaw_mass (d:ℕ):sharpUnnormalizedLaw d univ=ENNReal.ofReal (sharpTotalWeight d):=by
  letI(n:ℕ):IsProbabilityMeasure (actualUniformBall d (sharpRadius n)):=actualUniformBall_probability (sharpRadius_pos n)
  rw[sharpUnnormalizedLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only[smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n=>(sharpBallWeight_pos d n).le) (sharpBallWeight_summable d)).symm

theorem sharpCompactLaw_probability (d:ℕ):IsProbabilityMeasure (sharpCompactLaw d):=by
  constructor
  rw[sharpCompactLaw,smul_apply,smul_eq_mul,sharpUnnormalizedLaw_mass,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sharpTotalWeight_pos d)) ENNReal.ofReal_ne_top]

theorem sharpCompactLaw_supported (d:ℕ):sharpCompactLaw d (closedBall 0 1)ᶜ=0:=by
  rw[sharpCompactLaw,smul_apply,smul_eq_mul,sharpUnnormalizedLaw,
    Measure.sum_apply _ measurableSet_closedBall.compl]
  simp only[smul_apply,smul_eq_mul]
  have h(n:ℕ):actualUniformBall d (sharpRadius n) (closedBall 0 1)ᶜ=0:=by
    rw[actualUniformBall,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_closedBall.compl]
    have he:(closedBall (0:EVec d) 1)ᶜ∩closedBall 0 (sharpRadius n)=∅:=by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact hx.1 (closedBall_subset_closedBall (sharpRadius_le_one n) hx.2)
    rw[he,measure_empty,mul_zero]
  simp[h]

theorem sharpCompactLaw_ball_mass (d n:ℕ):
    ENNReal.ofReal (sharpBallWeight d n/sharpTotalWeight d)≤ sharpCompactLaw d (closedBall 0 (sharpRadius n)):=by
  rw[sharpCompactLaw,smul_apply,smul_eq_mul,sharpUnnormalizedLaw,Measure.sum_apply _ measurableSet_closedBall]
  simp only[smul_apply,smul_eq_mul]
  have hB:actualUniformBall d (sharpRadius n) (closedBall 0 (sharpRadius n))=1:=by
    rw[actualUniformBall,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_closedBall,inter_self]
    change (ballSmoothVolume d (sharpRadius n))⁻¹*ballSmoothVolume d (sharpRadius n)=1
    rw[ENNReal.inv_mul_cancel (ballSmoothVolume_pos (sharpRadius_pos n)).ne' (ballSmoothVolume_lt_top _ _).ne]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum n) _)
  rw[hB,mul_one,ENNReal.ofReal_div_of_pos (sharpTotalWeight_pos d),div_eq_mul_inv,mul_comm]

def sharpDensityAtom {d:ℕ}(n:ℕ)(x:EVec d):ℝ≥0∞:=
  ENNReal.ofReal ((sharpRadius n)^((d:ℝ)/2))*(ballSmoothVolume d (sharpRadius n))⁻¹*
      (closedBall (0:EVec d) (sharpRadius n)).indicator (fun _=>1) x
def sharpDensityENN {d:ℕ}(x:EVec d):ℝ≥0∞:=
  ∑'n,ENNReal.ofReal (sharpOuterWeight n)*sharpDensityAtom n x

theorem sharpDensityAtom_measurable {d:ℕ}(n:ℕ):Measurable (sharpDensityAtom (d:=d) n):=
  measurable_const.mul (measurable_const.indicator measurableSet_closedBall)
theorem sharpDensityENN_measurable {d:ℕ}:Measurable (sharpDensityENN (d:=d)):=
  Measurable.tsum (fun n=>measurable_const.mul (sharpDensityAtom_measurable n))

theorem sharpDensityAtom_square {d:ℕ}(hd:0 < d)(n:ℕ):
    (∫⁻x,(sharpDensityAtom (d:=d) n x)^2)=ENNReal.ofReal ((ballVolumeFactor d)⁻¹):=by
  let V:=ballSmoothVolume d (sharpRadius n)
  let r:=sharpRadius n
  have hr:0 < r:=sharpRadius_pos n
  have hV:0 < V:=ballSmoothVolume_pos hr
  have hVt:V≠∞:=(ballSmoothVolume_lt_top _ _).ne
  have hEq:(fun x:EVec d=>(sharpDensityAtom n x)^2)=(fun x=>
      (ENNReal.ofReal (r^((d:ℝ)/2))*V⁻¹)^2*(closedBall 0 r).indicator (fun _=>1) x):=by
    funext x
    by_cases hx:x∈closedBall (0:EVec d) r <;> simp[sharpDensityAtom,V,r,hx,mul_pow]
  have hI:Measurable ((closedBall (0:EVec d) r).indicator (fun _=>(1:ℝ≥0∞))):=
    measurable_const.indicator measurableSet_closedBall
  rw[hEq,lintegral_const_mul'' _ hI.aemeasurable,
    lintegral_indicator measurableSet_closedBall,setLIntegral_const,one_mul]
  change (ENNReal.ofReal (r^((d:ℝ)/2))*V⁻¹)^2*V=_
  rw[show (ENNReal.ofReal (r^((d:ℝ)/2))*V⁻¹)^2*V=
      (ENNReal.ofReal (r^((d:ℝ)/2)))^2*V⁻¹ from by
        rw[mul_pow,pow_two V⁻¹]
        calc
          _=(ENNReal.ofReal (r^((d:ℝ)/2)))^2*V⁻¹*(V⁻¹*V):=by ac_rfl
          _=_:=by rw[ENNReal.inv_mul_cancel hV.ne' hVt,mul_one],
    ←ENNReal.ofReal_pow (Real.rpow_nonneg hr.le _),←Real.rpow_natCast,
    ←Real.rpow_mul hr.le,show (d:ℝ)/2*((2:ℕ):ℝ)=d by push_cast;ring,Real.rpow_natCast]
  rw[show V=ENNReal.ofReal (r^d*ballVolumeFactor d) from ballSmoothVolume_formula hd hr,
    ←ENNReal.ofReal_inv_of_pos (by have h:=ballVolumeFactor_pos d;positivity),←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  field_simp[(ballVolumeFactor_pos d).ne',hr.ne']

theorem sharpDensityENN_square_finite {d:ℕ}(hd:0 < d):
    (∫⁻x,(sharpDensityENN (d:=d) x)^2)≤ENNReal.ofReal (4*(ballVolumeFactor d)⁻¹):=by
  let w:=fun n=>ENNReal.ofReal (sharpOuterWeight n)
  have hwSum:(∑'n,w n)=2:=by
    change (∑'n:ℕ,ENNReal.ofReal ((1/2:ℝ)^n))=2
    rw[←ENNReal.ofReal_tsum_of_nonneg (fun n:ℕ=>show 0 ≤ (1/2:ℝ)^n by positivity)
      (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)),
      tsum_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)]
    norm_num
  have hPoint(x:EVec d):(sharpDensityENN x)^2 ≤ 2*∑'n,w n*(sharpDensityAtom n x)^2:=by
    let f:=fun n=>w n^(1/2:ℝ)
    let g:=fun n=>w n^(1/2:ℝ)*sharpDensityAtom n x
    have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure ℕ)
      (show (2:ℝ).HolderConjugate 2 from by norm_num[Real.holderConjugate_iff])
      (Measurable.of_discrete (f:=f)).aemeasurable (Measurable.of_discrete (f:=g)).aemeasurable
    have hEq:∀n,f n*g n=w n*sharpDensityAtom n x:=by
      intro n;dsimp[f,g];rw[←mul_assoc,←ENNReal.rpow_add_of_nonneg (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num),
        show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one]
    have hf2:∀n,(f n)^2=w n:=by
      intro n;dsimp[f];rw[←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
        show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one]
    have hg2:∀n,(g n)^2=w n*(sharpDensityAtom n x)^2:=by
      intro n;dsimp[g];rw[mul_pow]
      rw[show (w n^(1/2:ℝ))^2=w n from hf2 n]
    change (∑'n,w n*sharpDensityAtom n x)^2 ≤ _
    have H2:∑'n,f n*g n≤(∑'n,w n)^(1/2:ℝ)*(∑'n,w n*(sharpDensityAtom n x)^2)^(1/2:ℝ):=by
      simpa only[Pi.mul_apply,lintegral_count,ENNReal.rpow_two,hf2,hg2] using H
    rw[←show (∑'n,f n*g n)=(∑'n,w n*sharpDensityAtom n x) from tsum_congr hEq]
    refine (pow_le_pow_left' H2 2).trans_eq ?_
    rw[←ENNReal.rpow_natCast,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one,hwSum]
  have hMeas(n:ℕ):Measurable (fun x:EVec d=>w n*(sharpDensityAtom n x)^2):=
    measurable_const.mul ((sharpDensityAtom_measurable n).pow_const _)
  have hS:Measurable (fun x:EVec d=>∑'n,w n*(sharpDensityAtom n x)^2):=
    Measurable.tsum hMeas
  have hInner(n:ℕ):(∫⁻x:EVec d,w n*(sharpDensityAtom n x)^2)=
      w n*ENNReal.ofReal (ballVolumeFactor d)⁻¹:=by
    rw[lintegral_const_mul'' _ ((sharpDensityAtom_measurable (d:=d) n).pow_const 2).aemeasurable,
      sharpDensityAtom_square hd]
  refine (lintegral_mono hPoint).trans_eq ?_
  rw[lintegral_const_mul'' _ hS.aemeasurable,
    lintegral_tsum (fun n=>(hMeas n).aemeasurable)]
  simp_rw[hInner]
  rw[ENNReal.tsum_mul_right,hwSum,←mul_assoc,show (2:ℝ≥0∞)*2=4 by norm_num,
    show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]

end
end R545.Actual
