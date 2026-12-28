module
public import R533.ActualSignLpUpper
public import R533.ActualCirclePhases
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace R533.Actual
open MeasureTheory Real Set
open scoped ENNReal ComplexConjugate
noncomputable section

theorem haar_one_volume : (AddCircle.haarAddCircle : Measure Torus)=volume:=by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T:=(1:ℝ))).symm

theorem haarLp_formula {p:ℝ}(hp:0<p){F:Torus→ℂ}(hF:Continuous F):
    haarLp (ENNReal.ofReal p) F =
      (∫t,‖F t‖^p ∂(volume:Measure Torus))^(1/p):=by
  unfold haarLp
  rw[haar_one_volume,lpNorm_eq_integral_norm_rpow_toReal
    (by simpa using hp) (by simp) hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,one_div]

theorem haarLp_uniform_upper {p:ℝ}(hp:0<p){F:Torus→ℂ}(hF:Continuous F)
    {M:ℝ}(hM:0≤M)(hBound:∀t,‖F t‖≤M):
    haarLp (ENNReal.ofReal p) F≤M:=by
  rw[haarLp_formula hp hF]
  have hI:Integrable (fun t=>‖F t‖^p) (volume:Measure Torus):=
    (hF.norm.rpow_const (fun _=>Or.inr hp.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hM':(∫t,‖F t‖^p ∂(volume:Measure Torus))≤M^p:=by
    calc
      _≤∫_t:Torus,M^p ∂(volume:Measure Torus):=
        integral_mono hI (integrable_const _) fun t=>Real.rpow_le_rpow (norm_nonneg _) (hBound t) hp.le
      _=M^p:=by rw[←haar_one_volume];simp
  calc
    _≤(M^p)^(1/p):=Real.rpow_le_rpow (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) hM' (by positivity)
    _=M:=by rw[←Real.rpow_mul hM,mul_one_div_cancel hp.ne',Real.rpow_one]

theorem haarLp_interval_lower {p:ℝ}(hp:0<p){F:Torus→ℂ}(hF:Continuous F)
    {a b L:ℝ}(hab:a<b)(hlen:b≤a+1)(hL:0≤L)
    (hBound:∀t∈Ioc a b,L≤‖F (t:Torus)‖):
    L*(b-a)^(1/p)≤haarLp (ENNReal.ofReal p) F:=by
  rw[haarLp_formula hp hF,←AddCircle.integral_preimage (T:=(1:ℝ)) a]
  have hC:Continuous (fun t:ℝ=>‖F (t:Torus)‖^p):=
    (hF.comp (AddCircle.continuous_mk' 1)).norm.rpow_const (fun _=>Or.inr hp.le)
  have hI:IntegrableOn (fun t:ℝ=>‖F (t:Torus)‖^p) (Ioc a (a+1)):=
    (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hI':IntegrableOn (fun t:ℝ=>‖F (t:Torus)‖^p) (Ioc a b):=
    hI.mono_set (Ioc_subset_Ioc_right hlen)
  have hlow: L^p*(b-a)≤∫t in Ioc a (a+1),‖F (t:Torus)‖^p:=by
    calc
      _=∫_t in Ioc a b,L^p:=by rw[setIntegral_const,Real.volume_real_Ioc_of_le hab.le,smul_eq_mul,mul_comm]
      _≤∫t in Ioc a b,‖F (t:Torus)‖^p:=
        by
          apply integral_mono_ae (integrable_const _) hI'
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Real.rpow_le_rpow hL (hBound t ht) hp.le
      _≤_:=integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hlen) le_rfl)
        (Filter.Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _) hI
  calc
    _=(L^p*(b-a))^(1/p):=by
      rw[Real.mul_rpow (Real.rpow_nonneg hL _) (sub_nonneg.mpr hab.le),
        ←Real.rpow_mul hL,mul_one_div_cancel hp.ne',Real.rpow_one]
    _≤_:=Real.rpow_le_rpow (by positivity) hlow (by positivity)

theorem log1250_lt : Real.log 1250 < 15/2:=by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  have he: (27/10:ℝ)<Real.exp 1:=by linarith[Real.exp_one_gt_d9]
  have hpow:(27/10:ℝ)^7<(Real.exp 1)^7:=pow_lt_pow_left₀ he (by norm_num) (by decide)
  rw[←Real.exp_natCast_mul] at hpow
  have hpow' : (27/10:ℝ)^7 < Real.exp 7 := by exact_mod_cast hpow
  have hhalf:(3/2:ℝ)≤Real.exp (1/2):=by linarith[Real.add_one_le_exp (1/2)]
  calc
    (1250:ℝ)<(27/10)^7*(3/2):=by norm_num
    _≤Real.exp 7*Real.exp (1/2):=
      mul_le_mul hpow'.le hhalf (by norm_num) (by positivity)
    _=Real.exp (15/2):=by rw[←Real.exp_add];norm_num

theorem arc_rpow_lower {p:ℝ}(hp:10000≤p):
    (99925/100000:ℝ)≤(1/1250:ℝ)^(1/p):=by
  have hp':0<p:=by linarith
  have hl:Real.log (1/1250:ℝ)> -(15/2):=by
    rw[one_div,Real.log_inv]
    linarith[log1250_lt]
  rw[Real.rpow_def_of_pos (by norm_num)]
  calc
    (99925/100000:ℝ)≤Real.log (1/1250:ℝ)*(1/p)+1:=by
      have hh:-(15/2)/p≤Real.log (1/1250:ℝ)/p:=(div_le_div_iff_of_pos_right hp').2 hl.le
      have hg:-(15/2)/10000≤-(15/2)/p:=by
        apply (div_le_div_iff₀ (by norm_num) hp').2
        linarith
      rw[←div_eq_mul_one_div]
      linarith
    _≤_:=Real.add_one_le_exp _

end
end R533.Actual
