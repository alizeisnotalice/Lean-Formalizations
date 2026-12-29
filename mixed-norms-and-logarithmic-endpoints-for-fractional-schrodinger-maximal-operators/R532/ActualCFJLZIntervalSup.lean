module
public import R532.ActualCFJLZPhysicalDyadic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology Interval

abbrev intervalEndpoints (a b:ℝ):Type :=
  {p:ℝ×ℝ // a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}

def actualIntervalSup (φ:ℝ → ℝ)(h:ℝ → ℂ)(a b:ℝ)(z:Plane):ℝ :=
  (⨆p:intervalEndpoints a b,ENNReal.ofReal (physicalIntervalAmplitude φ h z p.1.1 p.1.2)).toReal

theorem physicalPhaseIntervalIntegrable (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(z:Plane)(a b:ℝ):IntervalIntegrable (physicalPhaseDensity φ h z) volume a b :=by
  constructor
  · let ν:Measure ℝ:=volume.restrict (Ioc a b)
    haveI:IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ioc,ENNReal.ofReal_lt_top]⟩
    exact ((physicalPhaseDensity_memLp φ h hφ hh hLp z).restrict (Ioc a b)).integrable (by norm_num)
  · let ν:Measure ℝ:=volume.restrict (Ioc b a)
    haveI:IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ioc,ENNReal.ofReal_lt_top]⟩
    exact ((physicalPhaseDensity_memLp φ h hφ hh hLp z).restrict (Ioc b a)).integrable (by norm_num)

theorem actualIntervalAmplitude_continuous (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(z:Plane){a b:ℝ}(hab:a ≤ b):
    Continuous (fun p:intervalEndpoints a b=>physicalIntervalAmplitude φ h z p.1.1 p.1.2) :=by
  let f:=physicalPhaseDensity φ h z
  let P:=fun x=>∫t in a..x,f t
  have hInt:=physicalPhaseIntervalIntegrable φ h hφ hh hLp z a b
  have hCont:ContinuousOn P (Icc a b):=by
    rw [←uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have h1:Continuous (fun p:intervalEndpoints a b=>P p.1.1):=
    hCont.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun p=>⟨p.2.1,p.2.2.1.trans p.2.2.2⟩)
  have h2:Continuous (fun p:intervalEndpoints a b=>P p.1.2):=
    hCont.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun p=>⟨p.2.1.trans p.2.2.1,p.2.2.2⟩)
  have hEq:(fun p:intervalEndpoints a b=>physicalIntervalAmplitude φ h z p.1.1 p.1.2)=
      fun p=>‖P p.1.2-P p.1.1‖:=by
    funext p
    unfold physicalIntervalAmplitude
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le p.2.2.1]
    have ha:IntervalIntegrable f volume a p.1.1:=physicalPhaseIntervalIntegrable φ h hφ hh hLp z a p.1.1
    have hb:IntervalIntegrable f volume a p.1.2:=physicalPhaseIntervalIntegrable φ h hφ hh hLp z a p.1.2
    rw [←intervalIntegral.integral_interval_sub_left hb ha]
  rw [hEq]
  exact (h2.sub h1).norm

theorem actualIntervalSup_measurable (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){a b:ℝ}(hab:a ≤ b):
    Measurable (actualIntervalSup φ h a b) :=by
  unfold actualIntervalSup
  apply Measurable.ennreal_toReal
  have H:=measurable_iSup_of_lowerSemicontinuous
    (fun p=>ENNReal.measurable_ofReal.comp ((measurable_frequencyIntegral _
      (physicalPhaseDensity_measurable φ h hφ hh) _).norm))
    (fun z=>(ENNReal.continuous_ofReal.comp (actualIntervalAmplitude_continuous φ h hφ hh hLp z hab)).lowerSemicontinuous)
  convert H using 1
  funext z
  simp [iSup_apply,Function.comp_def,physicalIntervalAmplitude]

theorem actualIntervalSup_finite_bound (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){B:ℝ}(hB:0 ≤ B)(hEn:(∫ξ,‖h ξ‖^2) ≤ B^2)
    {a b:ℝ}(hab:a ≤ b)(z:Plane):
    (⨆p:intervalEndpoints a b,ENNReal.ofReal (physicalIntervalAmplitude φ h z p.1.1 p.1.2))  ≤ 
      ENNReal.ofReal ((B/(2*Real.pi))*(b-a)^(1/2:ℝ)) :=by
  apply iSup_le
  intro p
  apply ENNReal.ofReal_le_ofReal
  have H:=frequencyIntegral_L2 (physicalPhaseDensity_memLp φ h hφ hh hLp z) (div_nonneg hB (by positivity [Real.pi_pos]))
    (physicalPhaseDensity_energy φ h hB hEn z) p.2.2.1
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr p.2.2.1) (by linarith [p.2.1,p.2.2.2]) (by norm_num))
    (div_nonneg hB (by positivity [Real.pi_pos])))

theorem actualIntervalSup_ge (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){B:ℝ}(hB:0 ≤ B)(hEn:(∫ξ,‖h ξ‖^2) ≤ B^2)
    {a b c d:ℝ}(hab:a ≤ b)(hac:a ≤ c)(hcd:c ≤ d)(hdb:d ≤ b)(z:Plane):
    physicalIntervalAmplitude φ h z c d ≤ actualIntervalSup φ h a b z :=by
  let S:=⨆p:intervalEndpoints a b,ENNReal.ofReal (physicalIntervalAmplitude φ h z p.1.1 p.1.2)
  have hS:S≠∞:=ne_of_lt ((actualIntervalSup_finite_bound φ h hφ hh hLp hB hEn hab z).trans_lt ENNReal.ofReal_lt_top)
  have H:ENNReal.ofReal (physicalIntervalAmplitude φ h z c d) ≤ S:=le_iSup (fun p:intervalEndpoints a b=>
    ENNReal.ofReal (physicalIntervalAmplitude φ h z p.1.1 p.1.2)) ⟨(c,d),hac,hcd,hdb⟩
  have HH:=ENNReal.toReal_mono hS H
  rw [ENNReal.toReal_ofReal (show 0≤physicalIntervalAmplitude φ h z c d from norm_nonneg _)] at HH
  exact HH

end R532.CFJLZSelection
