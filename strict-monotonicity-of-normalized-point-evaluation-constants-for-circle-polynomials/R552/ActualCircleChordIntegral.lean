module
public import R552.ActualCircleGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate Interval

theorem angular_chord_lower {t : ℝ} (ht : |t|≤Real.pi) :
    (2/Real.pi)*|t|≤‖1-Complex.exp ((t:ℂ)*Complex.I)‖ := by
  rw [norm_sub_rev,mul_comm (t:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  have h := Real.mul_le_sin (x:=|t|/2) (by positivity) (by linarith)
  have hsin : |Real.sin (t/2)|=Real.sin (|t|/2) := by
    by_cases hp : 0≤t
    · rw [abs_of_nonneg hp,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [abs_le.mp ht]))]
    · have hn : t<0 := lt_of_not_ge hp
      rw [abs_of_neg hn,show -t/2=-(t/2) by ring,Real.sin_neg]
      rw [abs_of_nonpos]
      have h' : 0≤Real.sin (-(t/2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_le.mp ht])
      rwa [Real.sin_neg,neg_nonneg] at h'
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),hsin]
  linarith

theorem chord_integrable_negative {q : ℝ} (hq : -1<q) (hq0 : q<0) :
    Integrable (fun t : CirclePoint => ‖1-(AddCircle.toCircle t:ℂ)‖^q) circleProbability := by
  let f (t : CirclePoint) := ‖1-(AddCircle.toCircle t:ℂ)‖^q
  let S : Set ℝ := Ioc (-Real.pi) Real.pi
  have hf : Measurable f := ((continuous_const.sub (continuous_induced_dom.comp AddCircle.continuous_toCircle)).norm.measurable).pow_const _
  have hmp := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hmp
  have hbase : IntervalIntegrable (fun t : ℝ => t^q) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' hq
  have hpos : IntervalIntegrable (fun t : ℝ => |t|^q) volume 0 Real.pi := by
    apply hbase.congr
    intro t ht
    rw [uIoc_of_le Real.pi_nonneg] at ht
    change t^q=|t|^q
    rw [abs_of_pos ht.1]
  have hneg : IntervalIntegrable (fun t : ℝ => |t|^q) volume (-Real.pi) 0 := by
    rw [IntervalIntegrable.iff_comp_neg,neg_neg,neg_zero]
    simpa [Function.comp_def,abs_neg] using hpos.symm
  have hbase' := hneg.trans hpos
  rw [intervalIntegrable_iff,uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)] at hbase'
  have habs : Integrable (fun t : ℝ => |t|^q) (volume.restrict S) := hbase'
  have hdom : Integrable (fun t : ℝ => (2/Real.pi)^q*|t|^q) (volume.restrict S) :=
    habs.const_mul _
  have hint : Integrable (f ∘ ((↑):ℝ→CirclePoint)) (volume.restrict S) := by
    apply hdom.mono' (hf.comp AddCircle.measurable_mk').aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,
      ae_restrict_of_ae (μ:=volume) (Measure.ae_ne volume (0:ℝ))] with t ht hn
    have ht' : |t|≤Real.pi := abs_le.mpr ⟨ht.1.le,ht.2⟩
    have hl := angular_chord_lower ht'
    have hp : 0<(2/Real.pi)*|t| := mul_pos (by positivity) (abs_pos.mpr hn)
    change ‖‖1-(AddCircle.toCircle (t:CirclePoint):ℂ)‖^q‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),circle_toCircle_real]
    rw [←Real.mul_rpow (by positivity : 0≤2/Real.pi) (abs_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos hp hl hq0.le
  have hvol : Integrable f (volume : Measure CirclePoint) :=
    (hmp.integrable_comp hf.aestronglyMeasurable).mp hint
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hvol
  exact (integrable_smul_measure ((ENNReal.ofReal_pos.mpr (by positivity : 0<2*Real.pi)).ne')
    ENNReal.ofReal_ne_top).mp hvol

theorem chord_integrable {q : ℝ} (hq : -1<q) :
    Integrable (fun t : CirclePoint => ‖1-(AddCircle.toCircle t:ℂ)‖^q) circleProbability := by
  by_cases hq0 : q<0
  · exact chord_integrable_negative hq hq0
  · have hc : Continuous (fun t : CirclePoint => ‖1-(AddCircle.toCircle t:ℂ)‖^q) :=
      (continuous_const.sub (continuous_induced_dom.comp AddCircle.continuous_toCircle)).norm.rpow_const
        (fun _ => Or.inr (le_of_not_gt hq0))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem rotated_chord_integrable {q : ℝ} (hq : -1<q) {b : ℂ} (hb : ‖b‖=1) :
    Integrable (fun t : CirclePoint => ‖1-conj b*(AddCircle.toCircle t:ℂ)‖^q) circleProbability := by
  let ζ : Circle := ⟨conj b,by change conj b∈Metric.sphere (0:ℂ) 1; rw [mem_sphere_zero_iff_norm,Complex.norm_conj]; exact hb⟩
  let e := AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)
  let y := e.symm ζ
  have hy : (AddCircle.toCircle y:ℂ)=conj b := by
    rw [←AddCircle.homeomorphCircle_apply (by positivity : (2*Real.pi)≠0)]
    exact congrArg Subtype.val (e.apply_symm_apply ζ)
  letI : Measure.IsAddRightInvariant circleProbability := inferInstanceAs (Measure.IsAddRightInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have h := (measurePreserving_add_right circleProbability y).integrable_comp_of_integrable (chord_integrable hq)
  convert h using 1
  funext t
  simp [Function.comp_def,AddCircle.toCircle_add,Circle.coe_mul,hy,mul_comm]

end R552
