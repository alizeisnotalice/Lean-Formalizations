module
public import R552.ActualRadialFactorDerivative
public import R552.ActualCircleChordIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

lemma realRpow_measurable (p:ℝ):Measurable (fun s:ℝ=>s^p):=
  measurable_of_continuousOn_compl_singleton 0 (fun x hx=>(Real.continuousAt_rpow_const x p (Or.inl hx)).continuousWithinAt)

theorem radialFactor_bound_uniform {p : ℝ} (hp : 0<p) {z : ℂ} (hz : ‖z‖=1)
    (hz1 : z≠1) {t : ℝ} (ht : t∈Icc (1/2:ℝ) (3/2)) :
    |radialFactorDeriv p z t|≤
      if p<1 then p*(1/2:ℝ)^(p-1)*‖1-z‖^(p-1) else p*3^(p-1) := by
  have htp : 0<t := by linarith [ht.1]
  apply (radialFactor_deriv_abs_bound hp hz hz1 htp).trans
  by_cases h : p<1
  · rw [if_pos h]
    have hpos : 0<‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
    have hsq : ((1/2)*‖1-z‖)^2≤‖1-(t:ℂ)*z‖^2 := by
      rw [radialFactor_sq hz]
      nlinarith [sq_nonneg (1-t),mul_nonneg (show 0≤t-1/4 by linarith [ht.1]) (sq_nonneg ‖1-z‖)]
    have hle : (1/2)*‖1-z‖≤‖1-(t:ℂ)*z‖ := by
      by_contra! hlt
      have hh := mul_self_lt_mul_self (norm_nonneg _) hlt
      nlinarith
    rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)) hp.le
  · rw [if_neg h]
    have hle : ‖1-(t:ℂ)*z‖≤3 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htp]
      linarith [ht.2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)) hp.le

/-- Actual boundary-power objective when the monic linear factor at a unit root is moved radially. -/
def boundaryRootObjective (p : ℝ) (b : ℂ) (Q : Polynomial ℂ) (t : ℝ) : ℝ :=
  ∫ x : CirclePoint,‖1-(t:ℂ)*conj b*(AddCircle.toCircle x:ℂ)‖^p*
    ‖Q.eval (AddCircle.toCircle x:ℂ)‖^p ∂circleProbability

theorem boundaryRootObjective_deriv {p : ℝ} (hp : 0<p) {b : ℂ} (hb : ‖b‖=1)
    (Q : Polynomial ℂ) :
    HasDerivAt (boundaryRootObjective p b Q) ((p/2)*boundaryRootObjective p b Q 1) 1 := by
  let z (x : CirclePoint) := conj b*(AddCircle.toCircle x:ℂ)
  let W (x : CirclePoint) := ‖Q.eval (AddCircle.toCircle x:ℂ)‖^p
  let F (t : ℝ) (x : CirclePoint) := ‖1-(t:ℂ)*z x‖^p*W x
  let D (t : ℝ) (x : CirclePoint) := radialFactorDeriv p (z x) t*W x
  have hZ : Continuous z := continuous_const.mul (continuous_induced_dom.comp AddCircle.continuous_toCircle)
  have hW : Continuous W := (Q.continuous.comp (continuous_induced_dom.comp AddCircle.continuous_toCircle)).norm.rpow_const
    (fun _ => Or.inr hp.le)
  have hW0 (x : CirclePoint) : 0≤W x := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hW.continuousOn
  have hC' : ∀ x : CirclePoint,W x≤max 0 C := fun x => (hC ⟨x,mem_univ _,rfl⟩).trans (le_max_right _ _)
  let c := max 0 C
  let T : Set ℝ := Icc (1/2) (3/2)
  let M (x : CirclePoint) := c*(if p<1 then p*(1/2:ℝ)^(p-1)*‖1-z x‖^(p-1) else p*3^(p-1))
  have hM : Integrable M circleProbability := by
    by_cases h : p<1
    · simp only [M,if_pos h]
      have hi := rotated_chord_integrable (q:=p-1) (by linarith) hb
      exact (hi.const_mul _).const_mul _
    · simp only [M,if_neg h]
      exact integrable_const _
  have hunit (x : CirclePoint) : ‖z x‖=1 := by simp [z,norm_mul,hb,Complex.norm_conj,Circle.norm_coe]
  have hAE : ∀ᵐ x ∂circleProbability,z x≠1 := actual_circle_single_point_ae hb
  have hF (t : ℝ) : Continuous (F t) :=
    (((continuous_const.sub (continuous_const.mul hZ)).norm).rpow_const (fun _ => Or.inr hp.le)).mul hW
  have hD (t : ℝ) : Measurable (D t) := by
    unfold D radialFactorDeriv
    exact ((measurable_const.mul (measurable_const.sub (Complex.measurable_re.comp hZ.measurable))).mul
      ((realRpow_measurable (p-2)).comp ((continuous_const.sub (continuous_const.mul hZ)).norm.measurable))).mul hW.measurable
  have hbound : ∀ᵐ x ∂circleProbability,∀ t∈T,‖D t x‖≤M x := by
    filter_upwards [hAE] with x hx t ht
    change |radialFactorDeriv p (z x) t*W x|≤M x
    rw [abs_mul,abs_of_nonneg (hW0 x)]
    have h1 := radialFactor_bound_uniform hp (hunit x) hx ht
    have hn : 0≤(if p<1 then p*(1/2:ℝ)^(p-1)*‖1-z x‖^(p-1) else p*3^(p-1)) := by
      split <;> positivity
    exact (mul_le_mul h1 (hC' x) (hW0 x) hn).trans_eq (by simp [M,c,mul_comm])
  have hder : ∀ᵐ x ∂circleProbability,∀ t∈T,HasDerivAt (fun t => F t x) (D t x) t := by
    filter_upwards [hAE] with x hx t ht
    exact (radialFactor_hasDerivAt (p:=p) (hunit x) hx (by linarith [ht.1])).mul_const _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability)
    (F:=F) (F':=D) (bound:=M) (Icc_mem_nhds (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<3/2))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hD 1).aestronglyMeasurable) hbound hM hder).2
  have he (t : ℝ) : (∫ x,F t x ∂circleProbability)=boundaryRootObjective p b Q t := by
    unfold boundaryRootObjective F z W
    simp only [mul_assoc]
  have hd1 : (∫ x,D 1 x ∂circleProbability)=(p/2)*(∫ x,F 1 x ∂circleProbability) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hAE] with x hx
    unfold D F
    rw [radialFactor_deriv_one (hunit x) hx]
    simp [mul_assoc]
  simpa only [he,hd1] using hd

end R552
