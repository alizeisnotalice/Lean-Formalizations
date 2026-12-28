module
public import R552.ActualCosineRecurrence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Real
open scoped ENNReal Interval BigOperators

def cosineLogSlope (p : ℝ) := -cosineEntropy p/cosineCircleMean p

theorem cosineEntropy_nonpos {p : ℝ} (hp : 0<p) : cosineEntropy p≤0 := by
  unfold cosineEntropy powerEntropy
  apply div_nonpos_of_nonpos_of_nonneg _ pi_pos.le
  rw [intervalIntegral.integral_of_le (show -(π/2)≤π/2 by linarith [pi_pos])]
  apply integral_nonpos
  intro t
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) (Real.log_nonpos (abs_nonneg _) (abs_cos_le_one _))

theorem cosineLogSlope_nonneg {p : ℝ} (hp : 0<p) : 0≤cosineLogSlope p :=
  div_nonneg (neg_nonneg.mpr (cosineEntropy_nonpos hp)) (cosineCircleMean_pos hp).le

theorem cosineEntropy_recurrence {p : ℝ} (hp : 0<p) :
    cosineEntropy (p+2)=cosineCircleMean p/(p+2)^2+((p+1)/(p+2))*cosineEntropy p := by
  have h1 : HasDerivAt (fun q => cosineCircleMean (q+2)) (cosineEntropy (p+2)) p := by
    have H := (cosineCircleMean_hasDerivAt (p:=p+2) (by linarith)).comp p ((hasDerivAt_id p).add_const 2)
    convert H using 1 <;> simp [Function.comp_def]
  have hrat : HasDerivAt (fun q : ℝ => (q+1)/(q+2)) (1/(p+2)^2) p := by
    have hq : (p+2:ℝ)≠0 := by linarith
    have hA : HasDerivAt (fun q : ℝ=>q+1) 1 p := (hasDerivAt_id p).add_const 1
    have hB : HasDerivAt (fun q : ℝ=>q+2) 1 p := (hasDerivAt_id p).add_const 2
    have H := hA.div hB hq
    convert H using 1 <;> simp <;> field_simp [hq] <;> ring
  have h2 := hrat.mul (cosineCircleMean_hasDerivAt hp)
  have he : (fun q => cosineCircleMean (q+2))=ᶠ[𝓝 p]
      (fun q => (q+1)/(q+2)*cosineCircleMean q) := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact cosineCircleMean_recurrence hq
  have h := h1.unique (h2.congr_of_eventuallyEq he)
  simpa [div_eq_mul_inv,mul_comm] using h

theorem cosineLogSlope_recurrence {p : ℝ} (hp : 0<p) :
    cosineLogSlope p-cosineLogSlope (p+2)=1/(p+1)-1/(p+2) := by
  unfold cosineLogSlope
  rw [cosineEntropy_recurrence hp,cosineCircleMean_recurrence hp]
  field_simp [show p+1≠0 by linarith,show p+2≠0 by linarith,(cosineCircleMean_pos hp).ne']
  ring

theorem entropy_upper_point {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    -powerEntropy x p≤(x^(p-2)-x^p)/2 := by
  by_cases hz : x=0
  · simp [hz,powerEntropy,show p-2≠0 by linarith,show p≠0 by linarith]
  have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm hz)
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp (-2:ℝ))
  rw [Real.log_rpow hxp] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx p)
  unfold powerEntropy
  have he : x^p*x^(-2:ℝ)=x^(p-2) := by rw [←Real.rpow_add hxp]; ring_nf
  rw [mul_sub,he,mul_one] at hm
  nlinarith

theorem cosineLogSlope_small {p : ℝ} (hp : 2<p) : cosineLogSlope p≤1/(2*(p-1)) := by
  have hmp : 0<cosineCircleMean p := cosineCircleMean_pos (by linarith)
  have hmean : -cosineEntropy p≤(cosineCircleMean (p-2)-cosineCircleMean p)/2 := by
    unfold cosineEntropy cosineCircleMean
    have hcont (q : ℝ) (hq : 0<q) : Continuous (fun t => |cos t|^q) :=
      continuous_cos.abs.rpow_const (fun _ => Or.inr hq.le)
    have hE : Continuous (fun t : ℝ => powerEntropy |cos t| p) :=
      powerEntropy_joint_continuous.comp (continuous_cos.nnnorm.prodMk (continuous_const : Continuous (fun _ : ℝ => (⟨p,by linarith⟩ : PositiveExponent))))
    have hlow := intervalIntegral.integral_mono_on (μ:=volume) (a:=-(π/2)) (b:=π/2) (by linarith [pi_pos])
      (hE.neg.intervalIntegrable (-(π/2)) (π/2))
      ((((hcont (p-2) (by linarith)).sub (hcont p (by linarith))).div_const 2).intervalIntegrable (-(π/2)) (π/2))
      (fun t _ => entropy_upper_point hp (abs_nonneg (cos t)))
    change (∫ t in -(π/2)..π/2, -powerEntropy |cos t| p) ≤ (∫ t in -(π/2)..π/2, (|cos t|^(p-2)-|cos t|^p)/2) at hlow
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_div,
      intervalIntegral.integral_sub ((hcont _ (by linarith)).intervalIntegrable _ _)
        ((hcont p (by linarith)).intervalIntegrable _ _)] at hlow
    have h := div_le_div_of_nonneg_right hlow pi_pos.le
    convert h using 1 <;> ring
  have hr := cosineCircleMean_recurrence (p:=p-2) (by linarith)
  rw [show p-2+2=p by ring,show p-2+1=p-1 by ring] at hr
  have he : cosineCircleMean (p-2)=p/(p-1)*cosineCircleMean p := by
    field_simp [show p-1≠0 by linarith,show p≠0 by linarith] at hr ⊢
    nlinarith
  rw [he] at hmean
  unfold cosineLogSlope
  apply (div_le_iff₀ hmp).mpr
  have h' : (p/(p-1)*cosineCircleMean p-cosineCircleMean p)/2=
      (1/(2*(p-1)))*cosineCircleMean p := by field_simp [show p-1≠0 by linarith]; ring
  rwa [h'] at hmean

def exactSlopeIntegral (p : ℝ) : ℝ := ∫ x in (0:ℝ)..1,x^p/(1+x)

theorem exactSlopeIntegral_recurrence {p : ℝ} (hp : 0<p) :
    exactSlopeIntegral p-exactSlopeIntegral (p+2)=1/(p+1)-1/(p+2) := by
  let f (q x : ℝ) := x^q/(1+x)
  have hint (q : ℝ) (hq : 0<q) : IntervalIntegrable (f q) volume 0 1 :=
    ((Real.continuous_rpow_const hq.le).continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx; change (1+x:ℝ)≠0; linarith [hx.1])).intervalIntegrable
  unfold exactSlopeIntegral
  rw [←intervalIntegral.integral_sub (hint p hp) (hint (p+2) (by linarith))]
  have he : (∫ x in (0:ℝ)..1,x^p/(1+x)-x^(p+2)/(1+x))=
      ∫ x in (0:ℝ)..1,x^p-x^(p+1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change x^p/(1+x)-x^(p+2)/(1+x)=x^p-x^(p+1)
    rcases hx.1.eq_or_lt with rfl|hx'
    · simp [Real.zero_rpow hp.ne',Real.zero_rpow (show p+1≠0 by linarith),Real.zero_rpow (show p+2≠0 by linarith)]
    · rw [Real.rpow_add hx' p 2,Real.rpow_add hx' p 1,Real.rpow_two,Real.rpow_one]
      field_simp [show 1+x≠0 by linarith]
      ring
  rw [he,intervalIntegral.integral_sub ((Real.continuous_rpow_const hp.le).intervalIntegrable _ _)
    ((Real.continuous_rpow_const (show 0≤p+1 by linarith)).intervalIntegrable _ _),
    integral_rpow (Or.inl (by linarith : -1<p)),integral_rpow (Or.inl (by linarith : -1<p+1))]
  simp [Real.zero_rpow (show p+1≠0 by linarith),Real.zero_rpow (show p+1+1≠0 by linarith)]
  ring

theorem exactSlopeIntegral_bounds {p : ℝ} (hp : 0<p) :
    0≤exactSlopeIntegral p ∧ exactSlopeIntegral p≤1/(p+1) := by
  unfold exactSlopeIntegral
  have hcont : ContinuousOn (fun x : ℝ => x^p/(1+x)) (uIcc 0 1) :=
    (Real.continuous_rpow_const hp.le).continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx; change (1+x:ℝ)≠0; linarith [hx.1])
  constructor
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    exact div_nonneg (Real.rpow_nonneg hx.1 _) (by linarith [hx.1])
  · have h := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable (μ:=volume))
      ((Real.continuous_rpow_const hp.le).intervalIntegrable 0 1)
      (fun x hx => div_le_self (Real.rpow_nonneg hx.1 _) (by linarith [hx.1]))
    exact h.trans_eq (by rw [integral_rpow (Or.inl (by linarith : -1<p))]; simp [Real.zero_rpow (show p+1≠0 by linarith)])

end R552
