module
public import R552.ActualCosineLogSlope
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Real
open scoped ENNReal Interval BigOperators

theorem cosineLogSlope_eq_integral {p : ℝ} (hp : 0<p) :
    cosineLogSlope p=exactSlopeIntegral p := by
  have hstep (k : ℕ) :
      cosineLogSlope (p+2*(k:ℝ))-exactSlopeIntegral (p+2*(k:ℝ)) =
      cosineLogSlope p-exactSlopeIntegral p := by
    induction k with
    | zero => simp
    | succ k ih => 
      rw [Nat.cast_succ,show p+2*((k:ℝ)+1)=(p+2*(k:ℝ))+2 by ring]
      have h1 := cosineLogSlope_recurrence (p:=p+2*(k:ℝ)) (by positivity)
      have h2 := exactSlopeIntegral_recurrence (p:=p+2*(k:ℝ)) (by positivity)
      linarith
  by_contra! hne
  let D := |cosineLogSlope p-exactSlopeIntegral p|
  have hD : 0<D := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/D+2)
  let q := p+2*(k:ℝ)
  have hDinv : 0<1/D := by positivity
  have hDinveq : 2/D=2*(1/D) := by ring
  have hq : 2<q := by dsimp [q]; linarith
  have hq1 : 1/D<q-1 := by dsimp [q]; linarith
  have hq2 : 2/D<q+1 := by dsimp [q]; linarith
  have h1 : cosineLogSlope q<D/2 := (cosineLogSlope_small hq).trans_lt (by
    rw [div_lt_iff₀ (by nlinarith : 0<2*(q-1))]
    have h := (div_lt_iff₀ hD).mp hq1
    nlinarith)
  have h2 : exactSlopeIntegral q<D/2 := ((exactSlopeIntegral_bounds (show 0<q by linarith)).2).trans_lt (by
    rw [div_lt_iff₀ (by linarith : 0<q+1)]
    have h := (div_lt_iff₀ hD).mp hq2
    nlinarith)
  have hd : D=|cosineLogSlope q-exactSlopeIntegral q| := by dsimp [D,q]; rw [hstep]
  have hh := (abs_sub (cosineLogSlope q) (exactSlopeIntegral q))
  rw [abs_of_nonneg (cosineLogSlope_nonneg (by linarith : 0<q)),
    abs_of_nonneg (exactSlopeIntegral_bounds (by linarith : 0<q)).1] at hh
  linarith

theorem exactSlopeIntegral_strict_upper {p : ℝ} (hp : 1≤p) :
    exactSlopeIntegral p<1/(2*p+1) := by
  let f (x : ℝ) := (1/2)*x^(p-1/2)-x^p/(1+x)
  have hcont : ContinuousOn f (Icc 0 1) := by
    exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤p-1/2))).continuousOn).sub
      ((Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn.div
        (continuous_const.add continuous_id).continuousOn (fun x hx => by linarith [hx.1]))
  have hpoint (x : ℝ) (hx : x∈Icc 0 1) : 0≤f x := by
    by_cases h0 : x=0
    · subst x
      unfold f
      rw [Real.zero_rpow (show p-1/2≠0 by linarith),Real.zero_rpow (show p≠0 by linarith)]
      norm_num
    · have hxp : 0<x := lt_of_le_of_ne hx.1 (Ne.symm h0)
      have hs : 2*Real.sqrt x≤1+x := by nlinarith [sq_nonneg (Real.sqrt x-1),Real.sq_sqrt hx.1]
      have he : x^p=x^(p-1/2)*Real.sqrt x := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add hxp]; ring_nf
      unfold f
      rw [he]
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by linarith [hx.1] : 0<1+x)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hx.1 (p-1/2))]
  have hp' : 0<f (1/4) := by
    have hpow : (1/4:ℝ)^p=(1/4:ℝ)^(p-1/2)*(1/2) := by
      have hs : Real.sqrt (1/4:ℝ)=1/2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤1/4 by norm_num),Real.sqrt_nonneg (1/4:ℝ)]
      rw [←hs,Real.sqrt_eq_rpow,←Real.rpow_add (by norm_num : (0:ℝ)<1/4)]
      ring_nf
    unfold f
    rw [hpow]
    norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/4) (p-1/2)]
  have hi := intervalIntegral.integral_pos (by norm_num : (0:ℝ)<1) hcont (fun x hx => hpoint x ⟨hx.1.le,hx.2⟩)
    ⟨1/4,by norm_num [mem_Ioo],hp'⟩
  unfold f at hi
  have h1 : IntervalIntegrable (fun x : ℝ => (1/2)*x^(p-1/2)) volume 0 1 :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤p-1/2))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x^p/(1+x)) volume 0 1 :=
    ((Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx; change (1+x:ℝ)≠0; linarith [hx.1])).intervalIntegrable
  rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1<p-1/2))] at hi
  simp only [Real.one_rpow,Real.zero_rpow (show p-1/2+1≠0 by linarith),sub_zero] at hi
  have he : (1/2:ℝ)*(1/(p-1/2+1))=1/(2*p+1) := by
    simp only [one_div]
    rw [←mul_inv_rev]
    congr 1
    ring
  rw [he] at hi
  exact sub_pos.mp hi

theorem degree_one_strict_denominator_deriv {p : ℝ} (hp : 1≤p) :
    0<cosineCircleMean p/2+(1+p/2)*cosineEntropy p := by
  have hM := cosineCircleMean_pos (by linarith : 0<p)
  have hcmp := exactSlopeIntegral_strict_upper hp
  rw [←cosineLogSlope_eq_integral (by linarith : 0<p)] at hcmp
  have hden : 1/(2*p+1)≤1/(p+2) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hh : -cosineEntropy p/cosineCircleMean p<1/(p+2) := hcmp.trans_le hden
  rw [div_lt_iff₀ hM] at hh
  have hright : -cosineEntropy p < cosineCircleMean p/(p+2) := by convert hh using 1; ring
  have h := (lt_div_iff₀ (show 0<p+2 by linarith)).mp hright
  linarith

theorem literal_degree_one_monotonicity :
    StrictAntiOn (normalizedCircleEvaluation 1) (Ici 1) ∧
      ∀ p>1, deriv (normalizedCircleEvaluation 1) p<0 := by
  have he (p : ℝ) (hp : 0<p) : normalizedCircleEvaluation 1 p=normalized 1 cosineCircleMean p := by
    rw [normalizedCircleEvaluation,circleEvaluation_degreeOne hp,linearCircleConstant_eq_inv_mean hp]
    simp [normalized,denominator,div_eq_mul_inv,mul_inv_rev,mul_comm]
  have hd : ∀ p>1,deriv (normalizedCircleEvaluation 1) p<0 := by
    intro p hp
    have hM := cosineCircleMean_hasDerivAt (zero_lt_one.trans hp)
    have hden : 0<denominator 1 cosineCircleMean p := by unfold denominator; exact mul_pos (by linarith) (cosineCircleMean_pos (by linarith))
    have hh := hasDerivAt_normalized (n:=1) hM hden.ne'
    have ht : normalized 1 cosineCircleMean=ᶠ[𝓝 p] normalizedCircleEvaluation 1 := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hp)] with q hq
      exact (he q hq).symm
    rw [(hh.congr_of_eventuallyEq ht.symm).deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hden)
    have h := degree_one_strict_denominator_deriv hp.le
    simp [one_mul,one_div] at *
    linarith
  refine ⟨?_,hd⟩
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · have hh := (circleEvaluation_continuousOn 1).mono (show Ici (1:ℝ)⊆Ioi 0 from fun q hq => zero_lt_one.trans_le hq)
    exact hh.div (by fun_prop) (fun q hq => by have h : 0<q := zero_lt_one.trans_le hq; positivity)
  · rw [interior_Ici]; exact hd

end R552
