module
public import R552.ActualToothGapRank
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothSlope (n : ℕ) (p : StrictExponent) : ℝ := 1+(n:ℝ)*p/2

theorem toothSlope_pos (n : ℕ) (p : StrictExponent) : 0<toothSlope n p := by
  unfold toothSlope
  have hp : 0<(p:ℝ) := by linarith [p.2]
  positivity

theorem actualToothMap_real_drift {n : ℕ} (p : StrictExponent) (z : ℂ) :
    |(actualToothMap n p z).re-toothSlope n p*z.re|≤(3+(n:ℝ)*p)*Real.pi := by
  let S := (extremalPolynomial n p).roots.toFinset
  have hcard : S.card=n := by
    rw [show S=(extremalPolynomial n p).roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
    exact actual_extremal_roots_card n p
  let A := (1-periodicExp z/1).arg
  let B := ∑ s∈S,(1-periodicExp z/s).arg
  let C := (diskToothHerglotz n p (periodicExp z)).arg
  have hA : |A|≤Real.pi := Complex.abs_arg_le_pi _
  have hC : |C|≤Real.pi := Complex.abs_arg_le_pi _
  have hB : |B|≤(n:ℝ)*Real.pi := by
    calc
      _ ≤ ∑ s∈S, |(1-periodicExp z/s).arg| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s∈S,Real.pi := Finset.sum_le_sum (fun _ _ => Complex.abs_arg_le_pi _)
      _ = _ := by simp [hcard,nsmul_eq_mul]
  have hp : 0≤(p:ℝ) := by linarith [p.2]
  have he : (actualToothMap n p z).re-toothSlope n p*z.re=-(2*A+(p:ℝ)*B-C) := by
    unfold actualToothMap periodicToothPrimitive periodicRootLog toothSlope
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.log_im,Complex.im_sum,zero_mul,mul_zero,zero_add,add_zero,sub_zero,
      mul_one,one_mul]
    norm_num [A,B,C,S]
    simp only [Complex.log_im]
  rw [he,abs_neg]
  calc
    _ ≤ |2*A+(p:ℝ)*B|+|C| := abs_sub _ _
    _ ≤ (|2*A|+|(p:ℝ)*B|)+|C| := add_le_add_left (abs_add_le _ _) _
    _ ≤ (3+(n:ℝ)*p)*Real.pi := by
      rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      nlinarith [mul_le_mul_of_nonneg_left hB hp]

theorem actual_toothHeight_continuousAt_zero {n : ℕ} (p : StrictExponent) : ContinuousAt (toothHeightRatio n p) 0 := by
  have hH : ContinuousAt (diskToothHerglotz n p) 0 :=
    (diskToothHerglotz_analytic n p 0 (by simp [Metric.mem_sphere])).continuousAt
  have hH0 : diskToothHerglotz n p 0≠0 := by
    intro h
    have hg := diskToothG_positive_im (n:=n) p (w:=0) (by norm_num)
    simp [diskToothG,h] at hg
  have hM := inv_pos.mpr (circleEvaluation_positive (n:=n) (by linarith [p.2]))
  have hn : Continuous (fun w : ℂ => ‖1-w‖^2*‖(extremalPolynomial n p).eval w‖^(p:ℝ)) :=
    ((continuous_const.sub continuous_id).norm.pow 2).mul
      ((extremalPolynomial n p).continuous.norm.rpow_const (fun _ => Or.inr (by linarith [p.2])))
  unfold toothHeightRatio
  exact hn.continuousAt.div (hH.norm.const_mul (2*circleMinimum n p))
    (mul_ne_zero (mul_ne_zero (by norm_num) hM.ne') (norm_ne_zero_iff.mpr hH0))

theorem actual_toothHeight_upper_control {n : ℕ} (p : StrictExponent) :
    ∃ Y K : ℝ, ∀ z : ℂ, Y<z.im → 0<z.im ∧
      |(actualToothMap n p z).im-toothSlope n p*z.im|≤K := by
  have h0 := actual_toothHeightRatio_pos (n:=n) p (w:=0) (by norm_num)
  have hc := (Real.continuousAt_log h0.ne').comp (f:=toothHeightRatio n p) (actual_toothHeight_continuousAt_zero p)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hc 1 (by norm_num)
  refine ⟨max 1 (-Real.log δ),|Real.log (toothHeightRatio n p 0)|+1,?_⟩
  intro z hz
  have hY : 0<z.im := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hz)
  refine ⟨hY,?_⟩
  have hW : ‖periodicExp z‖<δ := by
    unfold periodicExp
    rw [Complex.norm_exp,Complex.mul_re]
    simp only [Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub]
    rw [←Real.exp_log hδ,Real.exp_lt_exp]
    linarith [(le_max_right (1:ℝ) (-Real.log δ)).trans_lt hz]
  have hB := hc (by simpa [dist_zero_right] using hW)
  rw [actualToothMap_im' p hY,toothSlope,add_sub_cancel_left]
  let x := Real.log (toothHeightRatio n p (periodicExp z))
  let y := Real.log (toothHeightRatio n p 0)
  have hxy : |x-y|<1 := by
    rw [Real.dist_eq] at hB
    exact hB
  change |x|≤|y|+1
  calc
    _ = |(x-y)+y| := by ring_nf
    _ ≤ |x-y|+|y| := abs_add_le _ _
    _ ≤ _ := by linarith
end R552
