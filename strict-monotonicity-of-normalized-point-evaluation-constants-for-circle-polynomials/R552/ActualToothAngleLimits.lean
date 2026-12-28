module
public import R552.ActualBoundaryRootRatio
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothBoundaryAngle_continuousOn {n : ℕ} (p : StrictExponent) :
    ContinuousOn (toothBoundaryAngle n p) {t | toothGap n p t} := by
  intro t ht
  unfold toothBoundaryAngle
  have hE : ContinuousAt (fun u : ℝ => periodicExp (u:ℂ)) t := (angularExp_hasDerivAt t).continuousAt
  have hb := (actual_toothBoundaryValue_continuous (n:=n) p (periodicExp t)
    (mem_sphere_zero_iff_norm.mpr (periodicExp_real_unit t))).comp (f:=fun u : ℝ => periodicExp (u:ℂ)) (hE.continuousWithinAt (s:={t | toothGap n p t}))
    (by intro u hu; exact mem_sphere_zero_iff_norm.mpr (periodicExp_real_unit u))
  exact (Complex.continuousAt_arg (Or.inl (actual_toothGap_boundary_re_pos p ht))).comp_continuousWithinAt (f:=fun t : ℝ => toothBoundaryValue n p (periodicExp t)) hb

theorem actual_toothBoundaryAngle_right {n : ℕ} (hn : 0<n) (p : StrictExponent) {u : ℝ}
    (hs : periodicExp (u:ℂ)=1 ∨ periodicExp (u:ℂ)∈(extremalPolynomial n p).roots) :
    Tendsto (toothBoundaryAngle n p) (𝓝[>] u) (𝓝 (-Real.pi/2)) := by
  let d := toothBoundaryDerivative n p (periodicExp u)
  have hd : 0<d := actual_tooth_root_radial_derivative_pos p hs
  have h := (actual_toothBoundaryRoot_slope_limit hn p hs).mono_left
    (nhdsWithin_mono _ (show Ioi u ⊆ {u}ᶜ from fun t ht => ne_of_gt ht))
  have hslt : -Complex.I*(d:ℂ)∈Complex.slitPlane := Or.inr (by
    simp [Complex.mul_im,hd.ne'])
  have H := (Complex.continuousAt_arg hslt).tendsto.comp h
  have he : (-Complex.I*(d:ℂ)).arg = -Real.pi/2 := by
    rw [Complex.arg_mul_ofReal _ hd,Complex.arg_neg_I]; ring
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0<t-u := sub_pos.mpr ht
  change (toothBoundaryValue n p (periodicExp t)/((t:ℂ)-(u:ℂ))).arg=_
  rw [←Complex.ofReal_sub,Complex.arg_div_ofReal _ hpos]
  rfl

theorem actual_toothBoundaryAngle_left {n : ℕ} (hn : 0<n) (p : StrictExponent) {u : ℝ}
    (hs : periodicExp (u:ℂ)=1 ∨ periodicExp (u:ℂ)∈(extremalPolynomial n p).roots) :
    Tendsto (toothBoundaryAngle n p) (𝓝[<] u) (𝓝 (Real.pi/2)) := by
  let d := toothBoundaryDerivative n p (periodicExp u)
  have hd : 0<d := actual_tooth_root_radial_derivative_pos p hs
  have h := ((actual_toothBoundaryRoot_slope_limit hn p hs).mono_left
    (nhdsWithin_mono _ (show Iio u ⊆ {u}ᶜ from fun t ht => ne_of_lt ht))).neg
  have h' : Tendsto (fun t : ℝ => toothBoundaryValue n p (periodicExp t)/((u:ℂ)-(t:ℂ))) (𝓝[<] u)
      (𝓝 (Complex.I*(d:ℂ))) := by
    simp only [neg_mul,neg_neg] at h
    apply h.congr'
    filter_upwards with t
    rw [←neg_sub,div_neg,neg_neg]
  have hslt : Complex.I*(d:ℂ)∈Complex.slitPlane := Or.inr (by
    simp [Complex.mul_im,hd.ne'])
  have H := (Complex.continuousAt_arg hslt).tendsto.comp h'
  rw [Complex.arg_mul_ofReal _ hd,Complex.arg_I] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0<u-t := sub_pos.mpr ht
  change (toothBoundaryValue n p (periodicExp t)/((u:ℂ)-(t:ℂ))).arg=_
  rw [←Complex.ofReal_sub,Complex.arg_div_ofReal _ hpos]
  rfl
end R552
