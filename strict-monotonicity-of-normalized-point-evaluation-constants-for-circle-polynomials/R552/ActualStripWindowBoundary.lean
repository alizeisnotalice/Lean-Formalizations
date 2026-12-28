module
public import R552.ActualStripWindowKernel
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem stripWindowPrimitive_re (t : ℝ) (z : ℂ) :
    (stripWindowPrimitive t z).re=
      ((periodicExp z-(Real.exp (-t):ℂ)).arg-(periodicExp z-(Real.exp t:ℂ)).arg)/Real.pi := by
  unfold stripWindowPrimitive stripWindowRaw
  rw [Complex.sub_re,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im]
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.log_im]
  ring

theorem stripWindowPrimitive_re_bounded (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    |(stripWindowPrimitive t z).re|≤1 := by
  have hi := periodicExp_im_pos hz
  have h1 : 0≤(periodicExp z-(Real.exp (-t):ℂ)).arg := Complex.arg_nonneg_iff.mpr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hi.le)
  have h2 : 0≤(periodicExp z-(Real.exp t:ℂ)).arg := Complex.arg_nonneg_iff.mpr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hi.le)
  have H1 := Complex.arg_le_pi (periodicExp z-(Real.exp (-t):ℂ))
  have H2 := Complex.arg_le_pi (periodicExp z-(Real.exp t:ℂ))
  rw [stripWindowPrimitive_re,abs_div,abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [one_mul,abs_le]
  constructor <;> linarith

theorem periodicExp_at_right (y : ℝ) : periodicExp ((Real.pi:ℂ)+(y:ℂ)*Complex.I)= -(Real.exp (-y):ℂ) := by
  unfold periodicExp
  rw [add_mul,Complex.exp_add]
  have he := periodicExp_imaginary y
  unfold periodicExp at he
  rw [he,Complex.exp_pi_mul_I,neg_one_mul]

theorem actual_strip_arg_boundary {z : ℂ} {a : ℝ} (hr : (periodicExp z-(a:ℂ)).im=0)
    (hn : (periodicExp z-(a:ℂ)).re≠0) :
    Tendsto (fun w=> (periodicExp w-(a:ℂ)).arg) (𝓝[comparisonHalfStrip] z)
      (𝓝 ((periodicExp z-(a:ℂ)).arg)) := by
  have hc : Continuous (fun w : ℂ=>periodicExp w-(a:ℂ)) :=
    (continuous_iff_continuousAt.mpr (fun w=>(periodicExp_derivative w).continuousAt)).sub continuous_const
  let s := periodicExp z-(a:ℂ)
  rcases lt_or_gt_of_ne hn with H|H
  · have hf : Tendsto (fun w : ℂ=>periodicExp w-(a:ℂ)) (𝓝[comparisonHalfStrip] z) (𝓝[{w : ℂ | 0≤w.im}] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hc.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have H := periodicExp_im_pos hw
      simpa [Complex.sub_im] using H.le
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero H hr).tendsto.comp hf
  · exact (Complex.continuousAt_arg (Or.inl H)).tendsto.comp hc.continuousAt.continuousWithinAt

theorem stripWindowPrimitive_right_limit (t y : ℝ) :
    Tendsto (fun z=>(stripWindowPrimitive t z).re) (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  let z := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  have he := periodicExp_at_right y
  have hneg (a : ℝ) (ha : 0<a) : (periodicExp z-(a:ℂ)).re<0 := by
    rw [show periodicExp z= -(Real.exp (-y):ℂ) from he]
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
    linarith [Real.exp_pos (-y)]
  have hi (a : ℝ) : (periodicExp z-(a:ℂ)).im=0 := by rw [show periodicExp z= -(Real.exp (-y):ℂ) from he]; simp only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,sub_zero]
  have hA := actual_strip_arg_boundary (hi (Real.exp (-t))) (hneg _ (Real.exp_pos _)).ne
  have hB := actual_strip_arg_boundary (hi (Real.exp t)) (hneg _ (Real.exp_pos _)).ne
  have harg (a : ℝ) (ha : 0<a) : (periodicExp z-(a:ℂ)).arg=Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hneg a ha,hi a⟩
  rw [harg _ (Real.exp_pos _)] at hA hB
  have H := (hA.sub hB).div_const Real.pi
  simp only [sub_self,zero_div] at H
  exact H.congr' (Eventually.of_forall fun z=>(stripWindowPrimitive_re t z).symm)

theorem stripWindowPrimitive_left_limit {t y : ℝ} (ht : 0<t) (hne : |y|≠t) :
    Tendsto (fun z=>(stripWindowPrimitive t z).re) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (if |y|<t then (-1:ℝ) else 0)) := by
  let z := (y:ℂ)*Complex.I
  have he := periodicExp_imaginary y
  have hi (a : ℝ) : (periodicExp z-(a:ℂ)).im=0 := by rw [show periodicExp z=(Real.exp (-y):ℂ) from he]; simp only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,sub_zero]
  have hR (a : ℝ) : (periodicExp z-(Real.exp a:ℂ)).re=Real.exp (-y)-Real.exp a := by
    rw [show periodicExp z=(Real.exp (-y):ℂ) from he]
    simp only [Complex.sub_re,Complex.ofReal_re]
  have h1 : (periodicExp z-(Real.exp (-t):ℂ)).re≠0 := by
    rw [hR]
    intro h
    have H := Real.exp_injective (sub_eq_zero.mp h)
    have hy : y=t := by linarith
    exact hne (by rw [hy,abs_of_pos ht])
  have h2 : (periodicExp z-(Real.exp t:ℂ)).re≠0 := by
    rw [hR]
    intro h
    have H := Real.exp_injective (sub_eq_zero.mp h)
    have hy : y= -t := by linarith
    exact hne (by rw [hy,abs_neg,abs_of_pos ht])
  have hA := actual_strip_arg_boundary (hi (Real.exp (-t))) h1
  have hB := actual_strip_arg_boundary (hi (Real.exp t)) h2
  have H := (hA.sub hB).div_const Real.pi
  have harg0 (a : ℝ) (ha : a< -y) : (periodicExp z-(Real.exp a:ℂ)).arg=0 := Complex.arg_eq_zero_iff.mpr ⟨by rw [hR]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr ha.le),hi _⟩
  have hargπ (a : ℝ) (ha : -y<a) : (periodicExp z-(Real.exp a:ℂ)).arg=Real.pi := Complex.arg_eq_pi_iff.mpr ⟨by rw [hR]; exact sub_neg.mpr (Real.exp_lt_exp.mpr ha),hi _⟩
  have hval : ((periodicExp z-(Real.exp (-t):ℂ)).arg-(periodicExp z-(Real.exp t:ℂ)).arg)/Real.pi=
      if |y|<t then (-1:ℝ) else 0 := by
    by_cases hh : |y|<t
    · rw [if_pos hh,harg0 (-t) (by linarith [(abs_lt.mp hh).2]),hargπ t (by linarith [(abs_lt.mp hh).1])]
      field_simp [Real.pi_ne_zero]
      ring
    · rw [if_neg hh]
      have hh' : t < |y| := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hne)
      rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy] at hh'
        rw [hargπ (-t) (by linarith),hargπ t (by linarith),sub_self,zero_div]
      · rw [abs_of_nonpos hy] at hh'
        rw [harg0 (-t) (by linarith),harg0 t (by linarith),sub_self,zero_div]
  rw [hval] at H
  exact H.congr' (Eventually.of_forall fun z=>(stripWindowPrimitive_re t z).symm)

end R552
