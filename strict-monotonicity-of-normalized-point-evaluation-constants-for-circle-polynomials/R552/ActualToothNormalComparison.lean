module
public import R552.ActualToothQVertical
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_tooth_normal_comparison {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (j : Fin (n+1)) (hj : 2*j.val≤n) {s t : ℝ}
    (hs : s∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ))
    (ht : t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ))
    (hθ : toothBoundaryAngle n p s= -toothBoundaryAngle n p t) (hpos : 0<toothBoundaryAngle n p t) :
    ‖toothBoundaryValue n p (periodicExp t)‖/Real.sin (t/2)≤
      ‖toothBoundaryValue n p (periodicExp s)‖/Real.sin (s/2) := by
  let w := toothBoundaryMap n p t
  let v := toothBoundaryMap n p s
  let c := toothCenter p j.val
  let T := toothPeriod n p
  let θ := toothBoundaryAngle n p t
  have hgt := actual_toothGap_between_nodes p j ht
  have hgs := actual_toothGap_between_nodes p j hs
  have hθT := actual_toothBoundaryAngle_range p hgt
  have hθS := actual_toothBoundaryAngle_range p hgs
  have hR : w.re=c+θ := by
    rw [show w=toothBoundaryMap n p t from rfl,actualToothBoundaryMap_re p hgt,actual_rootsBefore_gap_rank p j ht]
  have hL : v.re=c-θ := by
    rw [show v=toothBoundaryMap n p s from rfl,actualToothBoundaryMap_re p hgs,actual_rootsBefore_gap_rank p j hs,hθ]
    ring
  have hY : v.im=w.im := by
    rw [show v=toothBoundaryMap n p s from rfl,show w=toothBoundaryMap n p t from rfl,actualToothBoundaryMap_im p hgt,
      actualToothBoundaryMap_im p hgs,hθ,Real.cos_neg]
  have hwArc : w∈toothArc c := by
    change |w.re-c|<Real.pi/2 ∧ w.im=Real.log (Real.cos (w.re-c))
    rw [hR,add_sub_cancel_left]
    exact ⟨hθT,actualToothBoundaryMap_im p hgt⟩
  have hvArc : v∈toothArc c := by
    change |v.re-c|<Real.pi/2 ∧ v.im=Real.log (Real.cos (v.re-c))
    rw [hL,show c-θ-c= -θ by ring,abs_neg,Real.cos_neg,hY]
    exact ⟨hθT,actualToothBoundaryMap_im p hgt⟩
  have hT : Real.pi/2<T := by
    have hp := p.2
    unfold T toothPeriod toothSlope
    nlinarith [Real.pi_pos,mul_nonneg (show 0≤(n:ℝ)*p by positivity) Real.pi_pos.le]
  have hRdom (h : ℝ) (hh : 0<h) :
      w+(h:ℂ)*Complex.I∈toothComparisonDomain n p j := by
    have hRef : toothReflection c (w+(h:ℂ)*Complex.I)=v+(h:ℂ)*Complex.I := by
      apply Complex.ext
      · rw [toothReflection_re]
        simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
          mul_zero,zero_mul,sub_zero,add_zero,hR,hL]
        ring
      · rw [toothReflection_im]
        simp [Complex.add_im,Complex.mul_im,hY]
    refine ⟨⟨actual_tooth_arc_upward_enters p j hwArc hh,?_⟩,?_⟩
    · change toothReflection c (w+(h:ℂ)*Complex.I)∈actualToothDomain n p
      rw [hRef]
      exact actual_tooth_arc_upward_enters p j hvArc hh
    · change c<(w+(h:ℂ)*Complex.I).re ∧ (w+(h:ℂ)*Complex.I).re<c+T
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,sub_zero,add_zero,hR]
      constructor <;> linarith [(abs_lt.mp hθT).2]
  have hEv : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      toothQ n hn p (w+(h:ℂ)*Complex.I)/h≤toothQ n hn p (v+(h:ℂ)*Complex.I)/h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have H := actual_tooth_reflection_comparison hn p j hj (hRdom h hh)
    have he : toothReflection c (w+(h:ℂ)*Complex.I)=v+(h:ℂ)*Complex.I := by
      apply Complex.ext
      · rw [toothReflection_re]
        simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
          mul_zero,zero_mul,sub_zero,add_zero,hR,hL]
        ring
      · rw [toothReflection_im]
        simp [Complex.add_im,Complex.mul_im,hY]
    change toothQ n hn p (w+(h:ℂ)*Complex.I)≤toothQ n hn p (toothReflection c (w+(h:ℂ)*Complex.I)) at H
    rw [he] at H
    exact div_le_div_of_nonneg_right H (le_of_lt hh)
  have H := le_of_tendsto_of_tendsto (actual_toothQ_vertical_slope hn p hgt) (actual_toothQ_vertical_slope hn p hgs) hEv
  let A := toothBoundaryValue n p (periodicExp t)
  let B := toothBoundaryValue n p (periodicExp s)
  have hA0 : A≠0 := by intro h; have H := actual_toothGap_boundary_re_pos p hgt; change 0<A.re at H; rw [h,Complex.zero_re] at H; linarith
  have hB0 : B≠0 := by intro h; have H := actual_toothGap_boundary_re_pos p hgs; change 0<B.re at H; rw [h,Complex.zero_re] at H; linarith
  have hθc : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo (by
    have H := abs_lt.mp hθT
    constructor <;> linarith)
  have hA : A.re=‖A‖*Real.cos θ := by
    change A.re=‖A‖*Real.cos A.arg
    rw [Complex.cos_arg hA0]
    field_simp [norm_ne_zero_iff.mpr hA0]
  have hB : B.re=‖B‖*Real.cos θ := by
    have he : B.arg= -θ := hθ
    rw [←Real.cos_neg θ,←he,Complex.cos_arg hB0]
    field_simp [norm_ne_zero_iff.mpr hB0]
  change A.re/(2*Real.sin (t/2))≤B.re/(2*Real.sin (s/2)) at H
  rw [hA,hB] at H
  have h1 : (Real.cos θ/2) * (‖A‖/Real.sin (t/2))≤(Real.cos θ/2) * (‖B‖/Real.sin (s/2)) := by
    convert H using 1 <;> ring
  by_contra! h
  nlinarith [mul_pos (half_pos hθc) (sub_pos.mpr h)]
end R552
