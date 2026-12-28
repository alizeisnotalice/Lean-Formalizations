module
public import R552.ActualToothInverseBoundarySlope
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem stripTan_derivative {z : ℂ} (h : 1+periodicExp (z/2)≠0) :
    HasDerivAt stripTan (periodicExp (z/2)/(1+periodicExp (z/2))^2) z := by
  let v := periodicExp (z/2)
  have hv : HasDerivAt (fun z : ℂ => periodicExp (z/2)) ((Complex.I*v)/2) z := by
    have H := (periodicExp_derivative (z/2)).comp z ((hasDerivAt_id z).div_const (2:ℂ))
    convert H using 1
    · rfl
    dsimp [v]
    ring
  have H := (((hasDerivAt_const z (1:ℂ)).sub hv).div ((hasDerivAt_const z (1:ℂ)).add hv) h).const_mul Complex.I
  convert H using 1
  · rfl
  change v/(1+v)^2=Complex.I*(((0-Complex.I*v/2)*(1+v)-(1-v)*(0+Complex.I*v/2))/(1+v)^2)
  field_simp [show 1+v≠0 from h]
  ring_nf
  simp [Complex.I_sq]

theorem stripTanExp_real_sine {t : ℝ} :
    1-(periodicExp ((t:ℂ)/2))^2= -2*Complex.I*periodicExp ((t:ℂ)/2)*(Real.sin (t/2):ℂ) := by
  let v := periodicExp ((t:ℂ)/2)
  have hz : v≠0 := Complex.exp_ne_zero _
  have h : (Real.sin (t/2):ℂ)= (v⁻¹-v)*Complex.I/2 := by
    rw [Complex.ofReal_sin,Complex.ofReal_div]
    unfold Complex.sin v periodicExp
    rw [neg_mul,Complex.exp_neg]
    norm_num
  change 1-v^2= -2*Complex.I*v*(Real.sin (t/2):ℂ)
  rw [h]
  field_simp [hz]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem actual_stripTanLog_real_derivative {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    HasDerivAt (fun z => Complex.log (stripTan z)) ((1/(2*Real.sin (t/2)):ℝ):ℂ) (t:ℂ) := by
  let v := periodicExp ((t:ℂ)/2)
  have hpos := (stripTan_real_positive ht hT).1
  have hn : 1+v≠0 := by
    intro h
    change 0<(Complex.I*((1-v)/(1+v))).re at hpos
    rw [h,div_zero,mul_zero,Complex.zero_re] at hpos; linarith
  have hn' : 1-v≠0 := by
    intro h
    change 0<(Complex.I*((1-v)/(1+v))).re at hpos
    rw [h,zero_div,mul_zero,Complex.zero_re] at hpos; linarith
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hSin : 0<Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have H := (Complex.hasDerivAt_log (Or.inl hpos)).comp (t:ℂ) (stripTan_derivative hn)
  convert H using 1
  · rfl
  change ((1/(2*Real.sin (t/2)):ℝ):ℂ)=(Complex.I*((1-v)/(1+v)))⁻¹*(v/(1+v)^2)
  have he : 1-v^2= -2*Complex.I*v*(Real.sin (t/2):ℂ) := stripTanExp_real_sine
  have hi : Complex.I≠0 := Complex.I_ne_zero
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hp : Complex.I*(1-v^2)=2*v*(Real.sin (t/2):ℂ) := by
    rw [he]
    calc
      Complex.I*(-2*Complex.I*v*(Real.sin (t/2):ℂ))=
        -2*Complex.I^2*v*(Real.sin (t/2):ℂ) := by ring
      _=_ := by rw [Complex.I_sq]; ring
  field_simp [hn,hn',hi,Complex.ofReal_ne_zero.mpr hSin.ne']
  linear_combination hp

theorem actual_tooth_arc_upward_enters {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) {w : ℂ}
    (hw : w∈toothArc (toothCenter p j.val)) {h : ℝ} (hh : 0<h) :
    w+(h:ℂ)*Complex.I∈actualToothDomain n p := by
  intro i k H
  have hre : (w+(h:ℂ)*Complex.I).re=w.re := by simp [Complex.add_re,Complex.mul_re]
  have him : (w+(h:ℂ)*Complex.I).im=w.im+h := by simp [Complex.add_im,Complex.mul_im]
  by_cases he : i=j ∧ k=0
  · obtain ⟨rfl,rfl⟩ := he
    have H2 := H.2
    rw [hre,him,Int.cast_zero,zero_mul,add_zero,hw.2] at H2
    linarith
  · have hn : i≠j ∨ k≠0 := by by_cases h : i=j; exact Or.inr fun hk => he ⟨h,hk⟩; exact Or.inl h
    have hs := actual_toothCenter_separation p i j k 0 hn
    simp only [Int.cast_zero,zero_mul,add_zero] at hs
    have H1 := H.1
    rw [hre] at H1
    have hA := hw.1
    have hle : |toothCenter p i.val+(k:ℝ)*toothPeriod n p-toothCenter p j.val|≤
        |w.re-(toothCenter p i.val+(k:ℝ)*toothPeriod n p)|+|w.re-toothCenter p j.val| := by
      calc
        _=|(w.re-toothCenter p j.val)-(w.re-(toothCenter p i.val+(k:ℝ)*toothPeriod n p))| := by ring_nf
        _≤_ := by simpa [add_comm] using abs_sub (w.re-toothCenter p j.val) (w.re-(toothCenter p i.val+(k:ℝ)*toothPeriod n p))
    linarith

theorem actual_toothQ_vertical_slope {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (ht : toothGap n p t) :
    Tendsto (fun h : ℝ => toothQ n hn p (toothBoundaryMap n p t+(h:ℂ)*Complex.I)/h)
      (𝓝[>] 0) (𝓝 ((toothBoundaryValue n p (periodicExp t)).re/(2*Real.sin (t/2)))) := by
  let w := toothBoundaryMap n p t
  let B := toothBoundaryValue n p (periodicExp t)
  let Z := actualToothInverse n hn p
  let Y (h : ℝ) := w+(h:ℂ)*Complex.I
  let L (z : ℂ) := Complex.log (stripTan z)
  obtain ⟨j,hj,_⟩ := actual_toothGap_unique_node p ht
  have hArc : w∈toothArc (toothCenter p j.val) := by
    have hθ := actual_toothBoundaryAngle_range p ht
    have hr := actualToothBoundaryMap_re p ht
    rw [actual_rootsBefore_gap_rank p j hj] at hr
    change |w.re-toothCenter p j.val|<Real.pi/2 ∧ w.im=Real.log (Real.cos (w.re-toothCenter p j.val))
    rw [show w.re-toothCenter p j.val=toothBoundaryAngle n p t by dsimp [w]; linarith]
    exact ⟨hθ,actualToothBoundaryMap_im p ht⟩
  have hY : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝[actualToothDomain n p] w) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have hC : Continuous Y := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have H : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (Y 0)) := hC.continuousAt.continuousWithinAt
      rw [show Y 0=w by simp [Y]] at H
      exact H
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact actual_tooth_arc_upward_enters p j hArc hh
  have hZ := (actualToothInverse_boundary_limit hn p ht).comp hY
  have hZd := (actualToothInverse_boundary_slope hn p ht).comp hY
  have hZu : Tendsto (Z∘Y) (𝓝[>] (0:ℝ)) (𝓝[≠] (t:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hZ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    let v := Y h
    have H := actualToothInverse_right hn p (actual_tooth_arc_upward_enters p j hArc hh)
    intro he
    have hIm : 0<(Z v).im := H.1
    change Z v=(t:ℂ) at he
    rw [he,Complex.ofReal_im] at hIm; linarith
  have hL := (hasDerivAt_iff_tendsto_slope.mp (actual_stripTanLog_real_derivative ht.1 ht.2.1)).comp hZu
  have H := (hL.mul hZd).const_mul Complex.I
  have H' := Complex.continuous_im.continuousAt.tendsto.comp H
  have hL0 : (L (t:ℂ)).im=0 := by
    unfold L
    rw [Complex.log_im]
    exact Complex.arg_eq_zero_iff.mpr ⟨(stripTan_real_positive ht.1 ht.2.1).1.le,(stripTan_real_positive ht.1 ht.2.1).2⟩
  have hRes : (Complex.I*(((1/(2*Real.sin (t/2)):ℝ):ℂ)*B)).im=B.re/(2*Real.sin (t/2)) := by
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      one_mul,mul_zero,zero_add,sub_zero]
    ring
  rw [hRes] at H'
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hZne : Z (Y h)≠(t:ℂ) := by
    intro he
    have H := (actualToothInverse_right hn p (actual_tooth_arc_upward_enters p j hArc hh)).1
    change 0<(Z (Y h)).im at H
    rw [he,Complex.ofReal_im] at H; linarith
  have hzero : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<h from hh).ne'
  change (Complex.I*(slope L (t:ℂ) (Z (Y h))*((Z (Y h)-(t:ℂ))/(Y h-w)))).im=_
  rw [slope,vsub_eq_sub,smul_eq_mul]
  have he : Complex.I*((Z (Y h)-(t:ℂ))⁻¹*(L (Z (Y h))-L (t:ℂ))*((Z (Y h)-(t:ℂ))/(Y h-w)))=
      (L (Z (Y h))-L (t:ℂ))/(h:ℂ) := by
    have hy : Y h-w=(h:ℂ)*Complex.I := by dsimp [Y]; ring
    rw [hy,div_eq_mul_inv,show Complex.I*((Z (Y h)-(t:ℂ))⁻¹*(L (Z (Y h))-L (t:ℂ))*((Z (Y h)-(t:ℂ))*((h:ℂ)*Complex.I)⁻¹))=
      Complex.I*((Z (Y h)-(t:ℂ))⁻¹*(Z (Y h)-(t:ℂ)))*(L (Z (Y h))-L (t:ℂ))*((h:ℂ)*Complex.I)⁻¹ by ring,
      inv_mul_cancel₀ (sub_ne_zero.mpr hZne),mul_one]
    field_simp [hzero,Complex.I_ne_zero]
  rw [he,Complex.div_ofReal_im,Complex.sub_im,hL0,sub_zero]
  rfl
end R552
