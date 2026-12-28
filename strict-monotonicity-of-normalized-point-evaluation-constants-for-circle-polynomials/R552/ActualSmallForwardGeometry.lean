module
public import R552.ActualSmallComparisonSign
public import R552.ActualToothAngleInverse
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardPhysical (p : StrictExponent) (w : ℂ) : ℂ :=
  uniformToothMap (p:ℝ) ((2*Real.pi:ℝ)*w)

theorem smallForwardPhysical_upper {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re≤(n+1:ℝ)) :
    uniformOffset (p:ℝ)≤(smallForwardPhysical p w).re ∧
    (smallForwardPhysical p w).re≤toothPeriod n p-uniformOffset (p:ℝ) := by
  let u : ℂ := (2*Real.pi:ℝ)*w
  have hu : u∈upperHalfPlane := by change 0<u.im; simp [u,Complex.mul_im,show 0<w.im from hw,Real.pi_pos]
  have hr : 0≤u.re ∧ u.re≤(n+1:ℝ)*(2*Real.pi) := by
    simp only [u,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact ⟨mul_nonneg (by positivity) h0,by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤2*Real.pi by positivity)]⟩
  have hy : 0<u.im := hu
  have hM := uniformToothMap_horizontal_strictMono p.2 hy
  have hL := uniformToothMap_channels p.2 0 hy
  have hR := uniformToothMap_channels p.2 (n+1:ℤ) hy
  push_cast at hL hR
  simp only [zero_mul,add_zero,Complex.ofReal_zero,zero_add] at hL
  have hA := hM.monotone hr.1
  have hB := hM.monotone hr.2
  try dsimp only at hA hB
  simp only [Complex.ofReal_zero,zero_add] at hA
  have he : (u.re:ℂ)+(u.im:ℂ)*Complex.I=u := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [hL,he] at hA
  rw [he] at hB
  push_cast at hB
  rw [hR,smallComparison_offset_sum] at hB
  exact ⟨hA,hB⟩

theorem smallForwardPhysical_midline {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈upperHalfPlane) (hr : w.re=(n+1:ℝ)/2) :
    (smallForwardPhysical p w).re=toothPeriod n p/2 := by
  let u : ℂ := (2*Real.pi:ℝ)*w
  have hu : u∈upperHalfPlane := by change 0<u.im; simp [u,Complex.mul_im,show 0<w.im from hw,Real.pi_pos]
  have h := uniformToothMap_mid_reflect (n:=n) p.2 hu
  have he : (((n+1:ℝ)*(2*Real.pi):ℝ):ℂ)-conj u=u := by
    apply Complex.ext <;> simp [u,Complex.sub_re,Complex.sub_im,Complex.mul_re,hr] <;> ring
  rw [he] at h
  have H := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at H
  have heq := smallComparison_offset_sum (n:=n) p
  change (uniformToothMap (p:ℝ) u).re=toothPeriod n p/2
  linarith

theorem smallForwardPhysical_half {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re<(n+1:ℝ)/2) :
    (smallForwardPhysical p w).re<toothPeriod n p/2 := by
  let v := ((n+1:ℝ)/2:ℝ)+(w.im:ℂ)*Complex.I
  have hv : v∈upperHalfPlane := by simp [v,upperHalfPlane,Complex.add_im,Complex.mul_im,show 0<w.im from hw]
  have he : v.re=(n+1:ℝ)/2 := by simp [v,Complex.add_re,Complex.mul_re]
  have h := smallForwardPhysical_midline p hv he
  have hM := uniformToothMap_horizontal_strictMono p.2 (y:=2*Real.pi*w.im) (by positivity [show 0<w.im from hw])
  have H := hM (mul_lt_mul_of_pos_left h1 (show 0<2*Real.pi by positivity))
  have hwE : ((2*Real.pi*w.re:ℝ):ℂ)+(2*Real.pi*w.im:ℝ)*Complex.I=(2*Real.pi:ℝ)*w := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  have hvE : ((2*Real.pi*((n+1:ℝ)/2):ℝ):ℂ)+(2*Real.pi*w.im:ℝ)*Complex.I=(2*Real.pi:ℝ)*v := by
    apply Complex.ext <;> simp [v,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  dsimp only at H
  rw [hwE,hvE] at H
  exact H.trans_eq h

theorem smallForwardPhysical_domain {n : ℕ} (p : StrictExponent) (hp : (p:ℝ)≤2) {w : ℂ}
    (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re≤(n+1:ℝ)) :
    smallForwardPhysical p w∈actualToothDomain n p := by
  have h := smallForwardPhysical_upper p hw h0 h1
  apply actual_uniform_domain_small p hp h.1
  · rw [smallComparison_offset_sum]; exact h.2
  · exact actual_uniformMap_image_subset_domain p.2 ⟨_,by
      change 0<(((2*Real.pi:ℝ):ℂ)*w).im
      simp [Complex.mul_im,show 0<w.im from hw,Real.pi_pos],rfl⟩

theorem smallForward_actual_range {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re≤(n+1:ℝ)) :
    actualComparisonF n hn p w∈upperHalfPlane ∧
      0<(actualComparisonF n hn p w).re ∧ (actualComparisonF n hn p w).re<2*Real.pi := by
  have hdom := smallForwardPhysical_domain p hp.le hw h0 h1
  have H := actualToothInverse_right hn p hdom
  have h := smallForwardPhysical_upper p hw h0 h1
  have hOff : 0<uniformOffset (p:ℝ) := by unfold uniformOffset; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hp)]
  refine ⟨H.1,?_⟩
  apply (actualToothMap_vertical_strip_iff hn p H.1).mpr
  rw [H.2]
  exact ⟨hOff.trans_le h.1,by linarith [h.2]⟩

theorem smallForward_actual_half {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re<(n+1:ℝ)/2) :
    actualComparisonF n hn p w∈upperHalfPlane ∧ actualComparisonF n hn p w∈comparisonHalfStrip := by
  let z := actualComparisonF n hn p w
  have hW : w.re≤(n+1:ℝ) := by linarith
  have H := smallForward_actual_range hn p hp hw h0 hW
  have hdom := smallForwardPhysical_domain p hp.le hw h0 hW
  have hEq : actualToothMap n p z=smallForwardPhysical p w := (actualToothInverse_right hn p hdom).2
  have hhalf := smallForwardPhysical_half p hw h0 h1
  have hM := actual_toothMap_horizontal_strictMono hn p (show 0<z.im from H.1)
  have he : (z.re:ℂ)+(z.im:ℂ)*Complex.I=z := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  refine ⟨H.1,H.2.1,?_⟩
  by_contra! h
  have HH := hM.monotone h
  try dsimp only at HH
  rw [he,hEq,smallComparison_actual_midline p (by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,show 0<z.im from H.1])
    (by simp [Complex.add_re,Complex.mul_re])] at HH
  linarith

theorem smallForward_inverseL {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {w : ℂ} (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re≤(n+1:ℝ)) :
    actualComparisonL n p (actualComparisonF n hn p w)=w := by
  have hdom := smallForwardPhysical_domain p hp hw h0 h1
  have h := (actualToothInverse_right hn p hdom).2
  unfold actualComparisonL actualComparisonF
  change actualToothMap n p (actualToothInverse n hn p (smallForwardPhysical p w))=smallForwardPhysical p w at h
  change uniformToothInverse (p:ℝ) p.2 (actualToothMap n p (actualToothInverse n hn p (smallForwardPhysical p w)))/(2*Real.pi:ℝ)=w
  rw [h]
  unfold smallForwardPhysical
  rw [uniformToothInverse_left p.2 (by change 0<(((2*Real.pi:ℝ):ℂ)*w).im; simp [Complex.mul_im,show 0<w.im from hw,Real.pi_pos])]
  field_simp [show (2*Real.pi:ℂ)≠0 from by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity)]

def smallForwardSlope (n : ℕ) (p : StrictExponent) := Real.pi*(p:ℝ)/toothSlope n p

def smallForwardH (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℂ :=
  actualComparisonF n hn p w/(smallForwardSlope n p:ℝ)-w-((1/(p:ℝ)-1/2:ℝ):ℂ)

theorem smallForwardH_re_nonpositive {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w∈upperHalfPlane) (h0 : 0≤w.re) (h1 : w.re<(n+1:ℝ)/2) :
    (smallForwardH n hn p w).re≤0 := by
  let z := actualComparisonF n hn p w
  have hz := smallForward_actual_half hn p hp hw h0 h1
  have hW : w.re≤(n+1:ℝ) := by linarith
  have hdom := smallForwardPhysical_domain p hp.le hw h0 hW
  have hEq : actualToothMap n p z=smallForwardPhysical p w := (actualToothInverse_right hn p hdom).2
  have hL := smallForward_inverseL hn p hp.le hw h0 hW
  have hV := smallComparisonPotential_nonnegative hn p hp hz.2
  have hX := (smallForwardPhysical_upper p hw h0 hW).1
  unfold smallComparisonPotential at hV
  rw [smallComparisonReflectX_upper p hz.1,hEq,actualComparisonReflectedL_upper_eq p hz.1,hL] at hV
  have hB : toothSlope n p*z.re≤uniformOffset (p:ℝ)+Real.pi*(p:ℝ)*w.re := by
    split at hV
    · rename_i h
      rw [le_antisymm h hX] at hV
      nlinarith [mul_nonneg (show 0≤Real.pi*(p:ℝ) by positivity [show 0<(p:ℝ) by linarith [p.2]]) h0]
    · linarith
  have hp0 : 0<(p:ℝ) := by linarith [p.2]
  have hs : 0<smallForwardSlope n p := div_pos (by positivity) (toothSlope_pos n p)
  unfold smallForwardH
  simp only [Complex.sub_re,Complex.div_ofReal_re,Complex.ofReal_re]
  have hS : z.re≤(w.re+(1/(p:ℝ)-1/2))*smallForwardSlope n p := by
    unfold smallForwardSlope
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (toothSlope_pos n p)).mpr
    rw [show (w.re+(1/(p:ℝ)-1/2))*(Real.pi*(p:ℝ))=uniformOffset (p:ℝ)+Real.pi*(p:ℝ)*w.re by
      unfold uniformOffset; field_simp [hp0.ne']; ring]
    simpa [mul_comm] using hB
  have H : z.re/smallForwardSlope n p≤w.re+(1/(p:ℝ)-1/2) := (div_le_iff₀ hs).mpr hS
  change z.re/smallForwardSlope n p-w.re-(1/(p:ℝ)-1/2)≤0
  linarith

end R552
