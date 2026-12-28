module
public import R552.ActualCapacityHeightControl
public import R552.ActualSmallExponentCutDomain
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualCapacityInverse (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℂ :=
  (toothSlope n p:ℂ)*actualToothInverse n hn p w

theorem actualToothInverse_strip_closed {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) (h0 : 0≤w.re) (h1 : w.re≤toothPeriod n p) :
    0≤(actualToothInverse n hn p w).re ∧ (actualToothInverse n hn p w).re≤2*Real.pi := by
  let z := actualToothInverse n hn p w
  have hz : z∈upperHalfPlane := (actualToothInverse_right hn p hw).1
  have hEq : actualToothMap n p z=w := (actualToothInverse_right hn p hw).2
  let f (t : ℝ) := (actualToothMap n p ((t:ℂ)+(z.im:ℂ)*Complex.I)).re
  have hm : StrictMono f := actual_toothMap_horizontal_strictMono hn p hz
  have he : (z.re:ℂ)+(z.im:ℂ)*Complex.I=z := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hf : f z.re=w.re := by unfold f;rw [he,hEq]
  have hL : f 0=0 := by simpa [f] using actualToothMap_axis (n:=n) p hz
  have hR : f (2*Real.pi)=toothPeriod n p := by
    unfold f
    rw [add_comm,actualToothMap_period,Complex.add_re,Complex.ofReal_re,actualToothMap_axis p hz]
    simp [toothPeriod,toothSlope]
  exact ⟨hm.le_iff_le.mp (by rw [hL,hf];exact h0),hm.le_iff_le.mp (by rw [hR,hf];exact h1)⟩

theorem actualCapacityInverse_range {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) (h0 : 0≤w.re) (h1 : w.re≤toothPeriod n p) :
    0≤(actualCapacityInverse n hn p w).re ∧ (actualCapacityInverse n hn p w).re≤toothPeriod n p ∧
      0<(actualCapacityInverse n hn p w).im := by
  have h := actualToothInverse_strip_closed hn p hw h0 h1
  have hB : 0<toothSlope n p := toothSlope_pos n p
  have hz : 0<(actualToothInverse n hn p w).im := (actualToothInverse_right hn p hw).1
  simp only [actualCapacityInverse,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  exact ⟨mul_nonneg hB.le h.1,by unfold toothPeriod; nlinarith [mul_le_mul_of_nonneg_left h.2 hB.le],mul_pos hB hz⟩

theorem actualCapacityInverse_height {n : ℕ} (hn : 0<n) (p : StrictExponent) {eps : ℝ} (he : 0<eps) :
    ∃ H,∀ w∈actualToothDomain n p,0≤w.re → w.re≤toothPeriod n p → H≤w.im →
      |(actualCapacityInverse n hn p w).im-w.im-actualToothD n p|<eps := by
  obtain ⟨Y,hY,hHigh⟩:=actualToothMap_height_uniform (n:=n) p he
  obtain ⟨K,hK⟩:=actualToothMap_height_bounded hn p Y hY
  refine ⟨K+1,?_⟩
  intro w hw h0 h1 hHeight
  let z:=actualToothInverse n hn p w
  have hz : z∈upperHalfPlane:=(actualToothInverse_right hn p hw).1
  have hEq : actualToothMap n p z=w:=(actualToothInverse_right hn p hw).2
  have hr:=actualToothInverse_strip_closed hn p hw h0 h1
  have hy : Y≤z.im := by
    by_contra! h
    have H:=hK z hz hr.1 hr.2 h.le
    rw [hEq] at H
    linarith
  have H:=hHigh z hy
  rw [hEq] at H
  rw [←abs_neg] at H
  convert H using 1 <;> dsimp [z] <;> simp only [actualCapacityInverse,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] <;> ring

theorem actualCapacityInverse_upper {n : ℕ} (hn : 0<n) (p : StrictExponent) {eps : ℝ} (he : 0<eps) :
    ∃ H₀,∀ H≥H₀,∀ w∈actualToothDomain n p,0≤w.re → w.re≤toothPeriod n p → w.im≤H →
      (actualCapacityInverse n hn p w).im≤H+actualToothD n p+eps := by
  obtain ⟨Y,hY,hHigh⟩:=actualToothMap_height_uniform (n:=n) p he
  refine ⟨toothSlope n p*Y-actualToothD n p,?_⟩
  intro H hH w hw h0 h1 hW
  let z:=actualToothInverse n hn p w
  have hEq:actualToothMap n p z=w:=(actualToothInverse_right hn p hw).2
  change ((toothSlope n p:ℂ)*z).im≤_
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  by_cases hz:Y≤z.im
  · have h:=abs_lt.mp (hHigh z hz)
    rw [hEq] at h
    linarith
  · have hB:0≤toothSlope n p:=(toothSlope_pos n p).le
    have h:=mul_le_mul_of_nonneg_left (le_of_not_ge hz) hB
    linarith

end R552
