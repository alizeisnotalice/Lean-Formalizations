module
public import R552.ActualSmallComparisonSeam
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallComparisonReflectX (n : ℕ) (p : StrictExponent) (z : ℂ) : ℝ :=
  if 0<z.im then (actualToothMap n p z).re
  else if z.im<0 then (actualToothMap n p (conj z)).re
  else toothPeriod n p/2

def smallComparisonPotential (n : ℕ) (p : StrictExponent) (z : ℂ) : ℝ :=
  (if smallComparisonReflectX n p z≤uniformOffset (p:ℝ)
   then smallComparisonReflectX n p z
   else uniformOffset (p:ℝ)+Real.pi*(p:ℝ)*(actualComparisonFullL n p z).re)
  -toothSlope n p*z.re

theorem smallComparisonReflectX_conj (n : ℕ) (p : StrictExponent) (z : ℂ) :
    smallComparisonReflectX n p (conj z)=smallComparisonReflectX n p z := by
  unfold smallComparisonReflectX
  rw [Complex.conj_im]
  rcases lt_trichotomy 0 z.im with h|h|h
  · simp [h,show ¬0< -z.im by linarith,show -z.im<0 by linarith]
  · simp [←h]
  · simp [h,show 0< -z.im by linarith,show ¬0<z.im by linarith]

theorem smallComparisonFullL_conj_re (n : ℕ) (p : StrictExponent) (z : ℂ) :
    (actualComparisonFullL n p (conj z)).re=(actualComparisonFullL n p z).re := by
  by_cases h : z.im=0
  · have he : conj z=z := Complex.ext (by simp) (by simp [h])
    rw [he]
  · have hR : z∉actualComparisonRootSet n p := fun H=>h (actualComparisonRootSet_real p H)
    have hC : conj z∉actualComparisonRootSet n p := fun H=>h (by simpa [Complex.conj_im] using actualComparisonRootSet_real p H)
    unfold actualComparisonFullL
    rw [if_neg hR,if_neg hC,actualComparisonReflectedL_conj,Complex.conj_re]

theorem smallComparisonPotential_conj (n : ℕ) (p : StrictExponent) (z : ℂ) :
    smallComparisonPotential n p (conj z)=smallComparisonPotential n p z := by
  unfold smallComparisonPotential
  rw [smallComparisonReflectX_conj,smallComparisonFullL_conj_re,Complex.conj_re]

theorem smallComparisonReflectX_upper {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    smallComparisonReflectX n p z=(actualToothMap n p z).re := if_pos hz

theorem smallComparisonReflectX_range {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    0≤smallComparisonReflectX n p z ∧ smallComparisonReflectX n p z≤toothPeriod n p/2 := by
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · rw [smallComparisonReflectX_upper p hy]
    have h := smallComparison_actual_half_range hn p hy hz.1 hz.2
    exact ⟨h.1.le,h.2.le⟩
  · unfold smallComparisonReflectX
    simp only [←hy,lt_self_iff_false,if_false]
    exact ⟨by positivity [toothPeriod_pos n p],le_rfl⟩
  · rw [←smallComparisonReflectX_conj n p z]
    have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    rw [smallComparisonReflectX_upper p hc]
    have h := smallComparison_actual_half_range hn p hc (by simpa [Complex.conj_re] using hz.1) (by simpa [Complex.conj_re] using hz.2)
    exact ⟨h.1.le,h.2.le⟩

theorem smallComparisonReflectX_right {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {z : ℂ} (hz : z∈comparisonHalfStrip)
    (hR : uniformOffset (p:ℝ)<smallComparisonReflectX n p z) : z∈smallComparisonRight n p := by
  have hu : z∈actualComparisonFullStrip := ⟨hz.1,hz.2.trans (by linarith [Real.pi_pos])⟩
  have hOff := smallComparison_offset_half_lt (n:=n) p
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · rw [smallComparisonReflectX_upper p hy] at hR
    exact (smallComparisonRight_upper p hy).mpr ⟨hu,hR,
      by linarith [(smallComparison_actual_half_range hn p hy hz.1 hz.2).2]⟩
  · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hy)
    rw [←he]
    exact smallComparisonRight_real p hu
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    have H := (smallComparisonRight_upper p hc).mpr ⟨by simpa [actualComparisonFullStrip,Complex.conj_re] using hu,
      by rw [←smallComparisonReflectX_upper p hc,smallComparisonReflectX_conj]; exact hR,
      by have H := smallComparison_actual_half_range hn p hc
           (by simpa [Complex.conj_re] using hz.1) (by simpa [Complex.conj_re] using hz.2)
         linarith [H.2]⟩
    exact (smallComparisonRight_conj p).mp H

theorem smallComparisonFullL_range {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hz : z∈smallComparisonRight n p) :
    0≤(actualComparisonFullL n p z).re ∧ (actualComparisonFullL n p z).re≤(n+1:ℝ) := by
  have upper (w : ℂ) (hw : w∈smallComparisonRight n p) (hy : w∈upperHalfPlane) :
      0≤(actualComparisonFullL n p w).re ∧ (actualComparisonFullL n p w).re≤(n+1:ℝ) := by
    rw [actualComparisonReflectedL_upper_eq p hy]
    have H := (smallComparisonRight_upper p hy).mp hw
    have hd := smallComparison_local_domain hn p hp hy H.2.1.le H.2.2.le
    have HH := smallComparison_local_range p hd H.2.1 H.2.2
    exact ⟨HH.1.le,HH.2.le⟩
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · exact upper z hz hy
  · let u (i : ℕ) := z+(((1:ℝ)/(i+1):ℝ):ℂ)*Complex.I
    have hu (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      simp only [u,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,←hy,zero_add]
      positivity
    have hN : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have H := Complex.continuous_ofReal.tendsto 0 |>.comp hN
      simpa [u] using (H.mul_const Complex.I).const_add z
    have hev := hU.eventually ((smallComparisonRight_open hn p).mem_nhds hz)
    have H := Complex.continuous_re.continuousAt.tendsto.comp
      ((smallComparisonFullL_differentiable hn p hp hz).continuousAt.tendsto.comp hU)
    exact ⟨ge_of_tendsto H (hev.mono fun i hi=>(upper (u i) hi (hu i)).1),
      le_of_tendsto H (hev.mono fun i hi=>(upper (u i) hi (hu i)).2)⟩
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    rw [←smallComparisonFullL_conj_re n p z]
    exact upper _ ((smallComparisonRight_conj p).mpr hz) hc

theorem smallComparisonPotential_lower {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    - (toothSlope n p* z.re)≤smallComparisonPotential n p z := by
  unfold smallComparisonPotential
  split
  · linarith [(smallComparisonReflectX_range hn p hz).1]
  · rename_i h
    have hr := smallComparisonReflectX_right hn p hz (lt_of_not_ge h)
    have hL := (smallComparisonFullL_range hn p hp hr).1
    have hoff : 0≤uniformOffset (p:ℝ) := by unfold uniformOffset; nlinarith [Real.pi_pos]
    have hp0 : 0<(p:ℝ) := by linarith [p.2]
    nlinarith [mul_nonneg (show 0≤Real.pi*(p:ℝ) from by positivity) hL]

theorem smallComparisonPotential_right_eq {n : ℕ} (p : StrictExponent) {z : ℂ}
    (hr : uniformOffset (p:ℝ)<smallComparisonReflectX n p z) :
    smallComparisonPotential n p z=uniformOffset (p:ℝ)+Real.pi*(p:ℝ)*(actualComparisonFullL n p z).re-toothSlope n p*z.re := by
  simp [smallComparisonPotential,not_le.mpr hr]

theorem smallComparisonRight_half_equiv {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    z∈smallComparisonRight n p ↔ uniformOffset (p:ℝ)<smallComparisonReflectX n p z := by
  refine ⟨?_,smallComparisonReflectX_right hn p hz⟩
  intro hr
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · rw [smallComparisonReflectX_upper p hy]; exact (smallComparisonRight_upper p hy |>.mp hr).2.1
  · simp [smallComparisonReflectX,←hy,smallComparison_offset_half_lt (n:=n) p]
  · rw [←smallComparisonReflectX_conj n p z]
    have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    rw [smallComparisonReflectX_upper p hc]
    exact (smallComparisonRight_upper p hc |>.mp ((smallComparisonRight_conj p).mpr hr)).2.1

end R552
