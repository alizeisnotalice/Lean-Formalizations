module
public import R552.ActualSmallForwardFullF
public import R552.ActualCapacityHeightControl
public import R552.ActualCapacityConstants
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardHalfStrip (n : ℕ) : Set ℂ := {z | 0<z.re ∧ z.re<(n+1:ℝ)/2}
theorem smallForwardHalfStrip_open (n : ℕ) : IsOpen (smallForwardHalfStrip n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
def smallForwardFullH (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℂ :=
  smallForwardFullF n hn p w/(smallForwardSlope n p:ℝ)-w-((1/(p:ℝ)-1/2:ℝ):ℂ)
def smallForwardC (n : ℕ) (p : StrictExponent) : ℝ :=
  (actualToothD n p-uniformD (p:ℝ))/(Real.pi*p)

theorem smallForwardSlope_pos (n : ℕ) (p : StrictExponent) : 0<smallForwardSlope n p :=
  div_pos (by positivity [show 0<(p:ℝ) by linarith [p.2]]) (toothSlope_pos n p)

theorem smallForwardFullH_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    AnalyticOnNhd ℂ (smallForwardFullH n hn p) (smallForwardStrip n) := by
  intro z hz
  exact (((smallForwardFullF_analytic hn p hp z hz).div_const).sub analyticAt_id).sub analyticAt_const

theorem smallForwardFullH_upper_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    smallForwardFullH n hn p z=smallForwardH n hn p z := by
  unfold smallForwardFullH smallForwardH
  rw [smallForwardFullF_upper_eq hn p hz]

theorem smallForwardFullH_conj {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardStrip n) :
    smallForwardFullH n hn p (conj z)=conj (smallForwardFullH n hn p z) := by
  unfold smallForwardFullH
  rw [smallForwardFullF_conj hn p hp hz,map_sub,map_sub,map_div₀,Complex.conj_ofReal,Complex.conj_ofReal]

theorem smallForwardFullH_bottom_real {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) (n+1:ℝ)) : (smallForwardFullH n hn p (x:ℂ)).im=0 := by
  have h := smallForwardFullH_conj hn p hp (z:=(x:ℂ)) (by simpa [smallForwardStrip] using hx)
  rw [Complex.conj_ofReal] at h
  have H := congrArg Complex.im h
  rw [Complex.conj_im] at H
  linarith

theorem smallForwardFullF_range {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardStrip n) :
    0≤(smallForwardFullF n hn p z).re ∧ (smallForwardFullF n hn p z).re≤2*Real.pi := by
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · rw [smallForwardFullF_upper_eq hn p hy]
    have H := smallForward_actual_range hn p hp hy hz.1.le hz.2.le
    exact ⟨H.2.1.le,H.2.2.le⟩
  · let u (i : ℕ) := z+(((1:ℝ)/(i+1):ℝ):ℂ)*Complex.I
    have hu (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      simp only [u,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,←hy,zero_add]
      positivity
    have hs (i : ℕ) : (u i).re=z.re := by simp [u,Complex.add_re,Complex.mul_re]
    have hN : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have H := Complex.continuous_ofReal.tendsto 0 |>.comp hN
      simpa [u] using (H.mul_const Complex.I).const_add z
    have H := Complex.continuous_re.continuousAt.tendsto.comp
      ((smallForwardFullF_differentiable hn p hp hz).continuousAt.tendsto.comp hU)
    have hB (i : ℕ) : 0≤(smallForwardFullF n hn p (u i)).re ∧ (smallForwardFullF n hn p (u i)).re≤2*Real.pi := by
      rw [smallForwardFullF_upper_eq hn p (hu i)]
      have h' := smallForward_actual_range hn p hp (hu i) (by rw [hs]; exact hz.1.le) (by rw [hs]; exact hz.2.le)
      exact ⟨h'.2.1.le,h'.2.2.le⟩
    exact ⟨ge_of_tendsto H (Eventually.of_forall fun i=>(hB i).1),le_of_tendsto H (Eventually.of_forall fun i=>(hB i).2)⟩
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    have H := smallForward_actual_range hn p hp hc (by simpa [Complex.conj_re] using hz.1.le) (by simpa [Complex.conj_re] using hz.2.le)
    rw [←show (smallForwardFullF n hn p (conj z)).re=(smallForwardFullF n hn p z).re by rw [smallForwardFullF_conj hn p hp hz,Complex.conj_re],
      smallForwardFullF_upper_eq hn p hc]
    exact ⟨H.2.1.le,H.2.2.le⟩

theorem smallForwardFullH_re_bounded {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardHalfStrip n) :
    |(smallForwardFullH n hn p z).re|≤(2*Real.pi)/smallForwardSlope n p+(n+1:ℝ)+|1/(p:ℝ)-1/2| := by
  have hs : z∈smallForwardStrip n := ⟨hz.1,hz.2.trans (by linarith)⟩
  have hR := smallForwardFullF_range hn p hp hs
  unfold smallForwardFullH
  simp only [Complex.sub_re,Complex.div_ofReal_re,Complex.ofReal_re]
  calc
    _≤|(smallForwardFullF n hn p z).re/smallForwardSlope n p-z.re|+|1/(p:ℝ)-1/2| := abs_sub _ _
    _≤|(smallForwardFullF n hn p z).re/smallForwardSlope n p|+|z.re|+|1/(p:ℝ)-1/2| := by linarith [abs_sub ((smallForwardFullF n hn p z).re/smallForwardSlope n p) z.re]
    _≤_ := by rw [abs_of_nonneg (div_nonneg hR.1 (smallForwardSlope_pos n p).le),abs_of_pos hz.1]; linarith [div_le_div_of_nonneg_right hR.2 (smallForwardSlope_pos n p).le,hz.2]

theorem smallForwardFullH_nonpositive {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardHalfStrip n) :
    (smallForwardFullH n hn p z).re≤0 := by
  have hs : z∈smallForwardStrip n := ⟨hz.1,hz.2.trans (by linarith)⟩
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · rw [smallForwardFullH_upper_eq hn p hy]
    exact smallForwardH_re_nonpositive hn p hp hy hz.1.le hz.2
  · let u (i : ℕ) := z+(((1:ℝ)/(i+1):ℝ):ℂ)*Complex.I
    have hu (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      simp only [u,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,←hy,zero_add]
      positivity
    have hr (i : ℕ) : (u i).re=z.re := by simp [u,Complex.add_re,Complex.mul_re]
    have hN : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have H := Complex.continuous_ofReal.tendsto 0 |>.comp hN; simpa [u] using (H.mul_const Complex.I).const_add z
    have H := Complex.continuous_re.continuousAt.tendsto.comp ((smallForwardFullH_analytic hn p hp z hs).continuousAt.tendsto.comp hU)
    apply le_of_tendsto H
    filter_upwards with i
    change (smallForwardFullH n hn p (u i)).re≤0
    rw [smallForwardFullH_upper_eq hn p (hu i)]
    exact smallForwardH_re_nonpositive hn p hp (hu i) (by rw [hr]; exact hz.1.le) (by rw [hr]; exact hz.2)
  · rw [←show (smallForwardFullH n hn p (conj z)).re=(smallForwardFullH n hn p z).re by rw [smallForwardFullH_conj hn p hp hs,Complex.conj_re]]
    have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    rw [smallForwardFullH_upper_eq hn p hc]
    exact smallForwardH_re_nonpositive hn p hp hc (by simpa [Complex.conj_re] using hz.1.le) (by simpa [Complex.conj_re] using hz.2)

theorem smallForward_upper_asymptotic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {X : Type*} {l : Filter X} {u : X→ℂ}
    (hu : Tendsto (fun i=>(u i).im) l atTop)
    (hR : ∀ᶠ i in l,0≤(u i).re ∧ (u i).re≤(n+1:ℝ)) :
    Tendsto (smallForwardH n hn p ∘ u) l (𝓝 (Complex.I*(smallForwardC n p:ℝ))) := by
  let v (i : X) := ((2*Real.pi:ℝ):ℂ)*u i
  let z (i : X) := actualComparisonF n hn p (u i)
  have hp0 : 0<(p:ℝ) := by linarith [p.2]
  have hv : Tendsto (fun i=>(v i).im) l atTop := by
    have H := tendsto_id.const_mul_atTop (show 0<(2*Real.pi:ℝ) by positivity) |>.comp hu
    simpa [v,Complex.mul_im,Function.comp_def] using H
  have hM : Tendsto (fun i=>(smallForwardPhysical p (u i)).im) l atTop := by
    have H := ((uniformToothMap_height_uniform p.2 (eps:=1) (by norm_num)))
    obtain ⟨Y,hY,hB⟩ := H
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hv.eventually_ge_atTop (max Y ((b+|uniformD (p:ℝ)|+2)/uniformSlope (p:ℝ)))] with i hi
    have H := abs_lt.mp (hB (v i) ((le_max_left _ _).trans hi))
    have H' := (div_le_iff₀ (uniformSlope_pos p.2)).mp ((le_max_right _ _).trans hi)
    change b≤(uniformToothMap (p:ℝ) (v i)).im
    linarith [le_abs_self (uniformD (p:ℝ))]
  have hz : Tendsto (fun i=>(z i).im) l atTop := by
    apply tendsto_atTop.mpr
    intro B
    obtain ⟨K,hK⟩ := actualToothMap_height_bounded hn p (max 1 B) (by positivity)
    filter_upwards [hM.eventually_gt_atTop K,hR,hu.eventually_gt_atTop 0] with i hi hr hy
    have H := smallForward_actual_range hn p hp hy hr.1 hr.2
    have hdom := smallForwardPhysical_domain p hp.le hy hr.1 hr.2
    have hEq : actualToothMap n p (z i)=smallForwardPhysical p (u i) := (actualToothInverse_right hn p hdom).2
    by_contra! hb
    have H' := hK (z i) H.1 H.2.1.le H.2.2.le (hb.le.trans (le_max_right _ _))
    rw [hEq] at H'
    linarith
  have hA := (actualToothCorrection_continuousAt_zero (n:=n) p).tendsto.comp (actual_periodicExp_at_upper hz)
  have hU := (uniformToothCorrection_continuousAt_zero p.2).tendsto.comp (actual_periodicExp_at_upper hv)
  have hAc : actualToothCorrection n p 0= -Complex.I*(actualToothD n p:ℝ) := by
    apply Complex.ext
    · simp [Complex.mul_re,actualToothCorrection_zero_re hn p]
    · simp [actualToothD,Complex.mul_im]
  rw [hAc] at hA
  rw [uniformToothCorrection_zero p.2] at hU
  have hpC : (Real.pi*(p:ℝ):ℂ)≠0 := by exact_mod_cast (mul_pos Real.pi_pos hp0).ne'
  have H := (hU.sub hA).div_const ((Real.pi*(p:ℝ):ℝ):ℂ)
  have he : (((uniformOffset (p:ℝ):ℂ)-Complex.I*(uniformD (p:ℝ):ℝ))-(-Complex.I*(actualToothD n p:ℝ)))/(Real.pi*(p:ℝ):ℝ)=
      ((1/(p:ℝ)-1/2:ℝ):ℂ)+Complex.I*(smallForwardC n p:ℝ) := by
    unfold smallForwardC uniformOffset
    push_cast
    field_simp [hpC,show (p:ℂ)≠0 from by exact_mod_cast hp0.ne',show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
    ring
  rw [he] at H
  have H' := H.sub_const ((1/(p:ℝ)-1/2:ℝ):ℂ)
  rw [add_sub_cancel_left] at H'
  apply H'.congr'
  filter_upwards [hR,hu.eventually_gt_atTop 0] with i hr hy
  have hd := smallForwardPhysical_domain p hp.le hy hr.1 hr.2
  have hEq : actualToothMap n p (z i)=uniformToothMap (p:ℝ) (v i) := (actualToothInverse_right hn p hd).2
  rw [actualToothMap_eq_correction,uniformToothMap_eq_correction] at hEq
  change (uniformToothCorrection (p:ℝ) (periodicExp (v i))-actualToothCorrection n p (periodicExp (z i)))/(Real.pi*(p:ℝ):ℝ)-((1/(p:ℝ)-1/2:ℝ):ℂ)=_
  have heq : uniformToothCorrection (p:ℝ) (periodicExp (v i))-actualToothCorrection n p (periodicExp (z i))=
      (toothSlope n p:ℝ)*z i-(uniformSlope (p:ℝ):ℝ)*v i := by linear_combination -hEq
  rw [heq]
  unfold smallForwardH smallForwardSlope uniformSlope v
  change _=z i/((Real.pi*(p:ℝ)/toothSlope n p:ℝ):ℂ)-u i-_
  push_cast
  field_simp [hpC,show (p:ℂ)≠0 from by exact_mod_cast hp0.ne',show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero,
    show (toothSlope n p:ℂ)≠0 from by exact_mod_cast (toothSlope_pos n p).ne']

end R552
