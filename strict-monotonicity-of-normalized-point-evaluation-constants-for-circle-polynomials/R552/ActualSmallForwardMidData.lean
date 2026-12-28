module
public import R552.ActualSmallForwardSideData
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallForwardF_midline {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w∈upperHalfPlane) (hr : w.re=(n+1:ℝ)/2) :
    (actualComparisonF n hn p w).re=Real.pi := by
  let z := actualComparisonF n hn p w
  have hdom := smallForwardPhysical_domain (n:=n) p hp.le hw (by rw [hr]; positivity) (by rw [hr]; linarith)
  have hEq : actualToothMap n p z=smallForwardPhysical p w := (actualToothInverse_right hn p hdom).2
  have hZ : z∈upperHalfPlane := (actualToothInverse_right hn p hdom).1
  have hR := smallForwardPhysical_midline p hw hr
  have hM := actualToothMap_mid_reflect (n:=n) p hZ
  let v : ℂ := (2*Real.pi:ℝ)-conj z
  have hv : v∈upperHalfPlane := by simpa [v,upperHalfPlane,Complex.sub_im] using hZ
  have H : actualToothMap n p v=actualToothMap n p z := by
    unfold v
    rw [hM,hEq]
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,hR] <;> ring
  have he := actualToothMap_injOn hn p hv hZ H
  have HH := congrArg Complex.re he
  simp only [v,Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at HH
  linarith

theorem smallForwardH_midline_re {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w∈upperHalfPlane) (hr : w.re=(n+1:ℝ)/2) :
    (smallForwardH n hn p w).re=0 := by
  unfold smallForwardH smallForwardSlope
  simp only [Complex.sub_re,Complex.div_ofReal_re,Complex.ofReal_re]
  rw [smallForwardF_midline hn p hp hw hr,hr]
  unfold toothSlope
  field_simp [Real.pi_ne_zero,show (p:ℝ)≠0 from by linarith [p.2],show 1+(n:ℝ)*p/2≠0 from (toothSlope_pos n p).ne']
  <;> ring

theorem smallForwardFullH_midline_re {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hr : w.re=(n+1:ℝ)/2) : (smallForwardFullH n hn p w).re=0 := by
  have hs : w∈smallForwardStrip n := by
    unfold smallForwardStrip
    rw [mem_setOf_eq,hr]
    constructor
    · positivity
    · linarith [show 0≤(n:ℝ) by positivity]
  rcases lt_trichotomy 0 w.im with hy|hy|hy
  · rw [smallForwardFullH_upper_eq hn p hy]; exact smallForwardH_midline_re hn p hp hy hr
  · let u (i : ℕ) := w+(((1:ℝ)/(i+1):ℝ):ℂ)*Complex.I
    have hu (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      simp only [u,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,←hy,zero_add]
      positivity
    have hN : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 w) := by
      have H := Complex.continuous_ofReal.tendsto 0 |>.comp hN
      simpa [u] using (H.mul_const Complex.I).const_add w
    have H := Complex.continuous_re.continuousAt.tendsto.comp ((smallForwardFullH_analytic hn p hp w hs).continuousAt.tendsto.comp hU)
    have he : ∀ i,(smallForwardFullH n hn p (u i)).re=0 := by
      intro i; rw [smallForwardFullH_upper_eq hn p (hu i)]
      exact smallForwardH_midline_re hn p hp (hu i) (by simp [u,Complex.add_re,Complex.mul_re,hr])
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun i=>(he i).symm))
  · have h := smallForwardFullH_conj hn p hp hs
    rw [←Complex.conj_re (smallForwardFullH n hn p w),←h]
    have hc : conj w∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    rw [smallForwardFullH_upper_eq hn p hc]
    exact smallForwardH_midline_re hn p hp hc (by simpa [Complex.conj_re] using hr)

theorem smallForward_upper_uniform {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {ε : ℝ} (hε : 0<ε) :
    ∃ Y>0,∀ z : ℂ,0≤z.re→z.re≤(n+1:ℝ)→Y≤z.im→
      ‖smallForwardH n hn p z-Complex.I*(smallForwardC n p:ℝ)‖<ε := by
  by_contra! H
  choose z h0 h1 hy hbad using fun i : ℕ=>H ((i:ℝ)+1) (by positivity)
  have hT : Tendsto (fun i=>(z i).im) atTop atTop :=
    tendsto_atTop_mono (fun i=>by linarith [hy i]) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := smallForward_upper_asymptotic hn p hp hT (Eventually.of_forall fun i=>⟨h0 i,h1 i⟩)
  have hE := Metric.tendsto_nhds.mp h ε hε
  obtain ⟨i,hi⟩ := hE.exists
  exact (not_lt_of_ge (hbad i)) (by simpa [Function.comp_def,dist_eq_norm] using hi)

end R552
