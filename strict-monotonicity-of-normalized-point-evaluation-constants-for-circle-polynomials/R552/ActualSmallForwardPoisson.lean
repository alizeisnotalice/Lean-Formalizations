module
public import R552.ActualSmallStripPoissonBoundary
public import R552.ActualSmallForwardMassEven
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardScale (n : ℕ) : ℝ := 2*Real.pi/(n+1)
theorem smallForwardScale_pos (n : ℕ) : 0<smallForwardScale n := by unfold smallForwardScale; positivity
theorem smallForwardScale_half (n : ℕ) : smallForwardScale n*((n+1:ℝ)/2)=Real.pi := by
  unfold smallForwardScale
  field_simp [show (n+1:ℝ)≠0 by positivity]
  <;> ring
def smallForwardHnorm (n : ℕ) (hn : 0<n) (p : StrictExponent) (z : ℂ) : ℂ :=
  smallForwardFullH n hn p (z/(smallForwardScale n:ℝ))
def smallForwardAnorm (n : ℕ) (hn : 0<n) (p : StrictExponent) (t : ℝ) : ℝ :=
  smallForwardA n hn p (t/smallForwardScale n)

theorem smallForward_scale_half_mem {n : ℕ} {z : ℂ} (hz : z∈comparisonHalfStrip) :
    z/(smallForwardScale n:ℝ)∈smallForwardHalfStrip n := by
  change 0<(z/(smallForwardScale n:ℝ)).re ∧ (z/(smallForwardScale n:ℝ)).re<(n+1:ℝ)/2
  rw [Complex.div_ofReal_re]
  refine ⟨div_pos hz.1 (smallForwardScale_pos n),?_⟩
  apply (div_lt_iff₀ (smallForwardScale_pos n)).mpr
  rw [mul_comm,smallForwardScale_half]
  exact hz.2

theorem smallForwardAnorm_mass {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    Integrable (smallForwardAnorm n hn p) ∧ ∫ t,smallForwardAnorm n hn p t≤2*Real.pi*smallForwardC n p := by
  obtain ⟨hi,hm⟩ := smallForwardA_mass hn p hp
  refine ⟨?_,?_⟩
  · unfold smallForwardAnorm
    simp only [div_eq_mul_inv]
    exact (integrable_comp_mul_right_iff _ (inv_ne_zero (smallForwardScale_pos n).ne')).mpr hi
  · unfold smallForwardAnorm
    rw [Measure.integral_comp_div,abs_of_pos (smallForwardScale_pos n),smul_eq_mul]
    have H := mul_le_mul_of_nonneg_left hm (smallForwardScale_pos n).le
    exact H.trans_eq (by unfold smallForwardScale; field_simp [show (n+1:ℝ)≠0 by positivity])

theorem smallForwardHnorm_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    AnalyticOnNhd ℂ (smallForwardHnorm n hn p) comparisonHalfStrip := by
  intro z hz
  have H := smallForward_scale_half_mem (n:=n) hz
  exact (smallForwardFullH_analytic hn p hp _ ⟨H.1,H.2.trans (by linarith)⟩).comp (f:=fun w:ℂ=>w/(smallForwardScale n:ℝ)) analyticAt_id.div_const

theorem smallForwardHnorm_left {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {y : ℝ} (hy : y≠0) :
    Tendsto (fun z=>(smallForwardHnorm n hn p z).re) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (-smallForwardAnorm n hn p y)) := by
  have H : Tendsto (fun z : ℂ=>z/(smallForwardScale n:ℝ)) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝[smallForwardHalfStrip n] (((y/smallForwardScale n:ℝ):ℂ)*Complex.I)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun z:ℂ=>z/(smallForwardScale n:ℝ)) := continuous_id.div_const _
      have he : (y:ℂ)*Complex.I/(smallForwardScale n:ℝ)=((y/smallForwardScale n:ℝ):ℂ)*Complex.I := by push_cast; ring
      have h := (hc.tendsto ((y:ℂ)*Complex.I)).mono_left (nhdsWithin_le_nhds (s:=comparisonHalfStrip))
      rw [he] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with z hz; exact smallForward_scale_half_mem hz
  exact (smallForward_left_re_limit hn p hp (div_ne_zero hy (smallForwardScale_pos n).ne')).comp H

theorem smallForwardHnorm_right {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    (y : ℝ) : Tendsto (fun z=>(smallForwardHnorm n hn p z).re)
      (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  let v : ℂ := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  let u := v/(smallForwardScale n:ℝ)
  have hu : u.re=(n+1:ℝ)/2 := by
    unfold u v
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact (div_eq_iff (smallForwardScale_pos n).ne').mpr (by rw [mul_comm,smallForwardScale_half])
  have hs : u∈smallForwardStrip n := by
    change 0<u.re ∧ u.re<(n+1:ℝ)
    rw [hu]
    constructor <;> linarith [show 0≤(n:ℝ) by positivity]
  have hc : Continuous (fun z:ℂ=>z/(smallForwardScale n:ℝ)) := continuous_id.div_const _
  have hF := (smallForwardFullH_analytic hn p hp u hs).continuousAt
  have H : ContinuousAt (smallForwardHnorm n hn p) v := by
    unfold smallForwardHnorm
    change Tendsto (smallForwardFullH n hn p ∘ fun z:ℂ=>z/(smallForwardScale n:ℝ)) (𝓝 v) (𝓝 (smallForwardFullH n hn p u))
    exact hF.tendsto.comp (hc.tendsto v)
  have HH := (Complex.continuous_re.continuousAt.comp H).tendsto.mono_left (nhdsWithin_le_nhds (s:=comparisonHalfStrip))
  change Tendsto (fun z=>(smallForwardHnorm n hn p z).re) _ (𝓝 (smallForwardFullH n hn p u).re) at HH
  rw [smallForwardFullH_midline_re hn p hp hu] at HH
  exact HH

theorem smallForward_poisson_re {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (smallForwardHnorm n hn p z).re=-(smallStripPoissonMixture (smallForwardAnorm n hn p) z).re := by
  let A := smallForwardAnorm n hn p
  let H := smallForwardHnorm n hn p
  let D (w : ℂ) := H w+smallStripPoissonMixture A w
  let B := (2*Real.pi)/smallForwardSlope n p+(n+1:ℝ)+|1/(p:ℝ)-1/2|
  have hB : 0≤B := by unfold B; positivity [smallForwardSlope_pos n p]
  have hnA (t : ℝ) : 0≤A t := smallForwardA_nonneg hn p hp _
  have hbA (t : ℝ) : A t≤B := (le_abs_self _).trans (smallForwardA_bound hn p hp _)
  have hi := (smallForwardAnorm_mass hn p hp).1
  have hD : AnalyticOnNhd ℂ D comparisonHalfStrip := fun w hw=>
    (smallForwardHnorm_analytic hn p hp w hw).add (smallStripPoissonMixture_analytic hi w hw)
  have hb (w : ℂ) (hw : w∈comparisonHalfStrip) : |(D w).re|≤2*B := by
    unfold D
    rw [Complex.add_re]
    have hH : |(H w).re|≤B := smallForwardFullH_re_bounded hn p hp (smallForward_scale_half_mem hw)
    have hP := smallStripPoissonMixture_re_bound hi hB hnA hbA hw
    calc
      _≤|(H w).re|+|(smallStripPoissonMixture A w).re| := abs_add_le _ _
      _≤2*B := by rw [abs_of_nonneg hP.1]; linarith [hP.2]
  have hbd : ∀ v : ℂ,v.re∈({0,Real.pi}:Set ℝ) → v≠0 → v≠(Real.pi:ℂ) →
      Tendsto (fun w=>(D w).re) (𝓝[comparisonHalfStrip] v) (𝓝 0) := by
    intro v hv h0 hπ
    rcases hv with h|h
    · have hre : v.re=0 := h
      have he : v=(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hre,Complex.mul_re,Complex.mul_im]
      have hi0 : v.im≠0 := by intro HH; apply h0; rw [he,HH]; simp
      have hc : ContinuousAt A v.im := by
        unfold A smallForwardAnorm
        have H := smallForwardA_continuousAt hn p hp (div_ne_zero hi0 (smallForwardScale_pos n).ne')
        change Tendsto (smallForwardA n hn p ∘ fun t:ℝ=>t/smallForwardScale n) _ _
        exact H.tendsto.comp ((continuous_id.div_const (smallForwardScale n)).tendsto v.im)
      rw [he]
      have H := (smallForwardHnorm_left hn p hp hi0).add (smallStripPoissonMixture_left hi hB hnA hbA hc)
      change Tendsto (fun w=>(smallForwardHnorm n hn p w).re+(smallStripPoissonMixture A w).re) _ (𝓝 (-A v.im+A v.im)) at H
      simpa [D,Complex.add_re] using H
    · have hre : v.re=Real.pi := h
      have he : v=(Real.pi:ℂ)+(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hre,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      rw [he]
      have H := (smallForwardHnorm_right hn p hp v.im).add (smallStripPoissonMixture_right hi hnA v.im)
      simpa [D,Complex.add_re] using H
  have Hpos : 0≤(D z).re := stripTwoCorner_minimum hD (fun w hw=>(abs_le.mp (hb w hw)).1)
    (fun v hv h0 hπ ε hε=>(hbd v hv h0 hπ).eventually_const_lt (by linarith : -ε<0) |>.mono (fun w hw=>hw.le)) hz
  have Hneg : 0≤(-D z).re := by
    apply stripTwoCorner_minimum (F:=fun w=> -D w) (C:=2*B) (fun w hw=>(hD w hw).neg)
      (fun w hw=>by rw [Complex.neg_re]; linarith [(abs_le.mp (hb w hw)).2]) _ hz
    intro v hv h0 hπ ε hε
    have HH := (hbd v hv h0 hπ).eventually_lt_const hε
    filter_upwards [HH] with w hw
    rw [Complex.neg_re]; linarith
  unfold D at Hpos Hneg
  rw [Complex.add_re] at Hpos
  rw [Complex.neg_re,Complex.add_re] at Hneg
  linarith

theorem smallForwardHnorm_deriv_bound {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈comparisonHalfStrip) (hx : Real.pi/2≤z.re) :
    0≤(deriv (smallForwardHnorm n hn p) z).re ∧
      ‖deriv (smallForwardHnorm n hn p) z‖≤smallForwardC n p/(1-Real.cos z.re) := by
  let A := smallForwardAnorm n hn p
  obtain ⟨hi,hm⟩ := smallForwardAnorm_mass hn p hp
  have H := actual_analytic_derivative_eq_of_re_eq comparisonHalfStrip_open hz
    ((smallForwardHnorm_analytic hn p hp z hz).differentiableAt.hasDerivAt)
    (smallStripPoissonMixture_deriv hi hz).neg
    (fun w hw=>by change _=-(smallStripPoissonMixture A w).re; exact smallForward_poisson_re hn p hp hw)
  have Hb := smallStripPoissonMixtureD_bounds hi (fun t=>smallForwardA_nonneg hn p hp _) hz hx
  rw [H,Complex.neg_re,norm_neg]
  refine ⟨neg_nonneg.mpr Hb.1,Hb.2.trans ?_⟩
  have hd : 0<1-Real.cos z.re := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) hz.2.le hz.1
    exact sub_pos.mpr (by simpa using h)
  exact (div_le_div_of_nonneg_right hm (show 0≤2*Real.pi*(1-Real.cos z.re) by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero,hd.ne'])

end R552
