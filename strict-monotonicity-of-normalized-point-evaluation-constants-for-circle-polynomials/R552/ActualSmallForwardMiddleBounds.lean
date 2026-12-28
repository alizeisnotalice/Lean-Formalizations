module
public import R552.ActualSmallForwardPoisson
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallForwardFullH_deriv_interior {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (h0 : (n+1:ℝ)/4≤w.re) (h1 : w.re<(n+1:ℝ)/2) :
    0≤(deriv (smallForwardFullH n hn p) w).re ∧
      ‖deriv (smallForwardFullH n hn p) w‖≤
        smallForwardScale n*smallForwardC n p/(1-Real.cos (smallForwardScale n*w.re)) := by
  let k := smallForwardScale n
  let z := (k:ℂ)*w
  have hk := smallForwardScale_pos n
  have hz : z∈comparisonHalfStrip := by
    change 0<z.re ∧ z.re<Real.pi
    unfold z; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    refine ⟨mul_pos hk ((show 0<(n+1:ℝ)/4 by positivity).trans_le h0),?_⟩
    exact (mul_lt_mul_of_pos_left h1 hk).trans_eq (smallForwardScale_half n)
  have hx : Real.pi/2≤z.re := by
    unfold z
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H := mul_le_mul_of_nonneg_left h0 hk.le
    have hEq : k*((n+1:ℝ)/4)=Real.pi/2 := by
      have H' := smallForwardScale_half n
      change k*((n+1:ℝ)/2)=Real.pi at H'
      linarith [H']
    rw [hEq] at H; exact H
  have hw : w∈smallForwardStrip n := ⟨(show 0<(n+1:ℝ)/4 by positivity).trans_le h0,h1.trans (by linarith [show 0≤(n:ℝ) by positivity])⟩
  have he : z/(k:ℝ)=w := by unfold z; field_simp [show (k:ℂ)≠0 from by exact_mod_cast hk.ne']
  have hD := (smallForwardFullH_analytic hn p hp w hw).differentiableAt.hasDerivAt
  have hD' : HasDerivAt (smallForwardFullH n hn p) (deriv (smallForwardFullH n hn p) w) (z/(k:ℝ)) := he.symm ▸ hD
  have H := hD'.comp z ((hasDerivAt_id z).div_const (k:ℂ))
  have hDer : deriv (smallForwardHnorm n hn p) z=deriv (smallForwardFullH n hn p) w/(k:ℂ) := by
    unfold smallForwardHnorm
    simpa [Function.comp_def,div_eq_mul_inv] using H.deriv
  have h := smallForwardHnorm_deriv_bound hn p hp hz hx
  rw [hDer] at h
  rw [Complex.div_ofReal_re,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] at h
  have hr : z.re=k*w.re := by simp [z,Complex.mul_re]
  rw [hr] at h
  refine ⟨by simpa using (le_div_iff₀ hk).mp h.1,?_⟩
  have H' := (div_le_iff₀ hk).mp h.2
  change ‖deriv (smallForwardFullH n hn p) w‖≤k*smallForwardC n p/(1-Real.cos (k*w.re))
  exact H'.trans_eq (by ring)

theorem smallForwardFullH_deriv_closed {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (h0 : (n+1:ℝ)/4≤w.re) (h1 : w.re≤(n+1:ℝ)/2) :
    0≤(deriv (smallForwardFullH n hn p) w).re ∧
      ‖deriv (smallForwardFullH n hn p) w‖≤
        smallForwardScale n*smallForwardC n p/(1-Real.cos (smallForwardScale n*w.re)) := by
  rcases h1.lt_or_eq with h|h
  · exact smallForwardFullH_deriv_interior hn p hp h0 h
  · let a := (n+1:ℝ)/2
    let u (i : ℕ) := w-((a/2/(i+2):ℝ):ℂ)
    have ha : 0<a := by positivity
    have hu (i : ℕ) : (n+1:ℝ)/4≤(u i).re ∧ (u i).re<(n+1:ℝ)/2 := by
      unfold u; rw [Complex.sub_re,Complex.ofReal_re,h]
      have H : a/2/(i+2:ℝ)≤a/2 := div_le_self (by positivity) (by linarith [show 0≤(i:ℝ) by positivity])
      have H' : 0<a/2/(i+2:ℝ) := by positivity
      unfold a at H H'
      constructor <;> linarith
    have hN : Tendsto (fun i:ℕ=>(1:ℝ)/(i+2)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
      simpa [Function.comp_def,Nat.cast_add] using H
    have hU : Tendsto u atTop (𝓝 w) := by
      have hN' : Tendsto (fun i:ℕ=>a/2*(1/(i+2:ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hN.const_mul (a/2)
      have H := (Complex.continuous_ofReal.tendsto 0).comp hN'
      have HH := (tendsto_const_nhds (x:=w)).sub H
      simpa [u,div_eq_mul_inv] using HH
    have hw : w∈smallForwardStrip n := ⟨(show 0<(n+1:ℝ)/4 by positivity).trans_le h0,h1.trans_lt (by linarith [show 0≤(n:ℝ) by positivity])⟩
    have HD := (smallForwardFullH_analytic hn p hp w hw).deriv.continuousAt.tendsto.comp hU
    have hr := Complex.continuous_re.continuousAt.tendsto.comp HD
    have hnrm := continuous_norm.continuousAt.tendsto.comp HD
    have hB : ContinuousAt (fun v:ℂ=>smallForwardScale n*smallForwardC n p/(1-Real.cos (smallForwardScale n*v.re))) w := by
      apply continuousAt_const.div (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul Complex.continuous_re.continuousAt)))
      change 1-Real.cos (smallForwardScale n*w.re)≠0
      rw [h,smallForwardScale_half,Real.cos_pi]
      norm_num
    exact ⟨ge_of_tendsto hr (Eventually.of_forall fun i=>(smallForwardFullH_deriv_interior hn p hp (hu i).1 (hu i).2).1),
      le_of_tendsto_of_tendsto' hnrm (hB.tendsto.comp hU) (fun i=>(smallForwardFullH_deriv_interior hn p hp (hu i).1 (hu i).2).2)⟩

theorem smallForwardFullH_im_height {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {x y : ℝ} (hx : (n+1:ℝ)/4≤x) (hx' : x≤(n+1:ℝ)/2) (hy : 0≤y) :
    0≤(smallForwardFullH n hn p ((x:ℂ)+(y:ℂ)*Complex.I)).im ∧
      (smallForwardFullH n hn p ((x:ℂ)+(y:ℂ)*Complex.I)).im≤smallForwardC n p := by
  let H := smallForwardFullH n hn p
  let f (t : ℝ) := (H ((x:ℂ)+(t:ℂ)*Complex.I)).im
  have hs (t : ℝ) : (x:ℂ)+(t:ℂ)*Complex.I∈smallForwardStrip n := by
    simp [smallForwardStrip,Complex.add_re,Complex.mul_re]
    exact ⟨(show 0<(n+1:ℝ)/4 by positivity).trans_le hx,hx'.trans_lt (by linarith [show 0≤(n:ℝ) by positivity])⟩
  have hD (t : ℝ) : HasDerivAt f (deriv H ((x:ℂ)+(t:ℂ)*Complex.I)).re t := by
    have hlin : HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) Complex.I t := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
        ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const Complex.I).const_add (x:ℂ)
    have h := ((smallForwardFullH_analytic hn p hp _ (hs t)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
    simpa [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
      Complex.mul_im,Complex.I_re,Complex.I_im,f,Function.comp_def] using H'
  have hM : Monotone f := by
    apply monotone_of_deriv_nonneg
    · intro t; exact (hD t).differentiableAt
    · intro t; rw [(hD t).deriv]
      exact (smallForwardFullH_deriv_closed hn p hp
        (by simpa [Complex.add_re,Complex.mul_re] using hx) (by simpa [Complex.add_re,Complex.mul_re] using hx')).1
  have h0 : f 0=0 := by
    unfold f
    simp only [Complex.ofReal_zero,zero_mul,add_zero]
    exact smallForwardFullH_bottom_real hn p hp ⟨(show 0<(n+1:ℝ)/4 by positivity).trans_le hx,hx'.trans_lt (by linarith [show 0≤(n:ℝ) by positivity])⟩
  have hu : Tendsto f atTop (𝓝 (smallForwardC n p)) := by
    let v (t : ℝ) := (x:ℂ)+(t:ℂ)*Complex.I
    have hT : Tendsto (fun t=>(v t).im) atTop atTop := by
      have he : (fun t:ℝ=>(v t).im)=id := by funext t; simp [v,Complex.add_im,Complex.mul_im,id]
      rw [he]; exact tendsto_id
    have H' := smallForward_upper_asymptotic hn p hp hT (Eventually.of_forall fun t=>by
      simp [v,Complex.add_re,Complex.mul_re]; exact ⟨(show 0≤(n+1:ℝ)/4 by positivity).trans hx,hx'.trans (by linarith [show 0≤(n:ℝ) by positivity])⟩)
    have H'' := Complex.continuous_im.continuousAt.tendsto.comp H'
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add] at H''
    apply H''.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change (smallForwardH n hn p (v t)).im=f t
    have hv : v t∈upperHalfPlane := by change 0<(v t).im; simp [v,Complex.add_im,Complex.mul_im,ht]
    change (smallForwardH n hn p (v t)).im=(smallForwardFullH n hn p (v t)).im
    rw [smallForwardFullH_upper_eq hn p hv]
  exact ⟨h0 ▸ hM hy,ge_of_tendsto hu ((eventually_ge_atTop y).mono (fun t ht=>hM ht))⟩

end R552
