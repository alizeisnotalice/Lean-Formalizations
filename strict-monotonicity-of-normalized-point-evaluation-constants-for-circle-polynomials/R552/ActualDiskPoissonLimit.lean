module
public import R552.ActualCircleGeometry
public import Mathlib.Analysis.Complex.Poisson
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open MeasureTheory Set Filter Topology
open scoped Topology ComplexConjugate ENNReal
abbrev circleCoord (t:CirclePoint):ℂ:=AddCircle.toCircle t
lemma actual_poisson_circle_nonneg {w:ℂ}(hw:‖w‖<1)(x:CirclePoint):
    0≤poissonKernel 0 w (circleCoord x):=by
  rw [poissonKernel_def,sub_zero,sub_zero,Circle.norm_coe]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg w]
lemma actual_poisson_circle_continuous {w:ℂ}(hw:‖w‖<1):
    Continuous (fun x:CirclePoint=>poissonKernel 0 w (circleCoord x)):=by
  have hz : Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hnot : w∉Metric.sphere (0:ℂ) |(1:ℝ)|:=by
    rw [abs_one,Metric.mem_sphere,dist_zero_right]
    exact ne_of_lt hw
  apply (continuousOn_poissonKernel_sphere hnot).comp_continuous hz
  intro x
  rw [abs_one,Metric.mem_sphere,dist_zero_right]
  exact Circle.norm_coe _
lemma actual_poisson_circle_integral {w:ℂ}(hw:‖w‖<1):
    (∫ x:CirclePoint,poissonKernel 0 w (circleCoord x) ∂circleProbability)=1:=by
  have hD : DiffContOnCl ℂ (fun _:ℂ=>(1:ℂ)) (Metric.ball 0 1):=⟨((differentiable_const (c := (1:ℂ))).differentiableOn),continuous_const.continuousOn⟩
  have hwB : w∈Metric.ball (0:ℂ) 1:=by simpa [Metric.mem_ball,dist_zero_right] using hw
  have H:=hD.circleAverage_poissonKernel_smul hwB
  rw [actual_circleAverage_haar] at H
  have hfun : (fun x:CirclePoint=>(poissonKernel 0 w • (fun _:ℂ=>(1:ℂ))) (circleCoord x))=
      fun x:CirclePoint=>(poissonKernel 0 w (circleCoord x):ℂ):=by
    funext x
    change poissonKernel 0 w (circleCoord x) • (1:ℂ)=_
    simp [Complex.real_smul]
  rw [hfun,integral_complex_ofReal] at H
  exact_mod_cast H
lemma actual_poisson_radial_far {z ζ:ℂ}(hz:‖z‖=1)(hζ:‖ζ‖=1){s d:ℝ}
    (hs0:0<s)(hs1:s<1)(hd:0<d)(hnear:|1-s|<d/2)(hfar:d≤‖ζ-z‖):
    poissonKernel 0 ((s:ℂ)*z) ζ ≤ 4*(1-s^2)/d^2:=by
  have he:‖z-(s:ℂ)*z‖=|1-s|:=by
    rw [show z-(s:ℂ)*z=((1-s:ℝ):ℂ)*z by push_cast; ring,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hdist : d/2<‖ζ-(s:ℂ)*z‖:=by
    have H:=dist_triangle ζ ((s:ℂ)*z) z
    simp only [dist_eq_norm] at H
    rw [norm_sub_rev ((s:ℂ)*z) z,he] at H
    linarith
  rw [poissonKernel_def,sub_zero,sub_zero,hζ,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0,hz,mul_one]
  have hden : 0<‖ζ-(s:ℂ)*z‖^2:=sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hden (sq_pos_of_pos hd)]
  have hsq : (d/2)^2≤‖ζ-(s:ℂ)*z‖^2:=by nlinarith
  nlinarith [mul_nonneg (show 0≤1-s^2 by nlinarith) (show 0≤4*‖ζ-(s:ℂ)*z‖^2-d^2 by nlinarith)]
/-- The actual Poisson averages recover every continuous density at the radial
boundary. The proof uses the full positive mass one kernel, not an assumed
boundary value of the analytic Cauchy transform. -/
theorem actual_disk_poisson_radial_limit {m:ℂ→ℝ}(hm:ContinuousOn m (Metric.sphere 0 1))
    {z:ℂ}(hz:‖z‖=1):
    Tendsto (fun s:ℝ=>∫ x:CirclePoint,poissonKernel 0 ((s:ℂ)*z) (circleCoord x)*m (circleCoord x) ∂circleProbability)
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (m z)):=by
  have hzS:z∈Metric.sphere (0:ℂ) 1:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
  let M (x:CirclePoint):ℝ:=m (circleCoord x)
  have hcoord:Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hM:Continuous M:=hm.comp_continuous hcoord (fun x=>by rw [Metric.mem_sphere,dist_zero_right];exact Circle.norm_coe _)
  obtain ⟨C,hC⟩:=isCompact_univ.bddAbove_image ((hM.sub continuous_const).norm).continuousOn
  let B:=max C 0
  have hB0:0≤B:=le_max_right _ _
  have hB(x:CirclePoint):|M x-m z|≤B:=
    (hC ⟨x,mem_univ _,rfl⟩).trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc:=Metric.continuousWithinAt_iff.mp (hm z hzS)
  obtain ⟨d,hd,hclose⟩:=hc (ε/2) (by positivity)
  have h1:Tendsto (fun s:ℝ=>|1-s|) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0):=by
    have hc : Continuous (fun s:ℝ=>|1-s|):=(continuous_const.sub continuous_id).abs
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[Ioo (0:ℝ) 1] 1≤𝓝 1)
  have h2:Tendsto (fun s:ℝ=>B*(4*(1-s^2)/d^2)) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0):=by
    have hf:Continuous (fun s:ℝ=>B*(4*(1-s^2)/d^2)):=by fun_prop
    simpa using hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[Ioo (0:ℝ) 1] 1≤𝓝 1)
  filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds (show 0<d/2 by positivity)),
    h2.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with s hs hsnear hsfar
  have hsw:‖(s:ℂ)*z‖<1:=by rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1];exact hs.2
  let K(x:CirclePoint):ℝ:=poissonKernel 0 ((s:ℂ)*z) (circleCoord x)
  have hK:Continuous K:=actual_poisson_circle_continuous hsw
  have hKpos(x:CirclePoint):0≤K x:=actual_poisson_circle_nonneg hsw x
  have hKI:Integrable K circleProbability:=hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKMI:Integrable (fun x=>K x*M x) circleProbability:=(hK.mul hM).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI:Integrable (fun x=>K x*(M x-m z)) circleProbability:=(hK.mul (hM.sub continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMass : (∫x,K x ∂circleProbability)=1:=actual_poisson_circle_integral hsw
  let Cfar:=B*(4*(1-s^2)/d^2)
  have hfar0:0≤Cfar:=by positivity [show 0≤1-s^2 by nlinarith [hs.1,hs.2]]
  have hpt(x:CirclePoint):‖K x*(M x-m z)‖≤(ε/2)*K x+Cfar:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hKpos x)]
    by_cases hx:‖circleCoord x-z‖<d
    · have hX:dist (circleCoord x) z<d:=by simpa [dist_eq_norm] using hx
      have hS:circleCoord x∈Metric.sphere (0:ℂ) 1:=by rw [Metric.mem_sphere,dist_zero_right];exact Circle.norm_coe _
      have hsmall : |M x-m z|<ε/2:=by simpa [M,Real.dist_eq] using hclose hS hX
      calc _≤K x*(ε/2):=mul_le_mul_of_nonneg_left hsmall.le (hKpos x)
        _≤_:=by linarith
    · have H:=actual_poisson_radial_far hz (Circle.norm_coe (AddCircle.toCircle x)) hs.1 hs.2 hd hsnear (le_of_not_gt hx)
      have hh : K x≤4*(1-s^2)/d^2:=H
      have hf : K x*|M x-m z|≤Cfar := by
        unfold Cfar
        simpa [mul_comm] using mul_le_mul hh (hB x) (abs_nonneg _) (by positivity [show 0≤1-s^2 by nlinarith [hs.1,hs.2]])
      exact hf.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (hKpos x)))
  change dist (∫ x,K x*M x ∂circleProbability) (m z)<ε
  rw [Real.dist_eq]
  have he:(∫ x,K x*(M x-m z) ∂circleProbability)=(∫ x,K x*M x ∂circleProbability)-m z:=by
    simp_rw [mul_sub]
    rw [integral_sub hKMI (hKI.mul_const _),integral_mul_const,hMass,one_mul]
  rw [←he,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans_lt
  have hb:=integral_mono hI.norm ((hKI.const_mul (ε/2)).add (integrable_const Cfar)) hpt
  change (∫ x,‖K x*(M x-m z)‖ ∂circleProbability)≤∫ x,(ε/2)*K x+Cfar ∂circleProbability at hb
  rw [integral_add (hKI.const_mul _) (integrable_const _),integral_const_mul,hMass,
    integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one] at hb
  exact hb.trans_lt (by linarith)
end R552
