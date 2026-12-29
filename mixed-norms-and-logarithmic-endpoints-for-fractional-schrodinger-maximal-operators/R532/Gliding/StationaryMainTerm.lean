module
public import R532.Gliding.UniformStationary
public import R532.Gliding.StationaryScales

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideStationaryCoefficient (α:ℝ):ℝ:=
  α*Real.sqrt Real.pi/(2*Real.pi*Real.sqrt (α*(1-α)/2))

theorem glideStationaryCoefficient_pos {α:ℝ}(hα:0<α)(hα₁:α<1):
    0<glideStationaryCoefficient α:=by unfold glideStationaryCoefficient;positivity

theorem glideStationary_phaseValue {α N t d:ℝ}(hα:0<α)(hα₁:α<1)(hN:0<N)(ht:0<t)(hd:0 < |d|):
    t*(glideStationaryPoint α N t d)^α*(1-α)=glideRecurrenceU α N t*|d|^(-α/(1-α)):=by
  unfold glideStationaryPoint glideRecurrenceU
  rw [Real.mul_rpow hN.le (by positivity),← Real.rpow_mul (by positivity),
    show 1/(1-α)*α=α/(1-α) by ring,Real.div_rpow (by positivity) hd.le,Real.mul_rpow hα.le ht.le,
    show -α/(1-α)=-(α/(1-α)) by ring,Real.rpow_neg hd.le]
  have hP:t*t^(α/(1-α))=t^(1/(1-α)):=by
    conv_lhs => lhs;rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    congr 1
    field_simp
    ring
  rw [← hP]
  ring

def glideStationaryMain (α N t d:ℝ):ℂ:=
  ((glideStationaryCoefficient α*Real.sqrt t/|d|:ℝ):ℂ)*
    Complex.exp ((((glideRecurrenceU α N t*|d|^(-α/(1-α))-Real.pi/4):ℝ):ℂ)*Complex.I)

theorem glideStationaryMain_re {α N t d:ℝ}(hα:0<α)(hα₁:α<1)(ht:0<t)(hd:0 < |d|)
    (hCos:3/4<Real.cos (glideRecurrenceU α N t*|d|^(-α/(1-α)))):
    (3/4)*(glideStationaryCoefficient α*Real.sqrt t/|d|)≤
      (Complex.exp ((Real.pi:ℂ)/4*Complex.I)*glideStationaryMain α N t d).re:=by
  let q:=glideStationaryCoefficient α*Real.sqrt t/|d|
  let φ:=glideRecurrenceU α N t*|d|^(-α/(1-α))
  have hq:0≤q:=by unfold q;exact div_nonneg (mul_nonneg (glideStationaryCoefficient_pos hα hα₁).le (Real.sqrt_nonneg _)) hd.le
  change (3/4)*q≤(Complex.exp ((Real.pi:ℂ)/4*Complex.I)*((q:ℂ)*Complex.exp (((φ-Real.pi/4:ℝ):ℂ)*Complex.I))).re
  rw [show Complex.exp ((Real.pi:ℂ)/4*Complex.I)*((q:ℂ)*Complex.exp (((φ-Real.pi/4:ℝ):ℂ)*Complex.I))=
    (q:ℂ)*(Complex.exp ((Real.pi:ℂ)/4*Complex.I)*Complex.exp (((φ-Real.pi/4:ℝ):ℂ)*Complex.I)) by ring,
    ← Complex.exp_add,show (Real.pi:ℂ)/4*Complex.I+((φ-Real.pi/4:ℝ):ℂ)*Complex.I=(φ:ℂ)*Complex.I by push_cast;ring,
    Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
  calc
    _=q*(3/4):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hCos.le hq

theorem glideLocal_main_approx {α a c A γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hc:0<c)(hc₁:c≤1)
    (hA:0<A)(hAlarge:2*((α*(2*a)/(3/16))^(1/(1-α)))≤A)
    {ε:ℝ}(hε:0<ε):
    ∀ᶠ N:ℝ in atTop,∀t d:ℝ,a≤t→t≤2*a→3/16≤|d|→|d|≤(glideRecurrenceM c N:ℝ)+1→
      let M:=glideStationaryPoint α N t d
      let U:=glideLowBand α a c N*N
      let V:=A*N
      ‖((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*
        glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)-
        glideStationaryMain α N t d‖≤ε/|d|:=by
  let C:=α*Real.sqrt (2*a)/(2*Real.pi)
  have hC:0<C:=by unfold C;positivity
  filter_upwards [glideStationaryPoint_bounds hα hα₁ ha hc hc₁ (3/16) (by norm_num) 1 zero_lt_one,
    glideNormalized_stationaryUniform (γ:=γ) (κ:=κ) hα hα₁ ha (show 0<ε/C by positivity),
    eventually_gt_atTop (0:ℝ)] with N hBounds hStat hN
  intro t d ht ht' hd hd'
  have ht₀:0<t:=ha.trans_le ht
  have hd₀:0 < |d|:=(show 0<(3/16:ℝ) by norm_num).trans_le hd
  let M:=glideStationaryPoint α N t d
  let U:=glideLowBand α a c N*N
  let V:=A*N
  let L:=Real.sqrt (t*M^α)
  let E:=Complex.exp ((t*M^α*(1-α):ℝ)*Complex.I)
  let Z:=glideNormalizedIntegral α γ κ N M L
  let Z₀:=((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)
  have hM:0<M:=glideStationaryPoint_pos hα hN ht₀ hd₀
  have hU:0<U:=by unfold U glideLowBand;positivity
  have hV:0<V:=by unfold V;positivity
  have hP:=hBounds t d ht ht' hd (by simpa only [one_mul] using hd')
  have hZ:‖Z-Z₀‖<ε/C:=hStat M t hP.1 hP.2 ht
  have hCut:=glideStationary_nearCutoff hα hα₁ ha hN ht ht' hd hd'
  have hMV:M≤V/2:=by
    have H:=mul_le_mul_of_nonneg_right hAlarge hN.le
    unfold V;linarith only [H,hCut.2]
  have hEq:=glideLocal_integral_eq (γ:=γ) (κ:=κ) (N:=N) hα ht₀ hM hU hV hCut.1 hMV
  have hSlope:=glideStationaryPoint_equation hα hα₁ hN ht₀ hd₀
  have hScale:=glideStationary_scale_factor hα hα₁ hN ht₀ hd₀
  change _*(M^(1-α/2)/L)=_ at hScale
  have hFactor:(glidePhysicalStep α N/(2*Real.pi))*(M^(1-α/2)/L)=α*Real.sqrt t/(2*Real.pi*|d|):=by
    calc
      _=(glidePhysicalStep α N*(M^(1-α/2)/L))/(2*Real.pi):=by ring
      _=_:=by rw [hScale];ring
  let K:=α*Real.sqrt t/(2*Real.pi*|d|)
  have hK:0<K:=by unfold K;positivity
  have hE:‖E‖=1:=by unfold E;rw [Complex.norm_exp];simp
  have hMain:glideStationaryMain α N t d=(K:ℂ)*E*Z₀:=by
    unfold glideStationaryMain glideStationaryCoefficient E Z₀ actualFresnelConstant K
    rw [glideStationary_phaseValue hα hα₁ hN ht₀ hd₀]
    rw [show Complex.exp ((↑(glideRecurrenceU α N t*|d|^(-α/(1-α))-Real.pi/4):ℂ)*Complex.I)=
      Complex.exp ((↑(glideRecurrenceU α N t*|d|^(-α/(1-α)):ℝ):ℂ)*Complex.I)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I) by
        rw [← Complex.exp_add];congr 1;push_cast;ring]
    push_cast
    ring
  change ‖((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)-
    glideStationaryMain α N t d‖≤_
  rw [← hSlope]
  rw [mul_comm α t]
  change ‖_ * glideAngularIntegral α t (-(t*α*M^(α-1))) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)-_‖≤_
  rw [hEq,hMain]
  change ‖((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*(((M^(1-α/2)/L:ℝ):ℂ)*E*Z)-(K:ℂ)*E*Z₀‖≤_
  have hFc:((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*((M^(1-α/2)/L:ℝ):ℂ)=(K:ℂ):=by exact_mod_cast hFactor
  rw [show ((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*(((M^(1-α/2)/L:ℝ):ℂ)*E*Z)-(K:ℂ)*E*Z₀=
    (((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*((M^(1-α/2)/L:ℝ):ℂ))*E*Z-(K:ℂ)*E*Z₀ by ring,hFc,← mul_sub,norm_mul,norm_mul,hE,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
  have hKC:K≤C/|d|:=by
    unfold K C
    have H:=Real.sqrt_le_sqrt ht'
    rw [div_div]
    gcongr
  calc
    K*‖Z-Z₀‖≤K*(ε/C):=mul_le_mul_of_nonneg_left hZ.le hK.le
    _≤(C/|d|)*(ε/C):=mul_le_mul_of_nonneg_right hKC (by positivity)
    _=_:=by field_simp

end
end R532
