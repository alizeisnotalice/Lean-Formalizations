module
public import R532.Gliding.MediumStationary
public import R532.Gliding.FarStationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideQuarterRotation:ℂ:=Complex.exp ((Real.pi:ℂ)/4*Complex.I)

theorem glideQuarterRotation_norm:‖glideQuarterRotation‖=1:=by unfold glideQuarterRotation;rw [Complex.norm_exp];simp

theorem glideQuarterRotation_re_lower (z w:ℂ) {e:ℝ}(h:‖z-w‖≤e):
    (glideQuarterRotation*w).re-e≤(glideQuarterRotation*z).re:=by
  have H:=Complex.abs_re_le_norm (glideQuarterRotation*(z-w))
  rw [norm_mul,glideQuarterRotation_norm,one_mul,mul_sub,Complex.sub_re] at H
  linarith [neg_le_of_abs_le (H.trans h)]

theorem glideOuterError_small {α γ κ:ℝ}(hα:0<α)(hα₁:α<1){ε:ℝ}(hε:0<ε):
    ∀ᶠ N:ℝ in atTop,glideOuterError α γ κ N≤ε:=by
  filter_upwards [(glideOuterError_tends (γ:=γ) (κ:=κ) hα).eventually (eventually_lt_nhds hε),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with N h₁ h₂ hN
  exact (le_mul_of_one_le_right (glideOuterError_nonneg hα₁ hN) h₂).trans h₁.le

theorem glideEndpoint_actual_kernel_bounds {α a c γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hc:0<c)(hc₁:c≤1):
    ∃A>0,∃L>0,∃C>0,∀ᶠ N:ℝ in atTop,
      0<N ∧
      let U:=glideLowBand α a c N*N
      let V:=A*N
      0<U ∧ 0<V ∧ U≤V ∧
      ∀t d:ℝ,a≤t→t≤2*a→3/16≤|d|→
        (|d|≤(glideRecurrenceM c N:ℝ)+1→
          3/4<Real.cos (glideRecurrenceU α N t*|d|^(-α/(1-α)))→
          L/|d|≤(glideQuarterRotation*glideScaledAngular α t γ κ U V N d).re) ∧
        (|d|≤glideFarThreshold α*((glideRecurrenceM c N:ℝ)+1)→
          ‖glideScaledAngular α t γ κ U V N d‖≤C/|d|) ∧
        (glideFarThreshold α*((glideRecurrenceM c N:ℝ)+1)≤|d|→
          ‖glideScaledAngular α t γ κ U V N d‖≤glideOuterError α γ κ N/|d|):=by
  let A:=2*((α*(2*a)/(3/16))^(1/(1-α)))+1
  let L:=glideStationaryCoefficient α*Real.sqrt a/2
  let C:=glideMediumBound α a γ κ+1
  let ε:=glideStationaryCoefficient α*Real.sqrt a/8
  have hA:0<A:=by unfold A;positivity
  have hA':2*((α*(2*a)/(3/16))^(1/(1-α)))≤A:=by unfold A;linarith
  have hL:0<L:=by unfold L;positivity [glideStationaryCoefficient_pos hα hα₁]
  have hC:0<C:=by unfold C;linarith [glideMediumBound_nonneg (γ:=γ) (κ:=κ) hα ha]
  have hε:0<ε:=by unfold ε;positivity [glideStationaryCoefficient_pos hα hα₁]
  refine ⟨A,hA,L,hL,C,hC,?_⟩
  filter_upwards [glideBand_angularScales hα hα₁ ha hc hc₁ hA,
    glideStationaryPoint_bounds hα hα₁ ha hc hc₁ (3/16) (by norm_num) (glideFarThreshold α) (zero_lt_one.trans_le (glideFarThreshold_ge_one hα₁)),
    glideLocal_scale_powers,glideLogWeight_uniform_inverse_bound γ κ,
    glideLocal_main_approx (γ:=γ) (κ:=κ) hα hα₁ ha hc hc₁ hA hA' hε,
    glideOuterError_small (γ:=γ) (κ:=κ) hα hα₁ hε,glideOuterError_small (γ:=γ) (κ:=κ) hα hα₁ (show (0:ℝ)<1 by norm_num)] with N hN hBounds hP hW hMain hErr hErr₁
  obtain ⟨hN,hDU,hUV,hVE⟩:=hN
  let U:=glideLowBand α a c N*N
  let V:=A*N
  have hU:0<U:=by unfold U glideLowBand;positivity
  have hV:0<V:=by unfold V;positivity
  refine ⟨hN,hU,hV,hUV,?_⟩
  intro t d ht ht' hd
  have ht₀:0<t:=ha.trans_le ht
  have hd₀:0 < |d|:=(show 0<(3/16:ℝ) by norm_num).trans_le hd
  let M:=glideStationaryPoint α N t d
  let K:=glideScaledAngular α t γ κ U V N d
  let J:=((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*
      glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)
  have hM:0<M:=glideStationaryPoint_pos hα hN ht₀ hd₀
  have hMedium:|d|≤glideFarThreshold α*((glideRecurrenceM c N:ℝ)+1)→
      ‖K-J‖≤glideOuterError α γ κ N/|d| ∧ ‖J‖≤glideMediumBound α a γ κ/|d|:=by
    intro hd'
    have hB:=hBounds t d ht ht' hd hd'
    have hL':N^(1/2:ℝ)≤(3/4)*M:=by
      have H:=(hP M hB.1 hB.2 (-1/4) (by norm_num)).1
      linarith only [H]
    have hR':(5/4)*M≤N^2:=by
      have H:=(hP M hB.1 hB.2 (1/4) (by norm_num)).2
      linarith only [H]
    exact ⟨glideScaled_outer_bound hα hα₁ ht₀ hN hd₀ hU hV hUV hDU hVE hL' hR' (fun x hx=>hW x hx.1 hx.2),
      glideLocal_medium_bound hα hα₁ ha hN ht ht' hd₀ (fun x hx=>hW x (hL'.trans hx.1) (hx.2.trans hR'))⟩
  refine ⟨?_,?_,?_⟩
  · intro hd' hCos
    have H:=hMedium (hd'.trans (le_mul_of_one_le_left (by positivity) (glideFarThreshold_ge_one hα₁)))
    have hKJ:‖K-J‖≤ε/|d|:=H.1.trans (div_le_div_of_nonneg_right hErr hd₀.le)
    have hMain':‖J-glideStationaryMain α N t d‖≤ε/|d|:=hMain t d ht ht' hd hd'
    have hNear:=glideStationaryMain_re hα hα₁ ht₀ hd₀ hCos
    have hR₁:=glideQuarterRotation_re_lower K J hKJ
    have hR₂:=glideQuarterRotation_re_lower J (glideStationaryMain α N t d) hMain'
    have hS:glideStationaryCoefficient α*Real.sqrt a/|d|≤glideStationaryCoefficient α*Real.sqrt t/|d|:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (glideStationaryCoefficient_pos hα hα₁).le) hd₀.le
    change _≤(glideQuarterRotation*K).re
    change _≤(glideQuarterRotation*glideStationaryMain α N t d).re at hNear
    have hEq:L/|d|=(3/4)*(glideStationaryCoefficient α*Real.sqrt a/|d|)-ε/|d|-ε/|d|:=by unfold L ε;ring
    rw [hEq]
    linarith only [hR₁,hR₂,hNear,hS]
  · intro hd'
    have H:=hMedium hd'
    change ‖K‖≤_
    calc
      _=‖(K-J)+J‖:=by rw [sub_add_cancel]
      _≤‖K-J‖+‖J‖:=norm_add_le _ _
      _≤glideOuterError α γ κ N/|d|+glideMediumBound α a γ κ/|d|:=add_le_add H.1 H.2
      _≤C/|d|:=by unfold C;rw [← add_div];exact div_le_div_of_nonneg_right (by linarith) hd₀.le
  · exact fun hd'=>glideScaled_far_bound hα hα₁ ha hA hN ht ht' hd' hDU hUV hVE (fun x hx=>hW x hx.1 hx.2)

end
end R532
