module
public import R532.Gliding.StationaryGeometry
public import R532.Gliding.NormalizedLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem glideStationary_nearCutoff {α a c N t d:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hN:0<N)
    (ht:a≤t)(ht':t≤2*a)(hd:3/16≤|d|)(hd':|d|≤(glideRecurrenceM c N:ℝ)+1):
    4*(glideLowBand α a c N*N)≤glideStationaryPoint α N t d ∧
      glideStationaryPoint α N t d≤((α*(2*a)/(3/16))^(1/(1-α)))*N:=by
  have hr:0≤1/(1-α):=by positivity
  have ht₀:0<t:=ha.trans_le ht
  have hd₀:0 < |d|:=(show 0<(3/16:ℝ) by norm_num).trans_le hd
  have h₁:α*a/((glideRecurrenceM c N:ℝ)+1)≤α*t/|d|:=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht hα.le) hd₀ hd'
  have h₂:α*t/|d|≤α*(2*a)/(3/16):=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht' hα.le) (by norm_num) hd
  have hP₁:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₁ hr) hN.le
  have hP₂:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₂ hr) hN.le
  unfold glideStationaryPoint glideLowBand
  constructor
  · linarith only [hP₁]
  · linarith only [hP₂]

theorem glideBand_angularScales {α a c A:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hc:0<c)(hc₁:c≤1)(hA:0<A):
    ∀ᶠ N:ℝ in atTop,0<N ∧
      N^(1/2:ℝ)≤glideLowBand α a c N*N ∧ glideLowBand α a c N*N≤A*N ∧ 2*(A*N)≤N^2:=by
  filter_upwards [glideStationaryPoint_bounds hα hα₁ ha hc hc₁ 1 zero_lt_one 1 zero_lt_one,
    (tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).eventually_ge_atTop 4,
    (glideLowBand_tends hα hα₁ ha hc).eventually (eventually_lt_nhds hA),eventually_ge_atTop (2*A),eventually_gt_atTop (0:ℝ)] with N hM hPow hLow hHigh hN
  let d:ℝ:=(glideRecurrenceM c N:ℝ)+1
  have hd:1≤d:=by unfold d;linarith [show 0≤(glideRecurrenceM c N:ℝ) by positivity]
  have H:=hM a d le_rfl (by linarith) (by rwa [abs_of_pos (zero_lt_one.trans_le hd)]) (by rw [abs_of_pos (zero_lt_one.trans_le hd),one_mul])
  have hEq:glideStationaryPoint α N a d=4*(glideLowBand α a c N*N):=by unfold glideStationaryPoint glideLowBand d;rw [abs_of_pos (by positivity)];ring
  rw [hEq] at H
  refine ⟨hN,?_,mul_le_mul_of_nonneg_right hLow.le hN.le,?_⟩
  · have hf:N^(1/2:ℝ)*N^(1/4:ℝ)=N^(3/4:ℝ):=by rw [← Real.rpow_add hN];norm_num
    have h:=mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hN.le (1/2))
    rw [hf] at h
    linarith only [h,H.1]
  · nlinarith [mul_le_mul_of_nonneg_right hHigh hN.le]

theorem glideFarSlope {α a c N t d x:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hN:0<N)
    (ht:a≤t)(ht':t≤2*a)
    (hd:4*4^(1-α)*((glideRecurrenceM c N:ℝ)+1)≤|d|)(hx:glideLowBand α a c N*N≤x):
    glidePhysicalStep α N*|d|/2≤|glideAngularSlope α t (-(glidePhysicalStep α N*|d|)) x|:=by
  let U:=glideLowBand α a c N*N
  let d₀:ℝ:=(glideRecurrenceM c N:ℝ)+1
  have hd₀:0<d₀:=by unfold d₀;positivity
  have hU:0<U:=by unfold U glideLowBand;positivity
  have hT:0<t:=ha.trans_le ht
  have hH:0<glidePhysicalStep α N:=Real.rpow_pos_of_pos hN _
  have hUM:glideStationaryPoint α N a d₀=4*U:=by
    unfold glideStationaryPoint U glideLowBand d₀
    rw [abs_of_pos (by positivity)];ring
  have hE:=glideStationaryPoint_equation hα hα₁ hN ha (d:=d₀) (by rwa [abs_of_pos hd₀])
  rw [hUM,abs_of_pos hd₀,Real.mul_rpow (by norm_num) hU.le] at hE
  have hpow:(4:ℝ)^(1-α)*4^(α-1)=1:=by rw [← Real.rpow_add (by norm_num : (0:ℝ)<4),show 1-α+(α-1)=0 by ring,Real.rpow_zero]
  have hEU:α*a*U^(α-1)=glidePhysicalStep α N*d₀*4^(1-α):=by
    calc
      _=(α*a*(4^(α-1)*U^(α-1)))*4^(1-α):=by rw [show α*a*(4^(α-1)*U^(α-1))*4^(1-α)=α*a*U^(α-1)*(4^(1-α)*4^(α-1)) by ring,hpow,mul_one]
      _=_:=by rw [hE]
  have hX:=Real.rpow_le_rpow_of_nonpos hU hx (by linarith : α-1≤0)
  have hBound:t*α*x^(α-1)≤glidePhysicalStep α N*|d|/2:=by
    calc
      _≤(2*a)*α*U^(α-1):=mul_le_mul (mul_le_mul_of_nonneg_right ht' hα.le) hX (Real.rpow_nonneg (hU.le.trans hx) _) (by positivity)
      _=2*(α*a*U^(α-1)):=by ring
      _=2*(glidePhysicalStep α N*d₀*4^(1-α)):=by rw [hEU]
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hd hH.le]
  unfold glideAngularSlope
  exact (by linarith only [hBound] : glidePhysicalStep α N*|d|/2≤ -(t*α*x^(α-1)+ -(glidePhysicalStep α N*|d|))).trans (neg_le_abs _)

end
end R532
