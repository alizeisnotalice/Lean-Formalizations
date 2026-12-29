module
public import R532.Gliding.ScaledAngular

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideFarThreshold (α:ℝ):ℝ:=4*(4:ℝ)^(1-α)

theorem glideFarThreshold_ge_one {α:ℝ}(hα₁:α<1):1≤glideFarThreshold α:=by
  unfold glideFarThreshold
  linarith [Real.one_le_rpow (by norm_num : (1:ℝ)≤4) (show 0≤1-α by linarith)]

theorem glideScaled_far_bound {α a c A γ κ N t d:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hA:0<A)
    (hN:0<N)(ht:a≤t)(ht':t≤2*a)
    (hd:glideFarThreshold α*((glideRecurrenceM c N:ℝ)+1)≤|d|)
    (hDU:N^(1/2:ℝ)≤glideLowBand α a c N*N)
    (hUV:glideLowBand α a c N*N≤A*N)(hVE:2*(A*N)≤N^2)
    (hW:∀x∈Icc (N^(1/2:ℝ)) (N^2),actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    ‖glideScaledAngular α t γ κ (glideLowBand α a c N*N) (A*N) N d‖≤glideOuterError α γ κ N/|d|:=by
  let U:=glideLowBand α a c N*N
  let V:=A*N
  let D:=N^(1/2:ℝ)
  let E:=N^2
  let h:=glidePhysicalStep α N
  let lam:=h*|d|
  let g:=glideStationaryGap α
  let W:=glideOuterVariation (α/2) γ κ N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  have hD:0<D:=by unfold D;positivity
  have hU:0<U:=by unfold U glideLowBand;positivity
  have hV:0<V:=by unfold V;positivity
  have ht₀:0<t:=ha.trans_le ht
  have hd₀:0 < |d|:=(show 0<glideFarThreshold α*((glideRecurrenceM c N:ℝ)+1) by unfold glideFarThreshold;positivity).trans_le hd
  have hlam:0<lam:=by unfold lam;positivity
  have hg:0<g:=glideStationaryGap_pos hα₁
  have hg₁:g≤1:=min_le_left _ _
  have hUE:U≤2*V:=by linarith
  have hPos:=glideOuterBranch_bound (U:=U) (V:=V) (s:=α/2) hα hα₁ ht₀ (by positivity) hD hDU hUE hVE (show 0<g*lam by positivity) hW
    (X:=lam) (fun x hx=>by
      have hx₀:0<x:=hU.trans_le hx.1
      have hP:0≤t*α*x^(α-1):=by positivity
      unfold glideAngularSlope
      rw [abs_of_nonneg (by linarith only [hP,hlam.le])]
      linarith [mul_le_of_le_one_left hlam.le hg₁])
  have hNeg:=glideOuterBranch_bound (U:=U) (V:=V) (s:=α/2) hα hα₁ ht₀ (by positivity) hD hDU hUE hVE (show 0<g*lam/2 by positivity) hW
    (X:=-lam) (fun x hx=>by
      have H:=glideFarSlope hα hα₁ ha hN ht ht' hd hx.1
      exact (by linarith [mul_le_of_le_one_left hlam.le hg₁] : g*lam/2≤lam/2).trans H)
  change ‖((h/(2*Real.pi):ℝ):ℂ)*(glideAngularIntegral α t lam (α/2) γ κ U V N U (2*V)+glideAngularIntegral α t (-lam) (α/2) γ κ U V N U (2*V))‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _≤(h/(2*Real.pi))*(‖glideAngularIntegral α t lam (α/2) γ κ U V N U (2*V)‖+‖glideAngularIntegral α t (-lam) (α/2) γ κ U V N U (2*V)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _≤(h/(2*Real.pi))*((4/(g*lam))*W+(4/(g*lam/2))*W):=
      mul_le_mul_of_nonneg_left (add_le_add hPos hNeg) (by positivity)
    _=_:=by unfold lam g W glideOuterError;field_simp [hh.ne',hg.ne',hd₀.ne',Real.pi_ne_zero] <;> ring

end
end R532
