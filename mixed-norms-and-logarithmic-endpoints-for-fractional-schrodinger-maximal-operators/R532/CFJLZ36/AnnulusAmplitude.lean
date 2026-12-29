module
public import R532.Gliding.ShortTimeCutoffAmplitude
public import R532.ActualFractionalPhase
public import R532.ActualEndpointCommonEnvelope

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Function
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

def dyadicCutoff (x:ℝ):ℝ:=actualEndpointCutoff x-actualEndpointCutoff (2*x)

theorem dyadicCutoff_smooth:ContDiff ℝ ∞ dyadicCutoff:=
  actualEndpointCutoff_smooth.sub (actualEndpointCutoff_smooth.comp (contDiff_const.mul contDiff_id))

theorem dyadicCutoff_even (x:ℝ):dyadicCutoff (-x)=dyadicCutoff x:=by
  unfold dyadicCutoff
  rw [show 2*(-x)= -(2*x) by ring,actualEndpointCutoff_even,actualEndpointCutoff_even]

theorem dyadicCutoff_zero_small {x:ℝ}(hx:|x|≤1/2):dyadicCutoff x=0:=by
  unfold dyadicCutoff
  rw [actualEndpointCutoff_one x (by linarith),actualEndpointCutoff_one (2*x) (by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith),sub_self]

theorem dyadicCutoff_zero_large {x:ℝ}(hx:3< |x|):dyadicCutoff x=0:=by
  unfold dyadicCutoff
  rw [actualEndpointCutoff_zero x hx,actualEndpointCutoff_zero (2*x) (by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith),sub_self]

theorem dyadicCutoff_bound (x:ℝ):|dyadicCutoff x|≤1:=by
  unfold dyadicCutoff
  exact abs_le.mpr ⟨by linarith [actualEndpointCutoff_nonneg x,actualEndpointCutoff_le_one (2*x)],
    by linarith [actualEndpointCutoff_le_one x,actualEndpointCutoff_nonneg (2*x)]⟩

def annulusA (s N:ℝ)(x:ℝ):ℝ:=dyadicCutoff x*actualBesselWeight s 0 0 0 N x

theorem annulusA_smooth (s N:ℝ):ContDiff ℝ ∞ (annulusA s N):=
  dyadicCutoff_smooth.mul (actualBesselWeight_smooth s 0 0 0 N)

theorem annulusA_small (s N:ℝ):annulusA s N=ᶠ[𝓝 (1/4:ℝ)] fun _=>0:=by
  filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds (show |(1/4:ℝ)|<1/2 by norm_num)] with x hx
  simp [annulusA,dyadicCutoff_zero_small hx.le]

theorem annulusA_large (s N:ℝ):annulusA s N=ᶠ[𝓝 (4:ℝ)] fun _=>0:=by
  filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds (show (3:ℝ)< |(4:ℝ)| by norm_num)] with x hx
  simp [annulusA,dyadicCutoff_zero_large hx]

theorem annulusA_jet_bound {s:ℝ}(hs:0<s):
    ∃M>0,∀N≥1,∀x∈Icc (1/4:ℝ) 4,
      |annulusA s N x|≤M ∧ |deriv (annulusA s N) x|≤M ∧
        |deriv (deriv (annulusA s N)) x|≤M:=by
  obtain ⟨Q,hQ,hQB⟩:=actualTruncation_derivative_bounds dyadicCutoff dyadicCutoff_smooth (S:=4) (by norm_num)
    (fun x hx=>dyadicCutoff_zero_large (by linarith))
  have he:actualTruncation dyadicCutoff 1=dyadicCutoff:=by funext x;simp [actualTruncation]
  obtain ⟨D,hD,hDD⟩:=shortScaledAmplitude_second s 0
  let B:ℝ:=(1/4:ℝ)^(-s)
  have hB:0<B:=Real.rpow_pos_of_pos (by norm_num) _
  let M:=Q*B*(1+12*s+16*D)
  have hM:0<M:=by dsimp [M];positivity
  refine ⟨M,hM,?_⟩
  intro N hN x hx
  have hx0:0<x:=(by norm_num:0<(1/4:ℝ)).trans_le hx.1
  let W:=actualBesselWeight s 0 0 0 N
  have hW:0<W x:=actualBesselWeight_pos s 0 0 0 N x
  have hWB:W x≤B:=by
    dsimp [W,B]
    rw [actualBesselWeight_exact s 0 0 0 hN]
    have H:= (actualBesselWeight_power_bound hs hN hx0).1.trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num:0<(1/4:ℝ)) hx.1 (neg_nonpos.mpr hs.le))
    simpa [actualLogWeight] using H
  have hW1:=actualBesselWeight_deriv_bound s 0 0 0 (N:=N) (y:=x) (zero_lt_one.trans_le hN) hx0
  simp only [abs_of_pos hs,abs_zero,add_zero] at hW1
  have hW2:=hDD N hN x hx0
  have hW1':|deriv W x|≤4*B*s:=by
    refine hW1.trans ?_
    apply (div_le_iff₀ hx0).2
    have H:=mul_le_mul_of_nonneg_right hWB hs.le
    have H':=mul_le_mul_of_nonneg_left hx.1 (show 0≤4*B*s by positivity)
    linarith
  have hW2':|deriv (deriv W) x|≤16*D*B:=by
    refine hW2.trans ?_
    apply (div_le_iff₀ (sq_pos_of_pos hx0)).2
    have H:=mul_le_mul_of_nonneg_left hWB hD.le
    have H':=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num:0≤(1/4:ℝ)) hx.1 2) (show 0≤16*D*B by positivity)
    linarith
  have H:=hQB 1 le_rfl x
  rw [he] at H
  have hF:=dyadicCutoff_smooth
  have hG:=actualBesselWeight_smooth s 0 0 0 N
  have hD₀:|annulusA s N x|≤Q*B:=by
    rw [annulusA,abs_mul,abs_of_pos hW]
    exact mul_le_mul H.1 hWB hW.le hQ.le
  have hD₁:|deriv (annulusA s N) x|≤Q*B+Q*(4*B*s):=by
    change |deriv (dyadicCutoff*W) x|≤_
    rw [actualSmoothMul_deriv _ _ hF hG]
    change |deriv dyadicCutoff x*W x+dyadicCutoff x*deriv W x|≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hW]
    exact add_le_add (mul_le_mul H.2.1 hWB hW.le hQ.le)
      (mul_le_mul H.1 hW1' (abs_nonneg _) hQ.le)
  have hD₂:|deriv (deriv (annulusA s N)) x|≤Q*B+2*Q*(4*B*s)+Q*(16*D*B):=by
    change |deriv (deriv (dyadicCutoff*W)) x|≤_
    rw [actualSmoothMul_second _ _ hF hG]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hW,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact add_le_add (add_le_add (mul_le_mul H.2.2.1 hWB hW.le hQ.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left H.2.1 (by norm_num)) hW1' (abs_nonneg _) (by positivity)))
      (mul_le_mul H.1 hW2' (abs_nonneg _) hQ.le)
  dsimp [M]
  exact ⟨hD₀.trans (by nlinarith [mul_nonneg (mul_nonneg hQ.le hB.le) hs.le,mul_nonneg (mul_nonneg hQ.le hB.le) hD.le]),
    hD₁.trans (by nlinarith [mul_nonneg (mul_nonneg hQ.le hB.le) hs.le,mul_nonneg (mul_nonneg hQ.le hB.le) hD.le]),
    hD₂.trans (by nlinarith [mul_nonneg (mul_nonneg hQ.le hB.le) hs.le])⟩

end
end R532.CFJLZ36
