module
public import R532.ActualLogWeightDerivative

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualWeightLogDifference (j:ℕ)(N x:ℝ):ℝ:=
  Real.log (actualLogLevel j (N*(1+x)))-
    (if j=0 then Real.log (max 1 N) else Real.log (actualLogLevel j N))

def actualWeightLogAmplitude (s γ κ τ N x:ℝ):ℝ:=
  -s*actualWeightLogDifference 0 N x-γ*actualWeightLogDifference 1 N x-
    κ*actualWeightLogDifference 2 N x-τ*actualWeightLogDifference 3 N x

def actualWeightAmplitude (s γ κ τ N x:ℝ):ℝ:=
  Real.exp (actualWeightLogAmplitude s γ κ τ N x)

theorem actualWeightLogDifference_smooth (j:ℕ)(N:ℝ):
    ContDiff ℝ ∞ (actualWeightLogDifference j N):=by
  unfold actualWeightLogDifference
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.log
  · exact (actualLogLevel_smooth j).comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  · exact fun x=>(actualLogLevel_pos j _).ne'

theorem actualWeightLogAmplitude_smooth (s γ κ τ N:ℝ):
    ContDiff ℝ ∞ (actualWeightLogAmplitude s γ κ τ N):=by
  unfold actualWeightLogAmplitude
  exact (((contDiff_const.mul (actualWeightLogDifference_smooth 0 N)).sub
    (contDiff_const.mul (actualWeightLogDifference_smooth 1 N))).sub
    (contDiff_const.mul (actualWeightLogDifference_smooth 2 N))).sub
    (contDiff_const.mul (actualWeightLogDifference_smooth 3 N))

theorem actualWeightAmplitude_smooth (s γ κ τ N:ℝ):
    ContDiff ℝ ∞ (actualWeightAmplitude s γ κ τ N):=
  (actualWeightLogAmplitude_smooth s γ κ τ N).exp

theorem actualWeightLogDifference_hasDeriv (j:ℕ)(N x:ℝ):
    HasDerivAt (actualWeightLogDifference j N)
      (N*(deriv (actualLogLevel j) (N*(1+x))/actualLogLevel j (N*(1+x)))) x:=by
  exact (actualLogLevel_scaled_log_hasDeriv j N x).sub_const _

theorem actualWeightLogDifference_deriv_bound (j:ℕ){N x:ℝ}(hN:0<N)(hx:x∈Icc (-1/4) (1/4)):
    |deriv (actualWeightLogDifference j N) x|≤2:=by
  rw [(actualWeightLogDifference_hasDeriv j N x).deriv]
  exact actualLogLevel_scaled_log_deriv_bound j hN hx

theorem actualWeightLogAmplitude_deriv_bound (s γ κ τ:ℝ){N x:ℝ}(hN:0<N)
    (hx:x∈Icc (-1/4) (1/4)):
    |deriv (actualWeightLogAmplitude s γ κ τ N) x|≤2*(|s|+|γ|+|κ|+|τ|):=by
  let d:=fun j=>deriv (actualWeightLogDifference j N) x
  have HD(j:ℕ):HasDerivAt (actualWeightLogDifference j N) (d j) x:=
    ((actualWeightLogDifference_smooth j N).differentiable (by simp) x).hasDerivAt
  have HE:HasDerivAt (actualWeightLogAmplitude s γ κ τ N)
      (-s*d 0-γ*d 1-κ*d 2-τ*d 3) x:=by
    rw [show actualWeightLogAmplitude s γ κ τ N =
      ((fun y=> -s*actualWeightLogDifference 0 N y) -
       (fun y=>γ*actualWeightLogDifference 1 N y)) -
       (fun y=>κ*actualWeightLogDifference 2 N y) -
       (fun y=>τ*actualWeightLogDifference 3 N y) from rfl]
    exact ((((HD 0).const_mul (-s)).sub ((HD 1).const_mul γ)).sub ((HD 2).const_mul κ)).sub ((HD 3).const_mul τ)
  rw [HE.deriv]
  have H(j:ℕ):|d j|≤2:=actualWeightLogDifference_deriv_bound j hN hx
  have hAbs (a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  calc
    _ ≤ |-s*d 0-γ*d 1-κ*d 2|+|τ*d 3| := hAbs _ _
    _ ≤ (|-s*d 0-γ*d 1|+|κ*d 2|)+|τ*d 3| :=
      add_le_add_left (hAbs _ _) _
    _ ≤ ((|-s*d 0|+|γ*d 1|)+|κ*d 2|)+|τ*d 3| :=
      add_le_add_left (add_le_add_left (hAbs _ _) _) _
    _ ≤ _ := by
      simp only [abs_mul,abs_neg]
      have h0:=mul_le_mul_of_nonneg_left (H 0) (abs_nonneg s)
      have h1:=mul_le_mul_of_nonneg_left (H 1) (abs_nonneg γ)
      have h2:=mul_le_mul_of_nonneg_left (H 2) (abs_nonneg κ)
      have h3:=mul_le_mul_of_nonneg_left (H 3) (abs_nonneg τ)
      linarith

theorem actualWeightLogAmplitude_zero_bound (s γ κ τ:ℝ){N:ℝ}(hN:1≤N):
    |actualWeightLogAmplitude s γ κ τ N 0|≤|s|:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hJ:0<actualJapanese N:=zero_lt_one.trans_le (actualJapanese_ge_one N)
  have hA:1≤actualJapanese N/N:=by
    apply (le_div_iff₀ hN0).2
    simpa using (le_abs_self N).trans (actualJapanese_abs_le N)
  have hB:actualJapanese N/N≤2:=by
    apply (div_le_iff₀ hN0).2
    unfold actualJapanese
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith only [sq_nonneg (N-1),mul_nonneg (sub_nonneg.mpr hN) (show 0≤N+1 by positivity)]
  have hLog:|Real.log (actualJapanese N/N)|≤1:=by
    have h1:=Real.log_nonneg hA
    rw [abs_of_nonneg h1]
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hA)).trans (by linarith)
  have hD:actualWeightLogDifference 0 N 0=Real.log (actualJapanese N/N):=by
    unfold actualWeightLogDifference
    simp only [add_zero,mul_one,if_pos rfl,max_eq_right hN]
    change Real.log (actualJapanese N)-Real.log N=_
    rw [Real.log_div hJ.ne' hN0.ne']
  have hz(j:ℕ)(hj:j≠0):actualWeightLogDifference j N 0=0:=by
    simp [actualWeightLogDifference,hj]
  unfold actualWeightLogAmplitude
  rw [hD,hz 1 (by decide),hz 2 (by decide),hz 3 (by decide)]
  simp only [mul_zero,sub_zero,abs_mul,abs_neg]
  simpa using mul_le_mul_of_nonneg_left hLog (abs_nonneg s)

theorem actualWeightLogAmplitude_bound (s γ κ τ:ℝ){N x:ℝ}(hN:1≤N)
    (hx:x∈Icc (-1/4) (1/4)):
    |actualWeightLogAmplitude s γ κ τ N x|≤2*(|s|+|γ|+|κ|+|τ|):=by
  let B:=actualWeightLogAmplitude s γ κ τ N
  let C:=2*(|s|+|γ|+|κ|+|τ|)
  have H:= (convex_Icc (-1/4:ℝ) (1/4)).norm_image_sub_le_of_norm_deriv_le
    (f:=B) (C:=C) (fun y _=>(actualWeightLogAmplitude_smooth s γ κ τ N).differentiable (by simp) y)
    (fun y hy=>by rw [Real.norm_eq_abs];exact actualWeightLogAmplitude_deriv_bound s γ κ τ (zero_lt_one.trans_le hN) hy)
    (show (0:ℝ)∈Icc (-1/4:ℝ) (1/4) by norm_num) hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at H
  have hxA:|x|≤1/4:=abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have HC:0≤C:=by dsimp[C];positivity
  have H':|B x-B 0|≤C*(1/4):=H.trans (mul_le_mul_of_nonneg_left hxA HC)
  have hZ:=actualWeightLogAmplitude_zero_bound s γ κ τ hN
  have hAbs:|B x|≤|B x-B 0|+|B 0|:=by
    simpa only [sub_add_cancel] using abs_add_le (B x-B 0) (B 0)
  change |B x|≤C
  have hC:|s|≤C/2:=by dsimp[C];linarith [abs_nonneg γ,abs_nonneg κ,abs_nonneg τ]
  linarith

end
end R532
