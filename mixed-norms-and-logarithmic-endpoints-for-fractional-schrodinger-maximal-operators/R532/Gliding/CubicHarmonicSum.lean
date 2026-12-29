module
public import R532.Gliding.CubicRawDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Asymptotics
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem cubicSeparated_harmonic {ι:Type*}(I:Finset ι)(Y:ι→ℝ){r x:ℝ}(hr:0<r)
    (hSep:∀i ∈ I, ∀j ∈ I, i ≠ j → r ≤ |Y i-Y j|)(K:ℕ)(hK:∀i∈I,⌊|x-Y i| /r⌋₊≤K):
    ∑i∈I,(1+|x-Y i| /r)⁻¹≤2*(1+Real.log ((K:ℝ)+1)):=by
  have H:=cubicSeparated_power_sum_le_range I Y hr (D:=0) le_rfl hSep (fun _ _=>abs_nonneg _) K 1 (by simpa only [sub_zero] using hK)
  simp only [pow_one,zero_div,add_zero] at H
  have hSum:∑k∈Finset.range (K+1),(1+(k:ℝ))⁻¹=(harmonic (K+1):ℝ):=by
    simp [harmonic,add_comm]
  rw [hSum] at H
  exact H.trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_one] using harmonic_le_one_add_log (K+1)) (by norm_num))

theorem cubicSeparated_harmonic_scale {α a B:ℝ}(hα:0<α)(ha:0<a)(hB:1≤B):
    ∀ᶠ N:ℝ in atTop,∀{ι:Type*}(I:Finset ι)(Y:ι→ℝ)(x:ℝ),|x|≤B+1→
      (∀i∈I,|Y i|≤B)→
      (∀i ∈ I,∀j ∈ I,i≠j→cubicPacketR α a N≤ |Y i-Y j|)→
      ∑i∈I,(1+|x-Y i| /cubicPacketR α a N)⁻¹≤6*Real.log N:=by
  filter_upwards [(cubicPacketLambda_tends hα ha).eventually_ge_atTop 1,eventually_ge_atTop (2*B+3),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with N hlam hN hLog
  have hN₀:0<N:=by linarith
  let r:=cubicPacketR α a N
  have hr:0<r:=by unfold r cubicPacketR;positivity [cubicPacketLambda_pos (α:=α) ha hN₀]
  have hrInv:r⁻¹≤N:=by
    unfold r cubicPacketR
    rw [inv_div]
    exact div_le_self hN₀.le (one_le_pow₀ hlam)
  intro ι I Y x hx hY hSep
  have hK:∀i∈I,⌊|x-Y i| /r⌋₊≤⌊(2*B+1)*N⌋₊:=by
    intro i hi
    have H:|x-Y i|≤2*B+1:=(abs_sub x (Y i)).trans (by linarith [hY i hi])
    exact Nat.floor_mono (by rw [div_eq_mul_inv];exact mul_le_mul H hrInv (by positivity) (by positivity))
  have H:=cubicSeparated_harmonic I Y hr hSep _ hK
  have hF:(⌊(2*B+1)*N⌋₊:ℝ)+1≤N^2:=by
    have H:=Nat.floor_le (by positivity : 0≤(2*B+1)*N)
    nlinarith [mul_le_mul_of_nonneg_right hN hN₀.le]
  have hL:=Real.log_le_log (show 0<(⌊(2*B+1)*N⌋₊:ℝ)+1 by positivity) hF
  rw [Real.log_pow] at hL;norm_num at hL
  linarith only [H,hL,hLog]

theorem cubicSeparated_exclusion_bound {r d:ℝ}(hr:0<r)(hd:r/2≤d):
    r/d≤3*(1+d/r)⁻¹:=by
  have hd₀:0<d:=(half_pos hr).trans_le hd
  have H:0<1+d/r:=by positivity
  apply (div_le_iff₀ hd₀).mpr
  have h': (3:ℝ)/(1+d/r)*d≥r:=by
    rw [div_mul_eq_mul_div,ge_iff_le]
    apply (le_div_iff₀ H).mpr
    rw [mul_add,mul_one,show r*(d/r)=d by field_simp]
    linarith
  simpa only [div_eq_mul_inv] using h'

theorem cubicLogLambda_small {α a:ℝ}(hα:0<α)(ha:0<a):
    Tendsto (fun N:ℝ=>Real.log N/Real.sqrt (cubicPacketLambda α a N)) atTop (𝓝 0):=by
  have H:=(isLittleO_log_rpow_rpow_atTop 1 (s:=α/6) (by positivity)).tendsto_div_nhds_zero
  have H':Tendsto (fun N:ℝ=>a^(-1/6:ℝ)*(Real.log N/N^(α/6))) atTop (𝓝 0):=by simpa only [Real.rpow_one,mul_zero] using H.const_mul (a^(-1/6:ℝ))
  refine H'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  rw [← cubicPacket_sqrt_scale (α:=α) ha hN]
  field_simp [(Real.rpow_pos_of_pos hN (α/6)).ne',(Real.sqrt_pos.mpr (cubicPacketLambda_pos (α:=α) ha hN)).ne']

end
end R532
