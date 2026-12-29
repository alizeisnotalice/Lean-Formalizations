module
public import R532.Gliding.HarmonicJitter
public import R532.Gliding.EndpointKernelBounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem glideJitterDistance_medium_sum {m:ℕ}{F:ℝ}(hF:0≤F){n:ℤ}{y:ℝ}{Z:ℤ→ℝ}
    (I:Finset ℤ)(hy:y∈Set.Icc (1/4:ℝ) (3/4))(hZ:∀i:ℤ,Z i∈glideJitterInterval)
    (hI:∀i∈I,i∉glideJitterOffsets m n ∧ glideJitterDistance n i y Z≤F*((m:ℝ)+1)):
    ∑i∈I,(glideJitterDistance n i y Z)⁻¹≤16*(32*F+1):=by
  let T:=⌊16*F*((m:ℝ)+1)⌋₊
  have hT₀:0≤16*F*((m:ℝ)+1):=by positivity
  have hSub:I⊆glideJitterOffsets T n:=by
    intro i hi
    rw [glideJitterOffsets_iff]
    have hD:=glideJitterDistance_bounds (n:=n) hy (hZ i)
    exact Nat.le_floor (by linarith only [hD.2.1,(hI i hi).2])
  have hCount:(I.card:ℝ)≤(32*F+1)*((m:ℝ)+1):=by
    have H: (I.card:ℝ)≤(glideJitterOffsets T n).card:=by exact_mod_cast Finset.card_le_card hSub
    rw [glideJitterOffsets_card] at H
    push_cast at H
    have hT:=Nat.floor_le hT₀
    change (T:ℝ)≤_ at hT
    nlinarith [show 0≤(m:ℝ) by positivity]
  have hPoint:∀i∈I,(glideJitterDistance n i y Z)⁻¹≤16/((m:ℝ)+1):=by
    intro i hi
    have hm: m<(i-n).natAbs:=lt_of_not_ge (fun h=>(hI i hi).1 (glideJitterOffsets_iff.mpr h))
    have hm':(m:ℝ)≤(i-n).natAbs:=by exact_mod_cast hm.le
    have hD:=glideJitterDistance_bounds (n:=n) hy (hZ i)
    have H:((m:ℝ)+1)/16≤glideJitterDistance n i y Z:=by linarith
    rw [← inv_div]
    exact inv_anti₀ (by positivity) H
  calc
    _≤∑_i∈I,16/((m:ℝ)+1):=Finset.sum_le_sum hPoint
    _=(I.card:ℝ)*(16/((m:ℝ)+1)):=by simp
    _≤((32*F+1)*((m:ℝ)+1))*(16/((m:ℝ)+1)):=mul_le_mul_of_nonneg_right hCount (by positivity)
    _=_:=by field_simp

theorem glideJitterOffsets_subset_centers {B h:ℝ}{m:ℕ}{n:ℤ}(hB:1≤B)(hh:0<h)
    (hn:|h*(n:ℝ)|≤B)(hm:h*m≤1):
    glideJitterOffsets m n⊆glideCenters B h:=by
  intro i hi
  have H:=glideJitterOffsets_bound hi
  have H':|(i:ℝ)-(n:ℝ)|≤(m:ℝ):=by exact_mod_cast H
  apply (glideCenters_mem hB hh i).mpr
  rw [show h*(i:ℝ)=h*(n:ℝ)+h*((i:ℝ)-(n:ℝ)) by ring]
  have h₁:=abs_add_le (h*(n:ℝ)) (h*((i:ℝ)-(n:ℝ)))
  rw [abs_mul h ((i:ℝ)-(n:ℝ)),abs_of_pos hh] at h₁
  linarith [mul_le_mul_of_nonneg_left H' hh.le]

theorem glideCenterDistance_large {α B:ℝ}(hα:0<α)(hα₁:α<1)(hB:1≤B):
    ∀ᶠ N:ℝ in atTop,∀n i:ℤ,|glidePhysicalStep α N*(n:ℝ)|≤B→
      i∈glideCenters B (glidePhysicalStep α N)→(i-n).natAbs≤⌊N^2⌋₊:=by
  filter_upwards [eventually_ge_atTop (2*B+2),eventually_ge_atTop (1:ℝ)] with N hN hN₁
  have hN₀:0<N:=zero_lt_one.trans_le hN₁
  let h:=glidePhysicalStep α N
  have hh:0<h:=Real.rpow_pos_of_pos hN₀ _
  have hInv:h⁻¹=N^(1-α):=by unfold h glidePhysicalStep;rw [← Real.rpow_neg hN₀.le];congr 1;ring
  intro n i hn hi
  have hI:|h*(i:ℝ)|≤B+2:=(glideCenters_mem hB hh i).mp hi
  have hD:h*|((i-n:ℤ):ℝ)|≤2*B+2:=by
    rw [← abs_of_pos hh,← abs_mul,Int.cast_sub,mul_sub]
    exact (abs_sub_le _ _ _).trans (by rw [sub_zero,zero_sub,abs_neg];linarith)
  have H:|((i-n:ℤ):ℝ)|≤(2*B+2)/h:= (le_div_iff₀ hh).mpr (by linarith only [hD])
  have hp:N^(1-α)≤N:=by
    conv_rhs => rw [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hP:(2*B+2)/h≤N^2:=by
    rw [div_eq_mul_inv,hInv,pow_two]
    exact mul_le_mul hN hp (Real.rpow_nonneg hN₀.le _) (by positivity)
  apply Nat.le_floor
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact H.trans hP

theorem glideJitterDistance_far_sum {α B:ℝ}(hα:0<α)(hα₁:α<1)(hB:1≤B):
    ∀ᶠ N:ℝ in atTop,∀n:ℤ,|glidePhysicalStep α N*(n:ℝ)|≤B→∀I:Finset ℤ,
      I⊆glideCenters B (glidePhysicalStep α N)→∀y∈Set.Icc (1/4:ℝ) (3/4),∀Z:ℤ→ℝ,
      (∀i,Z i∈glideJitterInterval)→∑i∈I,(glideJitterDistance n i y Z)⁻¹≤128*Real.log N:=by
  filter_upwards [glideCenterDistance_large hα hα₁ hB,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with N hDist hN hLog
  intro n hn I hI y hy Z hZ
  have H:=glideJitterDistance_harmonic_upper I hy hZ (fun i hi=>hDist n i hn (hI hi))
  have hBnd:(⌊N^2⌋₊:ℝ)+1≤N^3:=by
    have H:=Nat.floor_le (by positivity : 0≤N^2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg N),sq_nonneg (N-2)]
  have hL:=Real.log_le_log (show 0<(⌊N^2⌋₊:ℝ)+1 by positivity) hBnd
  rw [Real.log_pow] at hL
  norm_num at hL
  linarith only [H,hL,hLog]

end
end R532
