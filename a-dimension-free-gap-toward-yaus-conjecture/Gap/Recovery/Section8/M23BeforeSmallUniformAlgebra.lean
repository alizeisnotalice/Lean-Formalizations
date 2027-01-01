module
public import Gap.Recovery.Section8.M23MarkerSmallLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Transport Comparison Heat
open scoped ENNReal Topology
theorem M23_before_small_uniform_algebra {C M B₀ δ s d r L:ℝ}(hs:0<s)(hC:0<C)(hM:0≤M)(hδ:0<δ)(hd:0≤d)
    (hr:r∈Ioc 0 1)(K:ℝ≥0∞):
    ENNReal.ofReal M*(ENNReal.ofReal (4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))/s)*ENNReal.ofReal d+
        ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent))*K)+
      ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (4/s)*ENNReal.ofReal d≤
    ENNReal.ofReal (M*(4*massConstant (C*Real.exp L)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal (d/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K:=by
  have hExp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hMC:0≤massConstant (C*Real.exp L):=by unfold massConstant;positivity
  have hTr:0≤transportConstant C:=by unfold transportConstant massConstant;positivity
  have hR:0≤r^Comparison.gainExponent:=Real.rpow_nonneg hr.1.le _
  have hR₁:r^Comparison.gainExponent≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold Comparison.gainExponent;norm_num)
  have hR₂:r^(2*Comparison.gainExponent)≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold Comparison.gainExponent;norm_num)
  let J:=4*massConstant (C*Real.exp L)/(1-Real.exp (-1))
  have hJ:0≤J:=div_nonneg (mul_nonneg (by norm_num) hMC) hExp.le
  have hA:4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))/s≤J/s:=by
    apply div_le_div_of_nonneg_right _ hs.le
    apply div_le_div_of_nonneg_right _ hExp.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₁ (mul_nonneg (by norm_num:0≤(4:ℝ)) hMC)
  have hB:transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent)≤transportConstant C*Real.exp (-(Comparison.rate*L^2)):=mul_le_of_le_one_right (mul_nonneg hTr (Real.exp_nonneg _)) hR₂
  refine (add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl))) le_rfl).trans_eq ?_
  have hD:0≤d/s:=div_nonneg hd hs.le
  have hE:0≤4*δ*B₀^2:=mul_nonneg (mul_nonneg (by norm_num) hδ.le) (sq_nonneg _)
  have h₁:ENNReal.ofReal M*(ENNReal.ofReal (J/s)*ENNReal.ofReal d)=ENNReal.ofReal (M*J*(d/s)):=by
    rw [←mul_assoc,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (mul_nonneg hM (div_nonneg hJ hs.le))]
    congr 1;ring
  have h₂:ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (4/s)*ENNReal.ofReal d=ENNReal.ofReal (16*δ*B₀^2*(d/s)):=by
    rw [←ENNReal.ofReal_mul hE,←ENNReal.ofReal_mul (mul_nonneg hE (div_nonneg (by norm_num) hs.le))]
    congr 1;ring
  have h₃:ENNReal.ofReal M*(ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K)=
      ENNReal.ofReal (M*(transportConstant C*Real.exp (-(Comparison.rate*L^2))))*K:=by rw [←mul_assoc,←ENNReal.ofReal_mul hM]
  have h16:0≤16*δ*B₀^2:=mul_nonneg (mul_nonneg (by norm_num) hδ.le) (sq_nonneg _)
  have h₄:ENNReal.ofReal (M*J*(d/s))+ENNReal.ofReal (16*δ*B₀^2*(d/s))=ENNReal.ofReal (M*J+16*δ*B₀^2)*ENNReal.ofReal (d/s):=by
    rw [←ENNReal.ofReal_add (mul_nonneg (mul_nonneg hM hJ) hD) (mul_nonneg h16 hD),←ENNReal.ofReal_mul (add_nonneg (mul_nonneg hM hJ) h16)]
    congr 1;ring
  rw [mul_add,h₁,h₂,h₃,add_right_comm,h₄]
  rw [←ENNReal.ofReal_mul hM]
end YauGap.Recovery
