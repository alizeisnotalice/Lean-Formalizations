module
public import Gap.Recovery.Section8.M23MarkerSmallLimit
public import Gap.Recovery.Section8.ActualM23TransportMarkerSmall
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint Moving Selection Transport Comparison Heat
open scoped ENNReal Topology
theorem M23_fixed_small_uniform_algebra {c C M B₀ δ s d r L D:ℝ}(hc:0<c)(hcc:c≤C)(hs:0<s)(hM:0≤M)(hδ:0<δ)(hd:0≤d)(hD:0≤D)
    (hr:r∈Ioc 0 1)(K:ℝ≥0∞):
    ENNReal.ofReal M*(2*(ENNReal.ofReal (M20NearConstant c C r L/s)*ENNReal.ofReal d+
        ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*gainExponent))*K))+
        ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (D*(d/s))≤
    ENNReal.ofReal (2*M*M20NearConstant c C 1 L+4*δ*B₀^2*D)*ENNReal.ofReal (d/s)+
      ENNReal.ofReal (2*M*residence c C)*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K:=by
  have hC:=hc.trans_le hcc
  have hRes:=residence_nonneg hc hcc
  have hExp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hMC:0≤massConstant (C*Real.exp L):=by unfold massConstant;positivity
  have hTr:0≤transportConstant C:=by unfold transportConstant massConstant;positivity
  have hR:0≤r^Comparison.gainExponent:=Real.rpow_nonneg hr.1.le _
  have hR₁:r^Comparison.gainExponent≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold Comparison.gainExponent;norm_num)
  have hR₂:r^(2*Comparison.gainExponent)≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold Comparison.gainExponent;norm_num)
  let J:=M20NearConstant c C 1 L
  have hJ:0≤J:=by unfold J M20NearConstant;rw [Real.one_rpow];positivity
  have hA:M20NearConstant c C r L/s≤J/s:=by
    apply div_le_div_of_nonneg_right _ hs.le
    unfold J M20NearConstant;rw [Real.one_rpow]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_nonneg _) hRes)
    apply div_le_div_of_nonneg_right _ hExp.le
    exact mul_le_mul_of_nonneg_left hR₁ (mul_nonneg (by norm_num) hMC)
  have hB:transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*gainExponent)≤transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C):=
    mul_le_of_le_one_right (mul_nonneg hTr (mul_nonneg (Real.exp_nonneg _) hRes)) hR₂
  refine (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)))) le_rfl).trans_eq ?_
  have hE:0≤4*δ*B₀^2:=mul_nonneg (mul_nonneg (by norm_num) hδ.le) (sq_nonneg _)
  have hds:0≤d/s:=div_nonneg hd hs.le
  have hA₁:ENNReal.ofReal M*(2*ENNReal.ofReal (J/s)*ENNReal.ofReal d)=ENNReal.ofReal (2*M*J*(d/s)):=by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (div_nonneg hJ hs.le)),←ENNReal.ofReal_mul hM]
    congr 1;ring
  have hA₂:ENNReal.ofReal M*(2*(ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C))*K))=
      ENNReal.ofReal (2*M*residence c C)*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K:=by
    rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (mul_nonneg hM (by norm_num)),←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hM) hRes)]
    congr 1;congr 1;ring
  have hA₃:ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (D*(d/s))=ENNReal.ofReal (4*δ*B₀^2*D*(d/s)):=by
    rw [←ENNReal.ofReal_mul hE];congr 1;ring
  rw [mul_add,mul_add,←mul_assoc 2,hA₁,hA₂,hA₃,add_right_comm]
  have h1:0≤2*M*J:=mul_nonneg (mul_nonneg (by norm_num) hM) hJ
  have h2:0≤4*δ*B₀^2*D:=mul_nonneg hE hD
  rw [←ENNReal.ofReal_add (mul_nonneg h1 hds) (mul_nonneg h2 hds),←ENNReal.ofReal_mul (add_nonneg h1 h2)]
  congr 1;congr 1;ring
end YauGap.Recovery
