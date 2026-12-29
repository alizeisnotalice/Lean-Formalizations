module
public import R532.ActualDiagonalNearNorm
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalYoung_majorant (k:ℝ→ℝ≥0∞)(hk:Measurable k)(g:ℝ→ℂ)(hg:Measurable g)(F:ℝ→ℂ){r:ℝ}(hr:1<r)
    (hF:∀ᵐ y∂(volume:Measure ℝ),‖F y‖ₑ≤∫⁻x,k (y-x)*‖g x‖ₑ):
    eLpNorm' F r volume^r≤(∫⁻x,k x)^r*(eLpNorm' g r volume)^r:=by
  let G:=fun x=>‖g x‖ₑ
  let A:=∫⁻x,k x
  have hG:Measurable G:=hg.eNorm
  have hkp(y:ℝ):Measurable (fun x=>k (y-x)):=hk.comp (by fun_prop)
  have htrans(y:ℝ):(∫⁻x,k (y-x))=A:=((volume:Measure ℝ).measurePreserving_sub_left y).lintegral_comp hk
  have hpoint:∀ᵐ y∂(volume:Measure ℝ),‖F y‖ₑ^r≤A^(r-1)*(∫⁻x,k (y-x)*(G x)^r):=by
    filter_upwards[hF] with y hy
    exact (ENNReal.rpow_le_rpow hy (by linarith:0≤r)).trans
      (by simpa only[htrans] using weighted_lintegral_power volume (hkp y) hG hr)
  simp_rw[diagonal_eLpNorm_rpow (by linarith:0<r)]
  calc
    _≤∫⁻y,A^(r-1)*(∫⁻x,k (y-x)*(G x)^r):=lintegral_mono_ae hpoint
    _=A^(r-1)*(∫⁻y,∫⁻x,k (y-x)*(G x)^r):=by
      apply lintegral_const_mul''
      exact (Measurable.lintegral_prod_right' (ν:=volume)
        ((hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hG.pow_const r).comp measurable_snd))).aemeasurable
    _=A^(r-1)*(∫⁻x,∫⁻y,k (y-x)*(G x)^r):=by
      rw[lintegral_lintegral_swap ((hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hG.pow_const r).comp measurable_snd)).aemeasurable]
    _=A^(r-1)*(∫⁻x,A*(G x)^r):=by
      congr 1
      apply lintegral_congr
      intro x
      have he:(∫⁻y,k (y-x)*G x^r)=(∫⁻y,k (y-x))*G x^r:=lintegral_mul_const _ (hk.comp (by fun_prop:Measurable (fun y:ℝ=>y-x)))
      rw[he]
      have ht:MeasurePreserving (fun y:ℝ=>y-x) volume volume:=by simpa[sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-x)
      exact congrArg (fun a=>a*(G x)^r) (ht.lintegral_comp hk)
    _=A^(r-1)*(A*(∫⁻x,(G x)^r)):=congrArg (fun z=>A^(r-1)*z) (lintegral_const_mul A (hG.pow_const r))
    _=_:=by
      have he:A^(r-1)*A=A^r:=by
        calc
          _=A^(r-1)*A^(1:ℝ):=by rw[ENNReal.rpow_one]
          _=A^(r-1+1):=(ENNReal.rpow_add_of_nonneg _ _ (by linarith:0≤r-1) (by norm_num)).symm
          _=_:=by ring_nf
      rw[←mul_assoc,he]

theorem diagonalFarMajorant_row {α N l M:ℝ}(hα:0<α)(hN:0<N)(hl:0<l)(hM:0≤M)
    (hScale:1≤N^(1-α)*l):
    (∫⁻y,ENNReal.ofReal ((M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l 0 y))≤
      ENNReal.ofReal (M*(∫z,diagonalSoftTimeWeightBase z)*N^(-α)):=by
  rw[diagonalFar_weight_integral hM hN hl]
  apply ENNReal.ofReal_le_ofReal
  have hJ:0≤∫z,diagonalSoftTimeWeightBase z:=integral_nonneg fun z=>diagonalSoftTimeWeight_nonneg (by norm_num) 0 z
  have hD:(N*l)⁻¹≤N^(-α):=by
    have H:N^α≤N*l:=by
      have HH:=mul_le_mul_of_nonneg_left hScale (Real.rpow_nonneg hN.le α)
      rw[mul_one,←mul_assoc,←Real.rpow_add hN,show α+(1-α)=1 by ring,Real.rpow_one] at HH
      exact HH
    rw[Real.rpow_neg hN.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN _) H
  calc
    _=M*(∫z,diagonalSoftTimeWeightBase z)*(N*l)⁻¹:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hD (by positivity)

end
end R532
