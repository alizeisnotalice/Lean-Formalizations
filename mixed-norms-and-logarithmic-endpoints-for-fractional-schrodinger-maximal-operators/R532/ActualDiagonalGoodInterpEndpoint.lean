module
public import R532.ActualDiagonalCellSplit
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section

theorem diagonal_good_interp_endpoint {α p p₀ r r₀ θ N l C J z:ℝ}
    (hpr:p.HolderConjugate r)(hp₀r₀:p₀.HolderConjugate r₀)
    (hθ:0<θ)(hθ1:θ≤1)(hRel:r⁻¹=θ/2+(1-θ)/r₀)
    (hN:0<N)(hl:0<l)(hC:0≤C)(hJ:0≤J)(hz:0≤z)
    (u:ActualL2)
    (h₂:‖u‖/(N^(α/4)*Real.sqrt l)≤C*z)
    (h₁:eLpNorm' ((N^(-α/(2*p₀)))•(u:ℝ→ℂ)) r₀ volume≤ENNReal.ofReal (J*l^(1/r₀))):
    eLpNorm' ((N^(-α/(2*p)))•(u:ℝ→ℂ)) r volume≤ENNReal.ofReal (C^θ*J^(1-θ)*l^(1/r)*z^θ):=by
  rcases lt_or_eq_of_le hθ1 with h|h
  · exact diagonal_good_interp_scalar hpr hp₀r₀ hθ h hRel hN hl hC hJ hz u h₂ h₁
  subst θ
  have hr:r=2:=by
    norm_num at hRel
    have H:=hpr.symm.pos
    field_simp at hRel
    linarith
  have hp:p=2:=by
    have H:=hpr.inv_add_inv_eq_one
    rw[hr] at H
    have hp0:=hpr.pos
    field_simp at H
    linarith
  subst r
  subst p
  rw[show -α/(2*2) = -(α/4) by ring,eLpNorm'_const_smul (N^(-(α/4)):ℝ) (by norm_num),diagonalL2_enorm_eq,
    ←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
  apply ENNReal.ofReal_le_ofReal
  have HH:‖u‖≤C*z*(N^(α/4)*Real.sqrt l):=(div_le_iff₀ (by positivity)).mp h₂
  refine (mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg hN.le _)).trans_eq ?_
  rw[show N^(-(α/4))*(C*z*(N^(α/4)*Real.sqrt l))=(N^(-(α/4))*N^(α/4))*(C*z*Real.sqrt l) by ring,
    ←Real.rpow_add hN,neg_add_cancel,Real.rpow_zero,one_mul,Real.sqrt_eq_rpow]
  norm_num
  ring

theorem diagonal_good_theta {p r:ℝ}(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r):
    ∃p₀ r₀ θ:ℝ,p<p₀∧p₀<3∧p₀.HolderConjugate r₀∧0<θ∧θ≤1∧r⁻¹=θ/2+(1-θ)/r₀:=by
  let p₀:ℝ:=(p+3)/2
  have hp₀:p<p₀:=by dsimp[p₀];linarith
  have hp₀3:p₀<3:=by dsimp[p₀];linarith
  have hp₀1:1<p₀:=by linarith
  let r₀:=p₀/(p₀-1)
  have hpr₀:p₀.HolderConjugate r₀:=Real.holderConjugate_iff.mpr ⟨hp₀1,by unfold r₀;field_simp;ring⟩
  have hR:r⁻¹≤r₀⁻¹:=by
    have h1:=hpr.inv_add_inv_eq_one
    have h2:=hpr₀.inv_add_inv_eq_one
    have hpInv:p₀⁻¹≤p⁻¹:=inv_anti₀ (by linarith) hp₀.le
    linarith
  have hR':r⁻¹<r₀⁻¹:=by
    have h1:=hpr.inv_add_inv_eq_one
    have h2:=hpr₀.inv_add_inv_eq_one
    have hpInv:p₀⁻¹<p⁻¹:=(inv_lt_inv₀ (by linarith) (by linarith)).mpr hp₀
    linarith
  have hHalf:1/2≤r⁻¹:=by
    have H:=hpr.inv_add_inv_eq_one
    have hi:p⁻¹≤(2:ℝ)⁻¹:=inv_anti₀ (by norm_num) hp
    norm_num at hi
    linarith
  let θ:ℝ:=(r₀⁻¹-r⁻¹)/(r₀⁻¹-1/2)
  have hDen:0<r₀⁻¹-1/2:=by linarith
  have hθ:0<θ:=div_pos (sub_pos.mpr hR') hDen
  have hθ1:θ≤1:=(div_le_one hDen).mpr (by linarith)
  refine ⟨p₀,r₀,θ,hp₀,hp₀3,hpr₀,hθ,hθ1,?_⟩
  have hEq:θ*(r₀⁻¹-1/2)=r₀⁻¹-r⁻¹:=div_mul_cancel₀ _ hDen.ne'
  rw[div_eq_mul_inv (1-θ)]
  nlinarith only[hEq]

end
end R532
