module
public import R532.ActualDiagonalGoodTimeSum
public import R532.ActualScaleInterpolation
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalL2_enorm_eq (f:ActualL2):eLpNorm' (f:ℝ→ℂ) 2 volume=ENNReal.ofReal ‖f‖:=by
  calc
    _=eLpNorm (f:ℝ→ℂ) 2 volume:=by
      rw[←actualNorm_finite volume (Lp.aestronglyMeasurable _) (by norm_num:0<(2:ℝ))];norm_num
    _=‖f‖ₑ:=(Lp.eNorm_def f).symm
    _=ENNReal.ofReal ‖f‖:=(ofReal_norm f).symm

theorem diagonal_good_interp_scalar {α p p₀ r r₀ θ N l C J z:ℝ}
    (hpr:p.HolderConjugate r)(hp₀r₀:p₀.HolderConjugate r₀)
    (hθ:0<θ)(hθ1:θ<1)(hRel:r⁻¹=θ/2+(1-θ)/r₀)
    (hN:0<N)(hl:0<l)(hC:0≤C)(hJ:0≤J)(hz:0≤z)
    (u:ActualL2)
    (h₂:‖u‖/(N^(α/4)*Real.sqrt l)≤C*z)
    (h₁:eLpNorm' ((N^(-α/(2*p₀)))•(u:ℝ→ℂ)) r₀ volume≤ENNReal.ofReal (J*l^(1/r₀))):
    eLpNorm' ((N^(-α/(2*p)))•(u:ℝ→ℂ)) r volume≤ENNReal.ofReal (C^θ*J^(1-θ)*l^(1/r)*z^θ):=by
  let s:=α/(2*p)
  let s₁:=α/(2*p₀)
  let f:ℝ→ℂ:=N^(-s)•(u:ℝ→ℂ)
  have hp:=hpr.pos
  have hp₀:=hp₀r₀.pos
  have hr:=hpr.symm.pos
  have hr₀:=hp₀r₀.symm.pos
  have hpr':p⁻¹+r⁻¹=1:=hpr.inv_add_inv_eq_one
  have hp₀r₀':p₀⁻¹+r₀⁻¹=1:=hp₀r₀.inv_add_inv_eq_one
  have hA:s=θ*(α/4)+(1-θ)*s₁:=by
    unfold s s₁
    have H:p⁻¹=θ/2+(1-θ)*p₀⁻¹:=by
      calc
        p⁻¹=1-r⁻¹:=by linarith only[hpr']
        _=1-(θ/2+(1-θ)*r₀⁻¹):=by rw[hRel,div_eq_mul_inv (1-θ)]
        _=θ/2+(1-θ)*(1-r₀⁻¹):=by ring
        _=_:=by rw[show 1-r₀⁻¹=p₀⁻¹ by linarith only[hp₀r₀']]
    -- use linearity of smoothness in reciprocal p
    calc
      α/(2*p)=α/2*p⁻¹:=by ring
      _=_:=by rw[H];ring
  have hf:AEStronglyMeasurable f volume:=(Lp.aestronglyMeasurable u).const_smul _
  have hn₀:eLpNorm' ((N^(s-α/4))•f) 2 volume≤ENNReal.ofReal (C*l^(1/2:ℝ)*z):=by
    unfold f
    rw[smul_smul,←Real.rpow_add hN,show s-α/4+ -s= -α/4 by ring,
      eLpNorm'_const_smul (N^(-α/4):ℝ) (by norm_num),diagonalL2_enorm_eq,
      ←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN.le _),
      ←ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
    apply ENNReal.ofReal_le_ofReal
    have HH:‖u‖≤C*z*(N^(α/4)*Real.sqrt l):=(div_le_iff₀ (by positivity)).mp h₂
    refine (mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg hN.le _)).trans_eq ?_
    rw[show N^(-α/4)=N^(-(α/4)) by congr 1;ring]
    rw[←mul_assoc,show N^(-(α/4))*(C*z)=C*z*N^(-(α/4)) by ring,mul_assoc,
      ←mul_assoc (N^(-(α/4))),←Real.rpow_add hN,neg_add_cancel,Real.rpow_zero,one_mul,Real.sqrt_eq_rpow]
    ring
  have hn₁:eLpNorm' ((N^(s-s₁))•f) r₀ volume≤ENNReal.ofReal (J*l^(1/r₀)):=by
    unfold f
    rw[smul_smul,←Real.rpow_add hN,show s-s₁+ -s= -s₁ by ring]
    simpa only[s₁,neg_div] using h₁
  have H:=actualNorm_scaled_interpolation volume hf hr hr₀ hθ hθ1 hRel hN hl hC hJ hz hA hn₀ hn₁
  rw[show θ*(1/2)+(1-θ)*(1/r₀)=1/r by rw[one_div r, hRel];ring] at H
  simpa only[f,s,neg_div] using H

end
end R532
