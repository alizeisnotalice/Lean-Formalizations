module
public import R587.ActualCircleBallNorms
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem physicalToeplitzMatrix_of_pointwise_norm_volume (τ:ComplexTracialState A){k:ℕ}(hk:0<k)
    (S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)(hSub:S⊆Ico 0 (2*Real.pi))(f:C(Circle,A)){p C:ℝ}
    (hp:1≤p)(hC:0≤C)(hNorm:∀t∈S,freeTracialNorm τ.realTrace (f (Circle.exp t)) p≤C):
    freeTracialNorm (matrixTracialState τ hk).realTrace (physicalToeplitzMatrix S f) p≤
      ((2*Real.pi)⁻¹*volume.real S)^(1/p)*C:=by
  have hP:0<p:=by linarith
  have hCfun:Continuous (fun t:ℝ=>freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)):=
    (freeMoment_square_continuous τ (by positivity:0<p/2)).comp (f.continuous.comp Circle.exp.continuous)
  have hI:=hCfun.continuousOn.integrableOn_compact (μ:=volume) hS
  have hI':IntegrableOn (fun _ :ℝ=>C^p) S:=(continuous_const.continuousOn.integrableOn_compact (μ:=volume) hS)
  have hle:∀t∈S,freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)≤C^p:=by
    intro t ht
    rw [←freeTracialNorm_pos_power τ _ hP]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)) _) (hNorm t ht) hP.le
  have H:=setIntegral_mono_on hI hI' hS.isClosed.measurableSet hle
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at H
  have hScale:0≤(2*Real.pi)⁻¹:=by positivity
  have hNonneg:0≤(2*Real.pi)⁻¹*(∫t in S,freeMoment τ.realTrace (star (f (Circle.exp t))*f (Circle.exp t)) (p/2)):=by
    apply mul_nonneg hScale
    exact integral_nonneg (fun _=>freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity))
  have hv:0≤volume.real S:=measureReal_nonneg
  refine (physicalToeplitzMatrix_p τ hk S hS hne hSub f hp).trans ?_
  calc
    _≤((2*Real.pi)⁻¹*(volume.real S*C^p))^(1/p):=Real.rpow_le_rpow hNonneg (mul_le_mul_of_nonneg_left H hScale) (by positivity)
    _=((2*Real.pi)⁻¹*volume.real S)^(1/p)*C:=by
      rw [←mul_assoc,Real.mul_rpow (mul_nonneg hScale hv) (Real.rpow_nonneg hC _),←Real.rpow_mul hC,mul_one_div_cancel hP.ne',Real.rpow_one]

end R587
