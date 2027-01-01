module
public import R587.ActualTracialIdeal
@[expose] public section
noncomputable section
namespace R587
open NormedSpace
open Set Complex
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem strictTracePower_Lp (τ:ComplexTracialState A){D:A}(hD:IsStrictlyPositive D){a p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace (strictTracePower D a) p=(freeMoment τ.realTrace D (a*p))^(1/p):=by
  unfold freeTracialNorm freeMoment
  rw [show star (strictTracePower D a)=strictTracePower D a from (strictTracePower_nonneg hD a).isSelfAdjoint,
    strictTracePower_mul hD]
  unfold strictTracePower
  rw [←cfc_comp' (fun t:ℝ=>t^(p/2)) (fun t:ℝ=>t^(a+a)) D
    (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn
    (strictTracePower_cont hD _) hD.nonneg.isSelfAdjoint]
  congr 2
  apply cfc_congr
  intro t ht
  change (t^(a+a))^(p/2)=t^(a*p)
  rw [←Real.rpow_mul (hD.spectrum_pos ht).le]
  congr 1
  ring

theorem strictTracePower_imag_Lp (τ:ComplexTracialState A){D:A}(hD:IsStrictlyPositive D)
    (U:A)(hU:‖U‖≤1)(z:ℂ){p:ℝ}(hp:1<p):
    freeTracialNorm τ.realTrace (U*exp (z•CFC.log D)) p≤
      (freeMoment τ.realTrace D (z.re*p))^(1/p):=by
  let L:=CFC.log D
  let V:=exp ((Complex.I*(z.im:ℂ))•L)
  have hL:IsSelfAdjoint L:=IsSelfAdjoint.log
  have hV:‖V‖≤1:=traceExp_imag_norm_le hL _
  have he:exp (z•L)=strictTracePower D z.re*V:=by
    rw [traceExp_split]
    congr 1
    change exp (z.re•L)=_
    exact strictTracePower_exp_log hD _
  change freeTracialNorm τ.realTrace (U*exp (z•L)) p≤_
  rw [he,←mul_assoc]
  calc
    _≤‖V‖*freeTracialNorm τ.realTrace (U*strictTracePower D z.re) p:=actual_tracial_right_ideal τ V _ hp.le
    _≤freeTracialNorm τ.realTrace (U*strictTracePower D z.re) p:=
      mul_le_of_le_one_left (freeTracialNorm_nonneg τ _ (by linarith)) hV
    _≤freeTracialNorm τ.realTrace (strictTracePower D z.re) p:=actual_tracial_left_contraction τ U _ hU hp.le
    _=_:=strictTracePower_Lp τ hD (by linarith:0<p)

end R587
