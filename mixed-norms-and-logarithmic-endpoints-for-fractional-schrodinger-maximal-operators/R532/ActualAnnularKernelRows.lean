module
public import R532.ActualAnnularGraphKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped ENNReal NNReal Interval Topology
noncomputable section

namespace AnnularPhase
variable {a b:ℝ}
/-- Global square-distance kernel bound, including the diagonal by the
literal bounded amplitude estimate. -/
theorem integral_global (P:AnnularPhase a b)(hab:a≤b)(A dA:ℝ→ℂ)
    (hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)
    (B:ℝ)(hB:0≤B)(hSup:∀x∈Icc a b,‖A x‖≤B)(X T:ℝ):
    ‖∫x in a..b,A x*actualPhaseExp (P.phase X T) x‖≤
      (2*((b-a)*B+(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation A dA a b))/
        Real.sqrt (1+|X|+|T|):=by
  have hV:=variation_nonneg A dA hab
  let C:ℝ:=16+10*Real.sqrt ((2*P.M+1)/P.c)
  have hC:0≤C:=by positivity
  have hAb:0≤(b-a)*B:=mul_nonneg (sub_nonneg.mpr hab) hB
  let D:=|X|+|T|
  have hD:0≤D:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS:0<Real.sqrt (1+D):=Real.sqrt_pos.mpr (by linarith)
  change _≤2*((b-a)*B+C*variation A dA a b)/Real.sqrt (1+|X|+|T|)
  rw[show 1+|X|+|T|=1+D by dsimp[D];ring]
  by_cases hd:1≤D
  · have H:=P.integral_decay hab A dA hA hdA hDA X T hd
    change _≤C*variation A dA a b/Real.sqrt D at H
    have hDs:0<Real.sqrt D:=Real.sqrt_pos.mpr (by linarith)
    have hS2:Real.sqrt (1+D)≤2*Real.sqrt D:=by
      rw[show 2*Real.sqrt D=Real.sqrt (4*D) by rw[Real.sqrt_mul (by norm_num :0≤(4:ℝ))];norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    refine H.trans ((div_le_div_iff₀ hDs hS).mpr ?_)
    have hCV:0≤C*variation A dA a b:=mul_nonneg hC hV
    have H2:=mul_le_mul_of_nonneg_left hS2 hCV
    nlinarith only [H2,mul_nonneg hAb hDs.le]
  · have H:‖∫x in a..b,A x*actualPhaseExp (P.phase X T) x‖≤(b-a)*B:=by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_).trans_eq ?_
      · intro x hx
        rw[norm_mul,actualPhaseExp_norm,mul_one]
        exact hSup x (by rw[uIoc_of_le hab] at hx;exact Ioc_subset_Icc_self hx)
      · rw[abs_of_nonneg (sub_nonneg.mpr hab),mul_comm]
    have hS2:Real.sqrt (1+D)≤2:=by
      rw[show (2:ℝ)=Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    refine H.trans ((le_div_iff₀ hS).mpr ?_)
    have H2:=mul_le_mul_of_nonneg_left hS2 hAb
    nlinarith only [H2,mul_nonneg hC hV]

def graphKernel {E:Set ℝ}(P:AnnularPhase a b)(G:AnnularGraph E)(A:ℝ→ℂ)(u v:ℝ):ℂ:=
  ∫x in a..b,A x*actualPhaseExp (P.phase (G.X u-G.X v) (G.T u-G.T v)) x

theorem graphKernel_measurable {E:Set ℝ}(P:AnnularPhase a b)(G:AnnularGraph E)
    (hab:a≤b)(A:ℝ→ℂ)(hA:Measurable A)(hφ:Measurable P.phi):
    Measurable (fun p:ℝ×ℝ=>P.graphKernel G A p.1 p.2):=by
  unfold graphKernel
  simp_rw[intervalIntegral.integral_of_le hab]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  have hX:=G.hX
  have hT:=G.hT
  unfold actualPhaseExp phase Function.uncurry
  fun_prop

theorem graphKernel_row_envelope {E:Set ℝ}(P:AnnularPhase a b)(G:AnnularGraph E)
    (hab:a≤b)(A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)
    (B:ℝ)(hB:0≤B)(hSup:∀x∈Icc a b,‖A x‖≤B)
    (u v:ℝ)(hu:u∈E)(hv:v∈E)(hne:u≠v):
    ‖P.graphKernel G A u v‖≤
      (2*((b-a)*B+(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation A dA a b)*Real.sqrt G.W)*actualPowerRow u v:=by
  let C:=2*((b-a)*B+(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation A dA a b)
  have hC:0≤C:=by have H:=variation_nonneg A dA hab;dsimp[C];positivity
  have H:=P.integral_global hab A dA hA hdA hDA B hB hSup (G.X u-G.X v) (G.T u-G.T v)
  change ‖P.graphKernel G A u v‖≤C/Real.sqrt (1+|G.X u-G.X v|+|G.T u-G.T v|) at H
  rw[show 1+|G.X u-G.X v|+|G.T u-G.T v|=1+G.distance u v by unfold AnnularGraph.distance;ring] at H
  change ‖P.graphKernel G A u v‖≤(C*Real.sqrt G.W)*actualPowerRow u v
  exact H.trans (calc
    C/Real.sqrt (1+G.distance u v)=C*(Real.sqrt (1+G.distance u v))⁻¹:=by rw[div_eq_mul_inv]
    _≤C*(Real.sqrt G.W*actualPowerRow u v):=mul_le_mul_of_nonneg_left (G.distance_envelope u v hu hv hne) hC
    _=_:=by ring)

end AnnularPhase
end
end R532
