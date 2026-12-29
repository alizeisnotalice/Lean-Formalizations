module
public import R532.ActualCrossingTTstar

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingOrder (α x:ℝ):ℝ:=(3/2-α)/x+(α-1)/2
def actualCrossingTheta (x b:ℝ):ℝ:=(1/x-1/b)/(1/2-1/b)
def actualCrossingDual (x:ℝ):ℝ:=x/(x-1)
def actualCrossingV (x:ℝ):ℝ:=(1+1/x)/2

theorem actualCrossingDual_hc {x:ℝ}(hx:1<x):x.HolderConjugate (actualCrossingDual x):=
  (Real.holderConjugate_iff_eq_conjExponent hx).2 rfl

theorem actualCrossingTheta_bounds {x b:ℝ}(hx:2<x)(hxb:x<b):
    0<actualCrossingTheta x b∧actualCrossingTheta x b<1:=by
  have hx0:0<x:=by linarith
  have hb0:0<b:=by linarith
  have hL:0<1/x-1/b:=sub_pos.mpr (one_div_lt_one_div_of_lt hx0 hxb)
  have hR:0<1/2-1/b:=sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  have hU:1/x-1/b<1/2-1/b:=by
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) hx]
  exact ⟨div_pos hL hR,(div_lt_one hR).2 hU⟩

theorem actualCrossingTheta_inv {x b:ℝ}(hx:2<x)(hxb:x<b):
    1/x=actualCrossingTheta x b/2+(1-actualCrossingTheta x b)/b:=by
  have hb0:0<b:=by linarith
  have hR:0<1/2-1/b:=sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  have H:actualCrossingTheta x b*(1/2-1/b)=1/x-1/b:=div_mul_cancel₀ _ hR.ne'
  simp only [div_eq_mul_inv] at H ⊢
  linear_combination -H

theorem actualCrossingTheta_dual {x b:ℝ}(hx:2<x)(hxb:x<b):
    (actualCrossingDual x)⁻¹=actualCrossingTheta x b/2+(1-actualCrossingTheta x b)/actualCrossingDual b:=by
  have hX:=actualCrossingDual_hc (show 1<x by linarith)
  have hB:=actualCrossingDual_hc (show 1<b by linarith)
  rw [←hX.one_sub_inv,div_eq_mul_inv (1-actualCrossingTheta x b),←hB.one_sub_inv]
  have H:=actualCrossingTheta_inv hx hxb
  simp only [div_eq_mul_inv] at H ⊢
  linear_combination -H

theorem actualCrossingTheta_order {α x b:ℝ}(hx:2<x)(hxb:x<b):
    actualCrossingOrder α x=actualCrossingTheta x b*(1/4)+(1-actualCrossingTheta x b)*actualCrossingOrder α b:=by
  have H:=actualCrossingTheta_inv hx hxb
  unfold actualCrossingOrder
  simp only [div_eq_mul_inv] at H ⊢
  linear_combination (3/2-α)*H

theorem actualCrossingTheta_v {x b:ℝ}(hx:2<x)(hxb:x<b):
    actualCrossingTheta x b*3/4+(1-actualCrossingTheta x b)*actualCrossingV b=actualCrossingV x:=by
  unfold actualCrossingV
  have H:=actualCrossingTheta_inv hx hxb
  simp only [div_eq_mul_inv] at H ⊢
  linear_combination -H/2

theorem actualCrossingV_gap {x:ℝ}(hx:2<x)(hx3:x<3):
    (actualCrossingV x)⁻¹<actualCrossingDual x:=by
  have hx0:0<x:=by linarith
  have hv:0<actualCrossingV x:=by unfold actualCrossingV;positivity
  have hD:0<x-1:=by linarith
  unfold actualCrossingDual
  rw [inv_eq_one_div]
  apply (div_lt_div_iff₀ hv hD).2
  unfold actualCrossingV
  have H:x*((1+1/x)/2)=(x+1)/2:=by field_simp [hx0.ne'] <;> ring
  rw [H]
  linarith

theorem actualCrossingOrder_annulus {α b:ℝ}(hb:2<b):
    actualCrossingOrder α b=1/b-1/(2*b/(b-1))+α*(1/2-1/b):=by
  have hB:0<b:=by linarith
  have hB':0<b-1:=by linarith
  unfold actualCrossingOrder
  field_simp [hB.ne',hB'.ne'] <;> ring

theorem actualCrossingV_annulus {b:ℝ}(hb:2<b):
    actualCrossingV b=1-1/(2*b/(b-1)):=by
  have hB:0<b:=by linarith
  have hB':0<b-1:=by linarith
  unfold actualCrossingV
  field_simp [hB.ne',hB'.ne'] <;> ring

/-- Actual family from the previously established physical kernel and
second endpoint. Numerical parameters and the physical operator
selection are explicit, allowing constants to be shown independent
of the common time function and output truncation. -/
def actualCrossingMakeFamily
    {α x b:ℝ}(hα1:α<1)(hx:2<x)(hxb:x<b)
    (A:ℕ→ActualL2Operator)(K:ℕ→ℝ→ℝ→ℂ)(T:ℝ→ℝ)(hT:Measurable T)
    {c C M J:ℝ}(hc:0<c)(hC:0<C)(hM:0≤M)(hJ:0≤J)
    (hKernel:∀j z w,z≠w→‖K j z w‖≤M*actualQuadraticEnvelope T (((2:ℝ)^j)^(1-α)) c C ((2:ℝ)^j) 1 z w)
    (hRep:∀j:ℕ,ActualTTstarRepresentation (((2:ℝ)^(-(j:ℝ)*actualCrossingOrder α x):ℝ)•A j)
      ((2:ℝ)^j) (actualCrossingOrder α x) (1/4) (K j))
    (hEnd:∀j:ℕ,ActualEndpointAdjointBound (((2:ℝ)^(-(j:ℝ)*actualCrossingOrder α x):ℝ)•A j)
      ((2:ℝ)^j) (actualCrossingOrder α x) (actualCrossingOrder α b) (actualCrossingDual b) (actualCrossingV b) J):
    ActualTimeFamily where
  B:=fun j=>((2:ℝ)^(-(j:ℝ)*actualCrossingOrder α x):ℝ)•A j
  K:=K
  T:=T
  a:=fun j=>((2:ℝ)^j)^(1-α)
  c:=c
  C:=C
  rho:=1
  lam:=(2:ℝ)^(1-α)
  M:=M
  C₁:=J
  p:=actualCrossingDual x
  p₁:=actualCrossingDual b
  θ:=actualCrossingTheta x b
  s:=actualCrossingOrder α x
  s₀:=1/4
  s₁:=actualCrossingOrder α b
  v₁:=actualCrossingV b
  hT:=hT
  ha:=fun j=>Real.rpow_pos_of_pos (by positivity) _
  hc:=hc
  hC:=hC
  hρ:=by norm_num
  hLam:=Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα1)
  hStep:=fun j=>by rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num),mul_comm]
  hM:=hM
  hC₁:=hJ
  hp:=(actualCrossingDual_hc (by linarith:1<x)).symm.lt
  hp₁:=(actualCrossingDual_hc (by linarith:1<b)).symm.pos
  hθ:=(actualCrossingTheta_bounds hx hxb).1
  hθ1:=(actualCrossingTheta_bounds hx hxb).2
  hpRel:=actualCrossingTheta_dual hx hxb
  hs:=actualCrossingTheta_order hx hxb
  hv₁:=by
    unfold actualCrossingV
    have hb0:0<b:=by linarith
    positivity
  kernel:=hKernel
  repr:=hRep
  endpoint:=hEnd

end
end R532
