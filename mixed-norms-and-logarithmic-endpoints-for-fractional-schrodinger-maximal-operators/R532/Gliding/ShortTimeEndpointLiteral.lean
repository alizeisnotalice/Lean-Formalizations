module
public import R532.Gliding.ShortTimePositiveInfinity

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- The paper's s_*=max(D,P,F), in reciprocal coordinates u=1/p,v=1/q. -/
def shortRatesCritical (α u v:ℝ):ℝ:=
  max (u-v) (max ((1-α/2)*u-(1-α)*v) (α/2+(1-α)*u-v))

def shortRatesEndpointCritical (α b:ℝ):ℝ:=max (1-1/b) ((1-α)*(1-1/b)+α/2)

theorem shortRatesEndpointCritical_eq {α b:ℝ}(hα:0<α)(hb:1≤b):
    shortRatesCritical α 1 (1/b)=shortRatesEndpointCritical α b ∧
    shortRatesCritical α (1-1/b) 0=shortRatesEndpointCritical α b:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hD:0≤1-1/b:=sub_nonneg.mpr ((div_le_one hb0).mpr hb)
  constructor
  · unfold shortRatesCritical shortRatesEndpointCritical
    have hF:α/2+(1-α)*1-1/b≤1-1/b:=by linarith
    have hP:(1-α/2)*1-(1-α)*(1/b)=(1-α)*(1-1/b)+α/2:=by ring
    rw [hP]
    apply le_antisymm
    · exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (hF.trans (le_max_left _ _)))
    · exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  · unfold shortRatesCritical shortRatesEndpointCritical
    rw [sub_zero,mul_zero,sub_zero,sub_zero]
    have hP:(1-α/2)*(1-1/b)≤1-1/b:=by nlinarith only [mul_nonneg hα.le hD]
    rw [←max_assoc,max_eq_left hP]
    congr 1 <;> ring

theorem shortRatesEndpointCritical_properties {α b:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b):
    0<shortRatesEndpointCritical α b ∧ shortRatesEndpointCritical α b<1 ∧
    actualKernelKappa α (shortRatesEndpointCritical α b)=1/b:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  let D:=1-1/b
  let s:=shortRatesEndpointCritical α b
  have hD:0≤D:=sub_nonneg.mpr ((div_le_one hb0).mpr hb)
  have hD1:D<1:=by unfold D;linarith [one_div_pos.mpr hb0]
  have hA:0<1-α:=by linarith
  have hs:0<s:=by unfold s shortRatesEndpointCritical; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hs1:s<1:=by
    unfold s shortRatesEndpointCritical
    apply max_lt hD1
    nlinarith only [mul_lt_mul_of_pos_left hD1 hA,hα]
  refine ⟨hs,hs1,?_⟩
  change actualKernelKappa α s=1/b
  unfold actualKernelKappa
  have hInv:1-D=1/b:=by unfold D;ring
  by_cases h:1/2≤D
  · have hS:s=D:=by unfold s shortRatesEndpointCritical; exact max_eq_left (by nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr h)])
    rw [hS,max_eq_left]
    · exact hInv
    · apply (div_le_iff₀ hA).2
      nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr h)]
  · have h':D≤1/2:=(lt_of_not_ge h).le
    have hS:s=(1-α)*D+α/2:=by unfold s shortRatesEndpointCritical;exact max_eq_right (by nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr h')])
    have hE:(1-s-α/2)/(1-α)=1-D:=by rw [hS];field_simp <;> ring
    have hLo:1-s≤1-D:=by rw [hS];nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr h')]
    rw [hE,max_eq_right hLo,hInv]

theorem shortFiniteRate_literal {α s b γ T:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T)
    (hκ:actualKernelKappa α s=1/b):
    shortFiniteRate α s γ b (T^(-1/α))=
      T^((s-(1-1/b))/α)*(actualLogLevel 1 (T^(-1/α)))^(1/b-γ):=by
  have hK:=shortTimeKernelKappa (s:=s) hα hα1
  rw [hκ] at hK
  have hθ:shortTimeTheta α s=(s-(1-1/b))/α:=by
    apply (eq_div_iff hα.ne').2
    linarith
  unfold shortFiniteRate
  rw [←Real.rpow_mul hT.le,show (-1/α)*(-α*shortTimeTheta α s)=shortTimeTheta α s by field_simp,hθ]

/-- Both finite-b endpoint pairs in the manuscript, with no extra critical-order
hypothesis. The positive-only lower is simultaneous, and all-time upper follows
from the independently proved full maximal bound. -/
theorem actual_shortTime_literal_finite {α b γ:ℝ}(hα:0<α)(hα1:α<1)
    (hb:1≤b)(hγ:1<b*γ){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    let s:=shortRatesEndpointCritical α b
    let R:=fun T:ℝ=>T^((s-(1-1/b))/α)*(actualLogLevel 1 (T^(-1/α)))^(1/b-γ)
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*R T)≤shortPositiveFiniteOutputConstant α s γ b T ∧
      shortPositiveFiniteOutputConstant α s γ b T≤shortFiniteOutputConstant α s γ b T ∧
      shortFiniteOutputConstant α s γ b T≤ENNReal.ofReal (C*R T) ∧
      ENNReal.ofReal (c*R T)≤shortPositiveFiniteInputConstant α s γ T p ∧
      shortPositiveFiniteInputConstant α s γ T p≤shortFiniteInputConstant α s γ T p ∧
      shortFiniteInputConstant α s γ T p≤ENNReal.ofReal (C*R T):=by
  dsimp only
  let s:=shortRatesEndpointCritical α b
  obtain ⟨hs,hs1,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  obtain ⟨_,_,C,hC,hU⟩:=actual_shortTime_finite_rate hα hα1 hs hs1 hb hγ hκ (p:=p)
  obtain ⟨c,hc,_,_,hL⟩:=actual_shortTime_positive_finite_rate hα hα1 hs hs1 hb hγ hκ (p:=p)
  refine ⟨c,hc,C,hC,?_⟩
  intro T hT hT1
  have H:=hU T hT hT1
  have L:=hL T hT hT1
  rw [shortFiniteRate_literal hα hα1 hT hκ] at H L
  exact ⟨L.1,shortPositiveFiniteOutputConstant_le α s γ b T (zero_lt_one.trans_le hb),H.2.1,L.2.2.1,
    shortPositiveFiniteInputConstant_le α s γ T p,H.2.2.2⟩

end
end R532
