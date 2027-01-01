module
public import Gap.Recovery.Section10.ActualPhaseSquaredCurl
public import Gap.Recovery.ActualPhaseProjectedWedgeDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Square the genuine differentiated-phase wedge error separately from
the frequency-uniform Fisher/normal-curl contribution. -/
theorem phase_oscillating_curl_squared_budget {a N Q s t b Z V F C J U : ℝ}
    (hN : 0≤N) (hQ : 0≤Q) (hs : 0≤s) (ht : 0≤t) (hb : b∈Ioc 0 1)
    (hZ : 0≤Z) (hV : 0≤V) (hF : 0≤F) (hC : 0≤C) (hJ : 0≤J) (hJC : J^2≤10*C)
    (hU : 0≤U)
    (ha : |a|≤((3*N+2*Real.sqrt (2*Q))*Real.sqrt Z+
       2*s*N*Real.sqrt (b*t)*Real.sqrt V+
       Real.sqrt (2*Components.traceConstant 16*s*b^(49/100:ℝ)*F))*J+
       2*U*Real.sqrt C) :
    a^2≤(60*((3*N+2*Real.sqrt (2*Q))^2*Z+4*N^2*s^2*t*V+
      2*Components.traceConstant 16*s*b^(49/100:ℝ)*F)+8*U^2)*C := by
  let W := ((3*N+2*Real.sqrt (2*Q))*Real.sqrt Z+
       2*s*N*Real.sqrt (b*t)*Real.sqrt V+
       Real.sqrt (2*Components.traceConstant 16*s*b^(49/100:ℝ)*F))*J
  have hW : 0≤W := by unfold W;positivity
  have hC' := nonoscillatory_curl_squared_budget (a:=W) hN hQ hs ht hb hZ hV hF hC hJ hJC
    (by rw [abs_of_nonneg hW])
  have hX := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hX
  change a^2≤(W+2*U*Real.sqrt C)^2 at hX
  have hY : (2*U*Real.sqrt C)^2=4*U^2*C := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hC]
    ring
  calc
    _ ≤ 2*(W^2+(2*U*Real.sqrt C)^2) := hX.trans (by nlinarith only [sq_nonneg (W-2*U*Real.sqrt C)])
    _ ≤ _ := by rw [hY];nlinarith only [hC']

end YauGap.Recovery
