module
public import Gap.Recovery.Section10.ActualPhaseSquaredDualBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

theorem nonoscillatory_curl_squared_budget {a N Q s t b Z V F C J:ℝ}
    (hN:0≤N)(hQ:0≤Q)(hs:0≤s)(ht:0≤t)(hb:b∈Ioc 0 1)
    (hZ:0≤Z)(hV:0≤V)(hF:0≤F)(hC:0≤C)(hJ:0≤J)(hJC:J^2≤10*C)
    (ha:|a|≤((3*N+2*Real.sqrt (2*Q))*Real.sqrt Z+
       2*s*N*Real.sqrt (b*t)*Real.sqrt V+
       Real.sqrt (2*traceConstant 16*s*b^(49/100:ℝ)*F))*J):
    a^2≤30*((3*N+2*Real.sqrt (2*Q))^2*Z+4*N^2*s^2*t*V+
      2*traceConstant 16*s*b^(49/100:ℝ)*F)*C:=by
  have htc:0≤traceConstant 16:=traceConstant_nonneg (by norm_num)
  have hbt:0≤b*t:=mul_nonneg hb.1.le ht
  have hbr:0≤b^(49/100:ℝ):=Real.rpow_nonneg hb.1.le _
  have hJ':J≤Real.sqrt (10*C):=by
    have h:=Real.sqrt_le_sqrt hJC
    rwa [Real.sqrt_sq hJ] at h
  have hA:=ha.trans (mul_le_mul_of_nonneg_left hJ' (by positivity))
  have h := three_term_squared_dual (a:=a) (C:=10*C) (x:=(3*N+2*Real.sqrt (2*Q))*Real.sqrt Z) (y:=2*s*N*Real.sqrt (b*t)*Real.sqrt V) (z:=Real.sqrt (2*traceConstant 16*s*b^(49/100:ℝ)*F)) (U:=(3*N+2*Real.sqrt (2*Q))^2*Z) (V:=4*N^2*s^2*t*V) (W:=2*traceConstant 16*s*b^(49/100:ℝ)*F)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (mul_nonneg (by norm_num) hC) hA
    (by rw [mul_pow,Real.sq_sqrt hZ])
    (by
      rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hbt,Real.sq_sqrt hV]
      calc
        _ = 4*N^2*s^2*t*V*b:=by ring
        _ ≤ 4*N^2*s^2*t*V*1:=mul_le_mul_of_nonneg_left hb.2 (by positivity)
        _ = _:=mul_one _)
    (by rw [Real.sq_sqrt (by positivity)])
  exact h.trans_eq (by ring)

end YauGap.Recovery
