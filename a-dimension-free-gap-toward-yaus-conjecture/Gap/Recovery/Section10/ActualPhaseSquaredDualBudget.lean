module
public import Gap.Recovery.Section10.ActualPhaseShortMultiplier

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- A linear three-term physical dual estimate yields a squared budget
with no dependence on the choice of tangent test. -/
theorem three_term_squared_dual {a C x y z U V W:ℝ}
    (hx:0≤x)(hy:0≤y)(hz:0≤z)(hU:0≤U)(hV:0≤V)(hW:0≤W)
    (hC:0≤C)(ha:|a|≤(x+y+z)*Real.sqrt C)
    (hX:x^2≤U)(hY:y^2≤V)(hZ:z^2≤W):
    a^2≤3*(U+V+W)*C:=by
  have h₁:=pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hC] at h₁
  have h₂:(x+y+z)^2≤3*(U+V+W):=by
    nlinarith only [hX,hY,hZ,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ hC)

theorem nonoscillatory_current_squared_budget {a N Q s t b Z V F C:ℝ}
    (hN:0≤N)(hQ:0≤Q)(hs:0≤s)(ht:0≤t)(hb:b∈Ioc 0 1)
    (hZ:0≤Z)(hV:0≤V)(hF:0≤F)(hC:0≤C)
    (ha:|a|≤(Real.sqrt (2*(3*Q+N^2))*Real.sqrt Z+s*N*Real.sqrt (b*t)*Real.sqrt V+
       Real.sqrt (traceConstant 16*s*b^(49/100:ℝ)*F))*Real.sqrt C):
    a^2≤3*(2*(3*Q+N^2)*Z+N^2*s^2*t*V+traceConstant 16*s*b^(49/100:ℝ)*F)*C:=by
  have htc:0≤traceConstant 16:=traceConstant_nonneg (by norm_num)
  have hbt:0≤b*t:=mul_nonneg hb.1.le ht
  have hbr:0≤b^(49/100:ℝ):=Real.rpow_nonneg hb.1.le _
  apply three_term_squared_dual (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hC ha
  · rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hZ]
  · rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hbt,Real.sq_sqrt hV]
    calc
      _ = N^2*s^2*t*V*b:=by ring
      _ ≤ N^2*s^2*t*V*1:=mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = _:=mul_one _
  · rw [Real.sq_sqrt (by positivity)]

end YauGap.Recovery
