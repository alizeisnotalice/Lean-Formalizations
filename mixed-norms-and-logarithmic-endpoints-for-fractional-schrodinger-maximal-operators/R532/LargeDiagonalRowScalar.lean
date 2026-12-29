module
public import R532.LargeDiagonalStopTwoPower
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- The literal (3.13) minimum gives mass times two-sided gain at positive and negative dyadic masses. -/
theorem largeDiagonal_row_scalar {r A J:ℝ}(hr1:1<r)(hA:A<1/r)(hA0:0<A)(hJ:0≤J):
    ∃β:ℝ,0<β∧∃C:ℝ,1≤C∧∀{m X:ℝ},0≤m→0≤X→X≤J*min m (m^A)→
      X^r≤C*m*min (m^β) (m^(-β)):=by
  have hr:0<r:=zero_lt_one.trans hr1
  let β:ℝ:=min (r-1) (1-A*r)
  have hb:0<β:=lt_min (by linarith) (by
    have h: A*r<1:=(lt_div_iff₀ hr).mp hA
    linarith)
  let C:=max 1 (J^r)
  have hC:1≤C:=le_max_left _ _
  have hCr:J^r≤C:=le_max_right _ _
  refine ⟨β,hb,C,hC,?_⟩
  intro m X hm hX hB
  have H: X^r≤J^r*(min m (m^A))^r:=by
    rw[←Real.mul_rpow hJ (le_min hm (Real.rpow_nonneg hm _))]
    exact Real.rpow_le_rpow hX hB hr.le
  rcases eq_or_lt_of_le hm with hmz|hm0
  · have hX0:X=0:=by rw[←hmz,Real.zero_rpow hA0.ne',min_self,mul_zero] at hB; exact le_antisymm hB hX
    simp[←hmz,hX0,Real.zero_rpow hr.ne']
  by_cases h:m≤1
  · have hMin:min (m^β) (m^(-β))=m^β:=by
      apply min_eq_left
      exact Real.rpow_le_rpow_of_exponent_ge hm0 h (by linarith)
    have hPow:(min m (m^A))^r≤m*m^β:=by
      refine (Real.rpow_le_rpow (le_min hm (Real.rpow_nonneg hm _)) (min_le_left _ _) hr.le).trans ?_
      calc
        _≤m^(1+β):=Real.rpow_le_rpow_of_exponent_ge hm0 h (by
          have hh:β≤r-1:=min_le_left _ _
          linarith)
        _=m*m^β:=by rw[Real.rpow_add hm0,Real.rpow_one]
    rw[hMin]
    calc
      X^r≤J^r*(min m (m^A))^r:=H
      _≤C*(m*m^β):=mul_le_mul hCr hPow (Real.rpow_nonneg (le_min hm (Real.rpow_nonneg hm _)) _) (by linarith)
      _=_:=by ring
  · have h1:1≤m:=le_of_not_ge h
    have hMin:min (m^β) (m^(-β))=m^(-β):=by
      apply min_eq_right
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hPow:(min m (m^A))^r≤m*m^(-β):=by
      refine (Real.rpow_le_rpow (le_min hm (Real.rpow_nonneg hm _)) (min_le_right _ _) hr.le).trans ?_
      rw[←Real.rpow_mul hm]
      calc
        _≤m^(1+ -β):=Real.rpow_le_rpow_of_exponent_le h1 (by
          have hh:β≤1-A*r:=min_le_right _ _
          linarith)
        _=m*m^(-β):=by rw[Real.rpow_add hm0,Real.rpow_one]
    rw[hMin]
    calc
      X^r≤J^r*(min m (m^A))^r:=H
      _≤C*(m*m^(-β)):=mul_le_mul hCr hPow (Real.rpow_nonneg (le_min hm (Real.rpow_nonneg hm _)) _) (by linarith)
      _=_:=by ring
end
end R532
