module
public import Gap.Recovery.ActualPhaseP28Aggregate
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint
open scoped ENNReal
set_option maxHeartbeats 2000000

/-- Passage of all the genuine real row costs to the nonnegative bracket
without assuming measurability of the dual norm. -/
theorem phase_P28_ofReal_majorant {U b ζ D E F A V X Y J z:ℝ}
    (hU:0≤U)(hb:0≤b)(hζ:0≤ζ)(hD:0≤D)(hE:0≤E)(hF:0≤F)(hA:0≤A)(hV:0≤V)
    (hX:0≤X)(hY:0≤Y)(hJ:0≤J)
    {D' E' F' A' V' X' Y' J':ℝ≥0∞}
    (hD':ENNReal.ofReal D≤D')(hE':ENNReal.ofReal E≤E')(hF':ENNReal.ofReal F≤F')
    (hA':ENNReal.ofReal A≤A')(hV':ENNReal.ofReal V≤V')(hX':ENNReal.ofReal X≤X')
    (hY':ENNReal.ofReal Y≤Y')(hJ':ENNReal.ofReal J≤J')
    (hZ:z≤U*(D+E+F+A+b*V+ζ*(V+X+Y+J))):
    ENNReal.ofReal z≤ENNReal.ofReal U*(D'+E'+F'+A'+ENNReal.ofReal b*V'+
       ENNReal.ofReal ζ*(V'+X'+Y'+J')):=by
  apply (ENNReal.ofReal_le_ofReal hZ).trans
  rw [ENNReal.ofReal_mul hU,
    ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg hD hE) hF) hA) (mul_nonneg hb hV))
       (mul_nonneg hζ (add_nonneg (add_nonneg (add_nonneg hV hX) hY) hJ)),
    ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hD hE) hF) hA) (mul_nonneg hb hV),
    ENNReal.ofReal_add (add_nonneg (add_nonneg hD hE) hF) hA,
    ENNReal.ofReal_add (add_nonneg hD hE) hF,ENNReal.ofReal_add hD hE,
    ENNReal.ofReal_mul hb,ENNReal.ofReal_mul hζ,
    ENNReal.ofReal_add (add_nonneg (add_nonneg hV hX) hY) hJ,
    ENNReal.ofReal_add (add_nonneg hV hX) hY,ENNReal.ofReal_add hV hX]
  exact mul_le_mul' le_rfl (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add hD' hE') hF') hA') (mul_le_mul' le_rfl hV'))
    (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add hV' hX') hY') hJ')))
end YauGap.Recovery
