module
public import R532.Gliding.ShortTimeWeightedNonzero

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

theorem shortRatio_lower {d K Q c:ℝ}{M:ℝ≥0∞}(hd:0<d)(hK:0<K)(hc:0<c)(hQ:0<Q)
    (hD:d≤K)(hM:ENNReal.ofReal (c*Q)≤M):
    ENNReal.ofReal ((c/K)*Q)≤M/ENNReal.ofReal d:=by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hd)) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [←ENNReal.ofReal_mul (show 0≤(c/K)*Q by positivity)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hM
  have H:=mul_le_mul_of_nonneg_left hD (show 0≤(c/K)*Q by positivity)
  exact H.trans_eq (by field_simp [hK.ne'] <;> ring)

theorem shortRatio_upper {d C Q:ℝ}{M:ℝ≥0∞}(hd:0<d)(hC:0<C)(hQ:0<Q)
    (hM:M≤ENNReal.ofReal (C*Q*d)):
    M/ENNReal.ofReal d≤ENNReal.ofReal (C*Q):=by
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hd)) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [←ENNReal.ofReal_mul (show 0≤C*Q by positivity)]
  exact hM

end
end R532
