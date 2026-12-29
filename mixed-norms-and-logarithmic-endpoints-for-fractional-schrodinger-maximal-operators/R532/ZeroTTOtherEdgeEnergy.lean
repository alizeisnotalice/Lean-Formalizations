module
public import R532.ZeroTTFullEnergy
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function CFJLZ36
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem otherEdge_restricted_frequency_energy_actual {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃D≥0,∀ (T:ℝ→ℝ),Measurable T→(∀y z,|T y-T z|≤1)→∀ (g:ℝ→ℂ),Measurable g→Integrable g→
      ∀ (E:Set ℝ),MeasurableSet E→volume E≠⊤→(∀y,‖g y‖≤1)→(∀y∉E,g y=0)→
      (∫⁻η,‖adjointFrequency α (zeroTTWeight 4) T g η‖ₑ^(2:ℝ))≤
        ENNReal.ofReal (D*(volume.real E)^(3/2:ℝ)):=by
  obtain ⟨D,hD,hBound⟩:=zeroTT_full_energy hα hα1 (show (4:ℝ)≤4 by norm_num)
  refine ⟨D,hD.le,?_⟩
  intro T hT ht g hg hI E hE hEV hB hOff
  have hM:(∫⁻x,‖g x‖ₑ^(Real.conjExponent 4))≤volume E:=by
    have H:∀x,‖g x‖ₑ^(Real.conjExponent 4)≤E.indicator (fun _=>1) x:=by
      intro x
      by_cases h:x∈E
      · rw[indicator_of_mem h]
        have h1:‖g x‖ₑ≤(1:ℝ≥0∞):=by rw[←ofReal_norm];exact ENNReal.ofReal_le_one.mpr (hB x)
        exact (ENNReal.rpow_le_rpow h1 (by norm_num[Real.conjExponent])).trans_eq (ENNReal.one_rpow _)
      · rw[indicator_of_notMem h,hOff x h,eNorm_zero,ENNReal.zero_rpow_of_pos (by norm_num[Real.conjExponent])]
    exact (lintegral_mono H).trans_eq (by rw[lintegral_indicator hE,lintegral_const];simp)
  have hfin:(∫⁻x,‖g x‖ₑ^(Real.conjExponent 4))≠⊤:=ne_top_of_le_ne_top hEV hM
  refine (hBound hT ht hg hI 1 (by norm_num) hB hfin).trans ?_
  rw[←ENNReal.rpow_mul,show (1/Real.conjExponent 4)*(2:ℝ)=3/2 by norm_num[Real.conjExponent]]
  have H:=ENNReal.rpow_le_rpow hM (show 0≤(3/2:ℝ) by norm_num)
  rw[←ofReal_measureReal hEV] at H
  rw[ENNReal.ofReal_rpow_of_nonneg (show 0≤volume.real E from measureReal_nonneg) (show 0≤(3/2:ℝ) by norm_num)] at H
  exact (mul_le_mul_right H _).trans_eq (by rw[←ENNReal.ofReal_mul hD.le])

end
end R532
