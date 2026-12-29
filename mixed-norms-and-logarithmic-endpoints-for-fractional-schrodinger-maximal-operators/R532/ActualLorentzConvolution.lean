module
public import R532.ActualLorentzBands
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_rpow_tsum_le {ι:Type*}(f:ι→ℝ≥0∞){r:ℝ}(hr:0<r)(hr1:r≤1):
    (∑'i,f i)^r≤∑'i,f i^r:=by
  rw [ENNReal.tsum_eq_iSup_sum,ENNReal.iSup_rpow_of_pos hr]
  apply iSup_le
  intro s
  exact (ENNReal.rpow_sum_le_sum_rpow s f hr hr1).trans (sum_le_tsum s)

theorem actual_weighted_sum_power (w z:ℤ→ℝ≥0∞){p:ℝ}(hp:1<p):
    (∑'j,w j*z j)^p≤(∑'j,w j)^(p-1)*(∑'j,w j*z j^p):=by
  let q:=p/(p-1)
  have hp0:0<p:=zero_lt_one.trans hp
  have hq:0<q:=div_pos hp0 (sub_pos.mpr hp)
  have hinv:p⁻¹+q⁻¹=1:=by unfold q;field_simp;ring
  have hConj:p.HolderConjugate q:=Real.holderConjugate_iff.mpr ⟨hp,hinv⟩
  let f:ℤ→ℝ≥0∞:=fun j=>w j^(1/p)*z j
  let g:ℤ→ℝ≥0∞:=fun j=>w j^(1/q)
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure ℤ) hConj
    (f:=f) (g:=g) ((Measurable.of_discrete).aemeasurable) ((Measurable.of_discrete).aemeasurable)
  simp only [lintegral_count] at H
  have hFG(j):f j*g j=w j*z j:=by
    unfold f g
    rw [mul_right_comm,←ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hp0.le) (one_div_nonneg.mpr hq.le)]
    rw [one_div,one_div,hinv,ENNReal.rpow_one]
  have hF(j):(f j)^p=w j*z j^p:=by
    unfold f
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,one_div,inv_mul_cancel₀ hp0.ne',ENNReal.rpow_one]
  have hG(j):(g j)^q=w j:=by
    unfold g
    rw [←ENNReal.rpow_mul,one_div,inv_mul_cancel₀ hq.ne',ENNReal.rpow_one]
  change (∑'j,f j*g j)≤(∑'j,f j^p)^(1/p)*(∑'j,g j^q)^(1/q) at H
  simp_rw [hFG,hF,hG] at H
  have HH:=ENNReal.rpow_le_rpow H hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show 1/p*p=1 by field_simp,ENNReal.rpow_one,
    show 1/q*p=p-1 by unfold q;field_simp <;> ring,mul_comm] at HH
  exact HH

theorem actual_rankConvolution_power (w z:ℤ→ℝ≥0∞){p:ℝ}(hp:1<p):
    ∑'k:ℤ,(∑'j:ℤ,w (j-k)*z j)^p≤(∑'j:ℤ,w j)^p*(∑'j:ℤ,z j^p):=by
  let W:=∑'j:ℤ,w j
  have hShift(k:ℤ):∑'j:ℤ,w (j-k)=W:=
    (Equiv.subRight k).tsum_eq w
  calc
    _≤∑'k:ℤ,W^(p-1)*(∑'j:ℤ,w (j-k)*z j^p):=by
      apply ENNReal.tsum_le_tsum
      intro k
      exact (actual_weighted_sum_power (fun j=>w (j-k)) z hp).trans_eq (by rw [hShift k])
    _=W^p*(∑'j:ℤ,z j^p):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_comm]
      have hEq(j:ℤ):∑'k:ℤ,w (j-k)*z j^p=W*z j^p:=by
        rw [ENNReal.tsum_mul_right]
        congr 1
        calc
          _ = ∑'k:ℤ,w (((Equiv.neg ℤ).trans (Equiv.addRight j)) k):=by
            apply tsum_congr;intro k;change w (j-k)=w (-k+j);rw [sub_eq_add_neg,add_comm]
          _ = W:=((Equiv.neg ℤ).trans (Equiv.addRight j)).tsum_eq w
      simp_rw [hEq]
      rw [ENNReal.tsum_mul_left,←mul_assoc]
      have he:W^(p-1)*W=W^p:=by
        conv_lhs => arg 2; rw [←ENNReal.rpow_one W]
        rw [←ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp.le) zero_le_one,sub_add_cancel]
      rw [he]

theorem actual_rankConvolution_sum_power (w₀ w₁ z:ℤ→ℝ≥0∞){p:ℝ}(hp:1<p):
    ∑'k:ℤ,((∑'j:ℤ,w₀ (j-k)*z j)+(∑'j:ℤ,w₁ (j-k)*z j))^p≤
      ((∑'j,w₀ j)+(∑'j,w₁ j))^p*(∑'j,z j^p):=by
  convert actual_rankConvolution_power (fun j=>w₀ j+w₁ j) z hp using 1
  · simp_rw [add_mul,ENNReal.tsum_add]
  · rw [ENNReal.tsum_add]

end
end R532
