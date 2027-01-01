module
public import R604.ActualGroupRational

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem eLpNorm_two_power {X:Type*} [MeasurableSpace X] {μ:Measure X} {f:X→ℂ}
    (hf:AEStronglyMeasurable f μ):
    eLpNorm f 2 μ=(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂μ)^(1/2:ℝ):=by
  simpa only [Real.rpow_two,ENNReal.ofReal_ofNat] using eLpNorm_ofReal_power hf (by norm_num:0<(2:ℝ))

theorem eLpNorm_ENN_two_power {X:Type*} [MeasurableSpace X] {μ:Measure X} {g:X→ℝ≥0∞}
    (hg:AEMeasurable g μ):eLpNorm g 2 μ=(∫⁻x,g x^2 ∂μ)^(1/2:ℝ):=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,eNorm_eq_self,ENNReal.rpow_two]

theorem memLp_two_power_finite {X:Type*} [MeasurableSpace X] {μ:Measure X} {f:X→ℂ}
    (hf:MemLp f 2 μ):(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂μ)≠⊤:=by
  intro H
  have H':=hf.eLpNorm_lt_top.ne
  rw [eLpNorm_two_power hf.aestronglyMeasurable,H,ENNReal.top_rpow_of_pos (by norm_num)] at H'
  exact H' rfl

theorem actual_group_norm_two {α:Type*} (n s:ℕ) (E:Finset α) (V:α→Fin s→Ambient (n+1)):
    strongOperatorNorm 2 (groupMaximal E V)≤((E.card:ℝ≥0∞)*(24:ℝ≥0∞)^s)^(1/2:ℝ) :=by
  unfold strongOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hN=>?_
  have hFin:=memLp_two_power_finite hf
  have hM:=groupMaximal_aemeasurable E V f hf.aestronglyMeasurable hFin
  have H:=ENNReal.rpow_le_rpow (actual_group_finite_strong_two n s E V f hf.aestronglyMeasurable hFin)
    (by norm_num:0≤(1/2:ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at H
  rw [eLpNorm_ENN_two_power hM, eLpNorm_two_power hf.aestronglyMeasurable]
  have hNE:((∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)^(1/2:ℝ))≠0:=by rwa [eLpNorm_two_power hf.aestronglyMeasurable] at hN
  have hNF:((∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)^(1/2:ℝ))≠⊤:=by
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFin
  exact (ENNReal.div_le_div H le_rfl).trans_eq (ENNReal.mul_div_cancel_right hNE hNF)

theorem actual_line_norm_weak_one (n:ℕ) (V:Finset (Ambient (n+1))):
    weakOneOperatorNorm (lineMaximal V)≤(V.card:ℝ≥0∞)*3:=by
  unfold weakOneOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hn=>?_
  have hI:eLpNorm f 1 volume=∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume:=by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable];simp only [ofReal_norm]
  have hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤:=by rw [←hI];exact hf.eLpNorm_lt_top.ne
  have hW:weakOneSeminorm (lineMaximal V f)≤(V.card:ℝ≥0∞)*3*eLpNorm f 1 volume:=by
    unfold weakOneSeminorm
    refine iSup_le fun a=>iSup_le fun ha=>?_
    rw [hI]
    have H:=line_finite_weak_one n V f hf.aestronglyMeasurable hFin (ENNReal.ofReal_pos.mpr ha) ENNReal.ofReal_ne_top
    have H':=mul_le_mul' (a:=ENNReal.ofReal a) le_rfl H
    exact H'.trans_eq (by rw [mul_comm (ENNReal.ofReal a),ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top])
  exact (ENNReal.div_le_div hW le_rfl).trans_eq (ENNReal.mul_div_cancel_right hn hf.eLpNorm_lt_top.ne)

theorem actual_hilbert_norm_weak_one (n:ℕ) (V:Finset (Ambient (n+1))) (hv:∀v∈V,v≠0):
    weakOneOperatorNorm (lineHilbertMaximal V)≤(V.card:ℝ≥0∞)*400000:=by
  unfold weakOneOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hn=>?_
  have hI:eLpNorm f 1 volume=∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume:=by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable];simp only [ofReal_norm]
  have hFin:(∫⁻x,ENNReal.ofReal ‖f x‖ ∂volume)≠⊤:=by rw [←hI];exact hf.eLpNorm_lt_top.ne
  have hW:weakOneSeminorm (lineHilbertMaximal V f)≤(V.card:ℝ≥0∞)*400000*eLpNorm f 1 volume:=by
    unfold weakOneSeminorm
    refine iSup_le fun a=>iSup_le fun ha=>?_
    rw [hI]
    have H:=lineHilbert_finite_weak_one n V hv f hf.aestronglyMeasurable hFin (t:=a/4) (by positivity)
    rw [show 4*(a/4)=a by ring] at H
    have H':=mul_le_mul' (a:=(4:ℝ≥0∞)) le_rfl H
    rw [←mul_assoc,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),show 4*(a/4)=a by ring] at H'
    refine H'.trans_eq ?_
    rw [ENNReal.ofReal_ofNat]
    rw [←mul_assoc (4:ℝ≥0∞) ((V.card:ℝ≥0∞)*100000),mul_left_comm (4:ℝ≥0∞) (V.card:ℝ≥0∞)]
    norm_num
  exact (ENNReal.div_le_div hW le_rfl).trans_eq (ENNReal.mul_div_cancel_right hn hf.eLpNorm_lt_top.ne)

theorem actual_main_weak_upper (n N:ℕ) (Z:Set (Ambient (n+1))) (hRep:∀v∈Z,IsProjectiveRep v):
    worstSubsetWeakOne Z N lineMaximal≤3*(N:ℝ≥0∞) ∧
    worstSubsetWeakOne Z N lineHilbertMaximal≤400000*(N:ℝ≥0∞):=by
  constructor
  · unfold worstSubsetWeakOne
    refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun hCard=>?_
    exact (actual_line_norm_weak_one n E).trans (by rw [mul_comm];exact mul_le_mul' le_rfl (by exact_mod_cast hCard))
  · unfold worstSubsetWeakOne
    refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun hCard=>?_
    have hv:∀v∈E,v≠0:=fun v hv=>projectiveRep_ne_zero (hRep v (hE hv))
    exact (actual_hilbert_norm_weak_one n E hv).trans (by rw [mul_comm];exact mul_le_mul' le_rfl (by exact_mod_cast hCard))

end
end R604
