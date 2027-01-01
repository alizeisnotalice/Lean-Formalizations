module
public import R604.ActualProjectiveTwoDimZero

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem operatorNorm_two_of_square {n:ℕ} (M:MaxOperator n) (K:ℝ≥0∞)
    (h:∀f:Ambient n→ℂ, AEStronglyMeasurable f volume→
      (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤→
      AEMeasurable (M f) volume ∧
      (∫⁻x,(M f x)^2 ∂volume)≤K*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)):
    strongOperatorNorm 2 M≤K^(1/2:ℝ):=by
  unfold strongOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hN=>?_
  have hFin:=memLp_two_power_finite hf
  obtain ⟨hM,hQ⟩:=h f hf.aestronglyMeasurable hFin
  have H:=ENNReal.rpow_le_rpow hQ (by norm_num:0≤(1/2:ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at H
  rw [eLpNorm_ENN_two_power hM,eLpNorm_two_power hf.aestronglyMeasurable]
  have hNE:((∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)^(1/2:ℝ))≠0:=by rwa [eLpNorm_two_power hf.aestronglyMeasurable] at hN
  have hNF:((∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)^(1/2:ℝ))≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFin
  exact (ENNReal.div_le_div H le_rfl).trans_eq (ENNReal.mul_div_cancel_right hNE hNF)

theorem actual_line_norm_two (n:ℕ) (V:Finset (Ambient (n+1))):
    strongOperatorNorm 2 (lineMaximal V)≤((V.card:ℝ≥0∞)*24)^(1/2:ℝ):=
  operatorNorm_two_of_square _ _ (line_finite_strong_two n V)

theorem actual_hilbert_norm_two (n:ℕ) (V:Finset (Ambient (n+1))) (hv:∀v∈V,v≠0):
    strongOperatorNorm 2 (lineHilbertMaximal V)≤((V.card:ℝ≥0∞)*24576)^(1/2:ℝ):=
  operatorNorm_two_of_square _ _ (lineHilbert_finite_strong_two n V hv)

theorem actual_projectiveTwo_zero_L2_upper (D N:ℕ) (Z:Set (Ambient 2))
    (hRep:∀v∈Z,IsProjectiveRep v) (hSA:SemialgebraicComplexity D Z) (hDim:realDimensionLE Z 0):
    worstSubsetNorm Z N lineMaximal 2≤ENNReal.ofReal (256*(D:ℝ))∧
    worstSubsetNorm Z N lineHilbertMaximal 2≤ENNReal.ofReal (256*(D:ℝ)):=by
  obtain ⟨hFin,hCard⟩:=actual_projectiveTwo_zero_card Z hRep hSA hDim
  have hBound:∀E:Finset (Ambient 2),(E:Set (Ambient 2))⊆Z→
      ((E.card:ℝ≥0∞)*24576)^(1/2:ℝ)≤ENNReal.ofReal (256*(D:ℝ)):=by
    intro E hE
    have hC:E.card≤2*D^2:=by
      have H:=Set.ncard_le_ncard hE hFin
      rw [Set.ncard_coe_finset] at H
      exact H.trans hCard
    have hC':(E.card:ℝ)≤2*(D:ℝ)^2:=by exact_mod_cast hC
    have hSq:(E.card:ℝ)*24576≤(256*(D:ℝ))^2:=by nlinarith
    have H: (E.card:ℝ≥0∞)*24576≤(ENNReal.ofReal (256*(D:ℝ)))^2:=by
      rw [←ENNReal.ofReal_pow (by positivity : 0≤256*(D:ℝ)),←ENNReal.ofReal_ofNat,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hSq
    have H':=ENNReal.rpow_le_rpow H (by norm_num:0≤(1/2:ℝ))
    rwa [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show ((2:ℕ):ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] at H'
  constructor
  · unfold worstSubsetNorm
    refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun _=>?_
    exact (actual_line_norm_two 1 E).trans ((ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (by norm_num: (24:ℝ≥0∞)≤24576)) (by norm_num)).trans (hBound E hE))
  · unfold worstSubsetNorm
    refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun _=>?_
    exact (actual_hilbert_norm_two 1 E (fun v hv=>projectiveRep_ne_zero (hRep v (hE hv)))).trans (hBound E hE)

end
end R604
