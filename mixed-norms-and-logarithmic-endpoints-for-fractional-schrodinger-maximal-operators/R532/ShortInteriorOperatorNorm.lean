module
public import R532.ShortInteriorRatesFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section

theorem shortInteriorLpNorm_eq_eLpNorm {p:ℝ}(hp:0<p)(f:GlideSchwartz):
    shortInteriorLpNorm p f=eLpNorm f (ENNReal.ofReal p) volume:=by
  unfold shortInteriorLpNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]

theorem shortInteriorInputNorm_pos {p:ℝ}(hp:0<p)(s γ:ℝ){f:GlideSchwartz}(hf:f≠0):
    0<shortInteriorLpNorm p (shortWeightedInput s γ f) ∧ shortInteriorLpNorm p (shortWeightedInput s γ f)<⊤:=by
  let g:=shortWeightedInput s γ f
  rw [shortInteriorLpNorm_eq_eLpNorm hp]
  have H:=g.memLp (ENNReal.ofReal p) (by simp [hp]) volume
  refine ⟨?_,H.eLpNorm_lt_top⟩
  apply bot_lt_iff_ne_bot.mpr
  intro h
  have hg:(g:ℝ→ℂ)=ᵐ[volume] 0:=(eLpNorm_eq_zero_iff (by simp [hp])).mp h
  have h0:g=0:=by
    ext x
    exact congrFun (Measure.eq_of_ae_eq hg g.continuous continuous_const) x
  have he:=shortWeightedInverse s γ f
  change shortWeightedInput (-s) (-γ) g=f at he
  rw [h0] at he
  unfold shortWeightedInput at he
  rw [map_zero] at he
  exact hf he.symm

theorem shortInteriorExactRate_paper {α T:ℝ}(hα:0<α)(hT:0<T)(p q s γ:ℝ):
    shortInteriorExactRate α p q s γ T=
      if s<1/p-1/q+α then T^((s-(1/p-1/q))/α)*shortInteriorLog (T^(-1/α))^(-γ)
      else if s=1/p-1/q+α then T*max 1 (shortInteriorLog (T^(-1/α))^(-γ)) else T:=by
  unfold shortInteriorExactRate
  split_ifs <;> try rfl
  rw [←Real.rpow_mul hT.le]
  congr 2
  field_simp
  <;> ring

def shortInteriorOperatorNorm (α s γ p q T:ℝ):ℝ≥0∞:=
  ⨆ f:{f:GlideSchwartz//f≠0},shortInteriorMaxNorm α T q f.val / shortInteriorLpNorm p (shortWeightedInput s γ f.val)

def shortInteriorPositiveOperatorNorm (α s γ p q T:ℝ):ℝ≥0∞:=
  ⨆ f:{f:GlideSchwartz//f≠0},shortInteriorPositiveMaxNorm α T q f.val / shortInteriorLpNorm p (shortWeightedInput s γ f.val)

theorem shortInteriorOperatorNorm_positive_le {α s γ p q T:ℝ}(hq:0<q):
    shortInteriorPositiveOperatorNorm α s γ p q T≤ shortInteriorOperatorNorm α s γ p q T:=by
  unfold shortInteriorPositiveOperatorNorm shortInteriorOperatorNorm
  apply iSup_le
  intro f
  exact (ENNReal.div_le_div_right (shortInteriorPositiveMaxNorm_le hq f.val) _).trans (le_iSup (fun g:{f:GlideSchwartz//f≠0}=>shortInteriorMaxNorm α T q g.val / shortInteriorLpNorm p (shortWeightedInput s γ g.val)) f)

theorem shortInterior_operator_rates {α p q s s₀ γ:ℝ}(hα:0<α)(hα1:α≤1)(hp:1<p)(hpq:p≤q)
    (hs:0<s-s₀∨s=s₀∧0≤γ)(hUnit:ShortInteriorUnitBound α s₀ p q)(hUnitW:ShortInteriorUnitWeighted α s γ p q):
    ∃c C:ℝ,0<c ∧ 0<C ∧ ∀T∈Ioc (0:ℝ) (1/2),
      ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)≤ shortInteriorPositiveOperatorNorm α s γ p q T ∧
      shortInteriorPositiveOperatorNorm α s γ p q T≤ shortInteriorOperatorNorm α s γ p q T ∧
      shortInteriorOperatorNorm α s γ p q T≤ENNReal.ofReal (C*shortInteriorExactRate α p q s γ T):=by
  obtain ⟨c,C,hc,hC,h⟩:=shortInterior_rates_exact hα hα1 hp hpq hs hUnit hUnitW
  refine ⟨c,C,hc,hC,?_⟩
  intro T hT
  obtain ⟨hUpper,f,hf,hLower⟩:=h T hT
  have hN:=shortInteriorInputNorm_pos (by linarith:0<p) s γ hf
  refine ⟨?_,shortInteriorOperatorNorm_positive_le (by linarith:0<q),?_⟩
  · unfold shortInteriorPositiveOperatorNorm
    have HD:=ENNReal.div_le_div_right hLower (shortInteriorLpNorm p (shortWeightedInput s γ f))
    rw [ENNReal.mul_div_cancel_right hN.1.ne' hN.2.ne] at HD
    exact HD.trans (le_iSup (fun g:{f:GlideSchwartz//f≠0}=>shortInteriorPositiveMaxNorm α T q g.val / shortInteriorLpNorm p (shortWeightedInput s γ g.val)) ⟨f,hf⟩)
  · unfold shortInteriorOperatorNorm
    apply iSup_le
    intro g
    have hg:=shortInteriorInputNorm_pos (by linarith:0<p) s γ g.property
    exact (ENNReal.div_le_iff hg.1.ne' hg.2.ne).mpr (hUpper g.val)

end
end R532
