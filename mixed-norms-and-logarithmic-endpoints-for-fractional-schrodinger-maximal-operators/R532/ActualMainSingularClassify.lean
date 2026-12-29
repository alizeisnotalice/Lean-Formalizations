module
public import R532.ActualMainCriticalClassify
public import R532.MixedNecessityGlobalFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_singular_output_finite {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {q:ℝ≥0∞}(hq:1<q)(hqt:q≠⊤){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainPaperStrongBound α (actualMixedCriticalOrder α 1 q) γ 0 0 1 q U↔(1/q).toReal<γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α 1 q) γ 0 0 1 q U↔0≤γ):=by
  let b:=q.toReal
  have hb:1<b:=by simpa using ENNReal.toReal_strict_mono hqt hq
  have he:ENNReal.ofReal b=q:=ENNReal.ofReal_toReal hqt
  have hT:(1/q).toReal=1/b:=by simp only [b,one_div,ENNReal.toReal_inv]
  rw [hT,←he]
  exact ⟨actual_main_singular_output_critical hα hα1 hb.le hU hne,
    actual_main_singular_output_weak_critical hα hα1 hb hU hne⟩

theorem actualMain_singular_input_infty {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {p:ℝ≥0∞}(hp:1<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainPaperStrongBound α (actualMixedCriticalOrder α p ⊤) γ 0 0 p ⊤ U↔(1/(ENNReal.conjExponent p)).toReal<γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α p ⊤) γ 0 0 p ⊤ U↔(1/(ENNReal.conjExponent p)).toReal<γ):=by
  let q:=ENNReal.conjExponent p
  have hq:1≤q:=by unfold q ENNReal.conjExponent;exact le_self_add
  have hqt:q≠⊤:=by
    unfold q ENNReal.conjExponent
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp).ne')⟩).ne
  let b:=q.toReal
  have hb:1≤b:=by simpa using ENNReal.toReal_mono hqt hq
  have he:ENNReal.ofReal b=q:=ENNReal.ofReal_toReal hqt
  haveI:ENNReal.HolderConjugate (ENNReal.ofReal b) p:=by
    rw [he];exact (ENNReal.HolderConjugate.conjExponent hp.le).symm
  change (_↔(1/q).toReal<γ)∧(_↔(1/q).toReal<γ)
  have hT:(1/q).toReal=1/b:=by simp only [b,one_div,ENNReal.toReal_inv]
  rw [hT]
  exact actual_main_singular_input_critical hα hα1 hb hU hne

theorem actualMain_singular_both_infty {α γ:ℝ}(hα:0<α)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainPaperStrongBound α (actualMixedCriticalOrder α 1 ⊤) γ 0 0 1 ⊤ U↔1<γ)∧
      (actualMixedWeakBound α (actualMixedCriticalOrder α 1 ⊤) γ 0 0 1 ⊤ U↔1<γ):=
  actual_main_singular_infty_critical hα hU hne

theorem actualMain_singular_both_one {α γ:ℝ}(hα:0<α)(hα1:α<1)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    (mainPaperStrongBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U↔1<γ)∧
      (γ≤0→¬actualMixedWeakBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U)∧
      (1<γ→actualMixedWeakBound α (actualMixedCriticalOrder α 1 1) γ 0 0 1 1 U):=by
  have H:=actual_main_singular_output_critical (b:=1) (γ:=γ) hα hα1 le_rfl hU hne
  rw [ENNReal.ofReal_one,one_div_one] at H
  exact ⟨H,actual_main_singular_diagonal_weak_critical hα hα1 hU hne⟩

end
end R532
