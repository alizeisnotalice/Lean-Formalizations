module
public import R532.LargeDiagonalGlobalStrong
public import R532.ActualDiagonalCriticalEndpoint
public import R532.ActualAnnularFractionalUnconditional
public import R532.ActualCrossingRationalMax
public import R532.ActualMixedWeakTests
public import R532.ActualFocusingStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem largeDiagonalCritical_linearized {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r):
    ∃D≥0,∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖actualEndpointMultiplier α (α*(1/2-1/p)) 0 0 0 (T x) x g‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  simp_rw[←diagonalGlobal_endpoint_eq]
  exact largeDiagonal_global_strong hα hα1 hp hpr actual_full_annular_broad_law

theorem largeDiagonalCritical_maximal_of_holder {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r):
    ∃D≥0,∀g:LinePacket,(∫⁻x,actualEndpointMaximal α (α*(1/2-1/p)) 0 0 0 g x^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  obtain ⟨D,hD,hBound⟩:=largeDiagonalCritical_linearized hα hα1 hp hpr
  refine ⟨D,hD,?_⟩
  intro g
  let s:=α*(1/2-1/p)
  have hs:0<s:=by
    unfold s
    apply mul_pos hα
    have H:1/p<1/2:=(div_lt_div_iff_of_pos_left (by norm_num) (by linarith:0<p) (by norm_num:0<(2:ℝ))).mpr (by linarith)
    linarith
  have hp0:0<p:=by linarith
  let Φ:=fun t x=>actualEndpointMultiplier α s 0 0 0 t x g
  have hΦ:Continuous (fun z:ℝ×ℝ=>Φ z.1 z.2):=actualEndpoint_multiplier_continuous hα hs 0 0 0 g
  let B:=1*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  change (∫⁻x,(actualRationalMax Φ x)^p)≤_
  refine actualRationalMax_strong_power hp0 Φ hΦ (B:=B) ?_ ?_
  · intro t x ht
    have H:=actualCrossingCutoffMultiplier_bound hα hs (fun _=>1) continuous_const (B:=1) (by norm_num)
      (fun ξ=>by rw [norm_one]) t x g
    have he:Φ t x=actualCrossingCutoffMultiplier α s (fun _=>1) t x g:=by
      unfold Φ actualEndpointMultiplier actualCrossingCutoffMultiplier
      simp only [one_mul]
    rwa [he]
  · intro T hT ht
    exact hBound T hT ht g

theorem largeDiagonalCritical_maximal {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p):
    ∃D≥0,∀g:LinePacket,(∫⁻x,actualEndpointMaximal α (α*(1/2-1/p)) 0 0 0 g x^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  have hp1:1<p:=by linarith
  exact largeDiagonalCritical_maximal_of_holder hα hα1 hp ((Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl)

theorem largeDiagonalCritical_strong {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p):
    ∃C:ℝ,0<C∧∀g:LinePacket,eLpNorm (actualEndpointMaximal α (α*(1/2-1/p)) 0 0 0 g) (ENNReal.ofReal p) volume≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨D,hD,H⟩:=largeDiagonalCritical_maximal hα hα1 hp
  have hp0:0<p:=by linarith
  have hs:0<α*(1/2-1/p):=by
    apply mul_pos hα
    have H:1/p<1/2:=(div_lt_div_iff_of_pos_left (by norm_num) (by linarith:0<p) (by norm_num:0<(2:ℝ))).mpr (by linarith)
    linarith
  apply actualMaximal_strong_of_power hα hs hp0 hp0
  refine ⟨ENNReal.ofReal D,ENNReal.ofReal_ne_top,?_⟩
  intro g
  rw [div_self hp0.ne',ENNReal.rpow_one,actualFocusingSchwartz_power g hp0,←ENNReal.ofReal_mul hD]
  exact H g

theorem largeDiagonalCritical_weak {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p):
    actualMixedWeakBound α (α*(1/2-1/p)) 0 0 0 (ENNReal.ofReal p) (ENNReal.ofReal p) univ:=by
  obtain ⟨C,hC,hBound⟩:=largeDiagonalCritical_strong hα hα1 hp
  have hp0:0<p:=by linarith
  have hs:0<α*(1/2-1/p):=by
    apply mul_pos hα
    have H:1/p<1/2:=(div_lt_div_iff_of_pos_left (by norm_num) (by linarith:0<p) (by norm_num:0<(2:ℝ))).mpr (by linarith)
    linarith
  refine ⟨C,hC,?_⟩
  intro g E hE hEU hE0 hEfin ell hell hM
  let M:=actualEndpointMaximal α (α*(1/2-1/p)) 0 0 0 g
  have hMm:Measurable M:=actualEndpointMaximal_measurable hα hs 0 0 0 g
  have HB:(ENNReal.ofReal ell)^p*volume E≤∫⁻x,(M x)^p:=by
    calc
      _=∫⁻x in E,(ENNReal.ofReal ell)^p:=by rw [lintegral_const,Measure.restrict_apply_univ] <;> ac_rfl
      _≤∫⁻x in E,(M x)^p:=lintegral_mono_ae (hM.mono fun x hx=>ENNReal.rpow_le_rpow hx hp0.le)
      _≤_:=lintegral_mono' Measure.restrict_le_self le_rfl
  have H:=ENNReal.rpow_le_rpow HB (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [hp0.ne'],ENNReal.rpow_one] at H
  have hR:((1/ENNReal.ofReal p).toReal)=1/p:=by rw [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp0.le,one_div]
  rw [hR]
  refine H.trans ?_
  have hN:=hBound g
  change eLpNorm M (ENNReal.ofReal p) volume≤_ at hN
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hMm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at hN
  exact hN

end
end R532
