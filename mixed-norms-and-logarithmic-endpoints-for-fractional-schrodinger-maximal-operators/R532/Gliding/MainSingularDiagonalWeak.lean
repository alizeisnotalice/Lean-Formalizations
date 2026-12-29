module
public import R532.Gliding.MainSingularWeakSet
public import R532.Gliding.FirstTruncated

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularCritical_one_one {α:ℝ}(hα:0<α):actualMixedCriticalOrder α 1 1=α/2:=by
  have H:=mainSingularCritical_eq_output hα (b:=1) le_rfl
  rw [ENNReal.ofReal_one] at H
  rw [H]
  unfold shortRatesEndpointCritical
  rw [one_div_one,sub_self,mul_zero,zero_add,max_eq_right (by positivity)]

theorem mainSingularWeak_diagonal_zero_fail {α:ℝ}(hα:0<α)(hα1:α<1){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ¬actualMixedWeakBound α (α/2) 0 0 0 1 1 U:=by
  intro H
  obtain ⟨D,hD,hB⟩:=actualMixedWeak_real_test H
  obtain ⟨z,hz⟩:=hne
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hU z hz
  let I:=Icc (z-r/2) (z+r/2)
  have hIU:I⊆U:=by
    intro x hx
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hVol:volume I=ENNReal.ofReal r:=by unfold I;rw [Real.volume_Icc,show z+r/2-(z-r/2)=r by ring]
  let B:=|z|+r+1
  have hB1:1≤B:=by unfold B;linarith [abs_nonneg z]
  have hl: -B≤z-r/2:=by unfold B;linarith [neg_abs_le z]
  have hu:z+r/2≤B:=by unfold B;linarith [le_abs_self z]
  let η:=r/4
  have hη:0<η:=by positivity
  obtain ⟨c,hc,C,hC,hR⟩:=actual_first_endpoint_truncated_rate hα hα1 (a:=1/4) (by norm_num) hB1 hη
  have hLim:Tendsto (fun M:ℝ=>c*Real.log (Real.log M)) atTop atTop:=by
    exact (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
  obtain ⟨M,hRM,hLarge⟩:= (hR.and (hLim.eventually_gt_atTop (D*C/η+1))).exists
  obtain ⟨f,T,E,_,hE,hNorm,_,hT,hLower,hCover⟩:=hRM
  let P:=E∩I
  have hP:MeasurableSet P:=hE.inter measurableSet_Icc
  have hPU:P⊆U:=(inter_subset_right.trans hIU)
  have hPfin:volume P<∞:=(measure_mono inter_subset_right).trans_lt (by rw [hVol];exact ENNReal.ofReal_lt_top)
  have hVolL:=hCover (z-r/2) (z+r/2) hl hu
  change ENNReal.ofReal (1/2)*volume I≤volume P+ENNReal.ofReal η at hVolL
  rw [hVol,←ENNReal.ofReal_mul (by norm_num:0≤(1/2:ℝ))] at hVolL
  have hFin:volume P+ENNReal.ofReal η<∞:=ENNReal.add_lt_top.mpr ⟨hPfin,ENNReal.ofReal_lt_top⟩
  have hVolReal:=ENNReal.toReal_mono hFin.ne hVolL
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add hPfin.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hη.le] at hVolReal
  have hMass:η≤volume.real P:=by
    change η≤(volume P).toReal
    unfold η at *
    linarith only [hVolReal]
  have hP0:0<volume P:=ENNReal.toReal_pos_iff.mp (hη.trans_le hMass) |>.1
  let g:=shortWeightedInput (α/2) 0 f
  let ell:=c*Real.log (Real.log M)
  have hell:0<ell:=by
    have H':0≤D*C/η:=by positivity
    unfold ell
    linarith only [H',hLarge]
  have hG:eLpNorm g 1 volume=ENNReal.ofReal ‖g.toLp 1‖:=by
    rw [SchwartzMap.norm_toLp_one,eLpNorm_one_eq_lintegral_eNorm g.continuous.aestronglyMeasurable,←ofReal_integral_norm_eq_lintegral_eNorm g.integrable]
  have hNorm':(eLpNorm g 1 volume).toReal≤C:=by
    rw [hG,ENNReal.toReal_ofReal (norm_nonneg _)]
    exact hNorm
  have hPoint:∀x∈P,ENNReal.ofReal ell≤actualEndpointMaximal α (α/2) 0 0 0 g x:=by
    intro x hx
    obtain ⟨q,hq,hL⟩:=hLower x hx.1
    have ht:|(q:ℝ)|≤1:=by have h:=hT q hq;rw [abs_of_pos (by linarith [h.1])];linarith [h.2]
    rw [shortObserve_endpointMultiplier] at hL
    exact (ENNReal.ofReal_le_ofReal hL).trans (actualEndpoint_maximal_norm_le hα (by positivity) ht 0 0 0 x g)
  have HH:=hB g P hP hPU hP0 hPfin ell hell hPoint
  have hOne:(1/(1:ℝ≥0∞)).toReal=1:=by norm_num
  rw [hOne,Real.rpow_one] at HH
  have hEta:ell*η≤D*C:=(mul_le_mul_of_nonneg_left hMass hell.le).trans (HH.trans (mul_le_mul_of_nonneg_left hNorm' hD.le))
  have hBad:D*C/η<ell:=by unfold ell;linarith
  exact (not_le_of_gt ((div_lt_iff₀ hη).mp hBad)) hEta

theorem mainSingularWeak_diagonal_fail {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:γ≤0){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty):
    ¬actualMixedWeakBound α (α/2) γ 0 0 1 1 U:=by
  intro H
  have hγ0:0≤γ:=actualMixed_necessary_critical_log hα hα1 le_rfl hU hne (by rw [mainSingularCritical_one_one hα];exact H)
  have hEq:γ=0:=le_antisymm hγ hγ0
  rw [hEq] at H
  exact mainSingularWeak_diagonal_zero_fail hα hα1 hU hne H

end
end R532
