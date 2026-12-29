module
public import R532.Gliding.MainSingularStrongFinite

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def mainSingularRadialCutoff (k R:ℝ)(x:ℝ):ℝ:=(Ioc 0 R).indicator (fun z:ℝ=>|z|^(-k)) x

theorem mainSingularRadialCutoff_nonneg (k R x:ℝ):0≤mainSingularRadialCutoff k R x:=by
  unfold mainSingularRadialCutoff
  by_cases h:x∈Ioc 0 R
  · rw [indicator_of_mem h];exact Real.rpow_nonneg (abs_nonneg _) _
  · simp [indicator_of_notMem h]

theorem mainSingularRadialCutoff_measurable (k R:ℝ):Measurable (mainSingularRadialCutoff k R):=
  (shortNonneg_rpow_measurable continuous_abs.measurable abs_nonneg (-k)).indicator measurableSet_Ioc

theorem mainSingularRadialCutoff_integral {k R:ℝ}(hk:k<1)(hR:0<R):
    (∫⁻ x,ENNReal.ofReal (mainSingularRadialCutoff k R x))=ENNReal.ofReal (R^(1-k)/(1-k)):=by
  have hp:0<1-k:=by linarith
  obtain ⟨hI,hEq⟩:=actualBlowup_radial_power_integral hp hR
  have H:IntegrableOn (fun x:ℝ=>|x|^(-k)) (Ioc 0 R):=by
    refine hI.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    change x^(1-k-1)=|x|^(-k)
    rw [abs_of_pos hx.1,show 1-k-1= -k by ring]
  have hP:Integrable (mainSingularRadialCutoff k R):=H.integrable_indicator measurableSet_Ioc
  rw [←ofReal_integral_eq_lintegral_ofReal hP (ae_of_all _ (mainSingularRadialCutoff_nonneg k R))]
  congr 1
  unfold mainSingularRadialCutoff
  rw [integral_indicator measurableSet_Ioc,←hEq]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [abs_of_pos hx.1,show 1-k-1= -k by ring]

theorem mainSingularNear_point_bound {α s γ b R x:ℝ}(hb:0<b)(hγ:0≤γ)(hκ:actualKernelKappa α s=1/b)(hR:0<R):
    mainSingularNear α s γ x≤mainSingularRadialCutoff (1/b) R x+mainSingularRadialCutoff (1/b) R (-x)+R^(-(1/b)):=by
  have hP:=mainSingularRadialCutoff_nonneg (1/b) R x
  have hQ:=mainSingularRadialCutoff_nonneg (1/b) R (-x)
  have hPow:=Real.rpow_nonneg hR.le (-(1/b))
  unfold mainSingularNear shortTimeNearEnvelope
  by_cases h:0< |x| ∧ |x|≤1/1
  · rw [if_pos h,Real.one_rpow,one_mul,hκ]
    have hL:1≤(actualLogLevel 1 (1/|x|))^γ:=Real.one_le_rpow (actualLogLevel_ge_one 1 _) hγ
    have H:|x|^(-(1/b))/(actualLogLevel 1 (1/|x|))^γ≤|x|^(-(1/b)):=div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hL
    refine H.trans ?_
    by_cases hx:|x|≤R
    · rcases le_total 0 x with H'|H'
      · have hMem:x∈Ioc 0 R:=⟨by simpa only [abs_of_nonneg H'] using h.1,by simpa only [abs_of_nonneg H'] using hx⟩
        have hE:mainSingularRadialCutoff (1/b) R x=|x|^(-(1/b)) :=by unfold mainSingularRadialCutoff;rw [indicator_of_mem hMem]
        rw [←hE]
        linarith
      · have hMem:-x∈Ioc 0 R:=⟨by rw [←abs_of_nonpos H'];exact h.1,by rwa [←abs_of_nonpos H']⟩
        have hE:mainSingularRadialCutoff (1/b) R (-x)=|x|^(-(1/b)):=by unfold mainSingularRadialCutoff;rw [indicator_of_mem hMem,abs_neg]
        rw [←hE]
        linarith
    · have H':|x|^(-(1/b))≤R^(-(1/b)):=Real.rpow_le_rpow_of_nonpos hR (le_of_not_ge hx) (neg_nonpos.mpr (one_div_nonneg.mpr hb.le))
      exact H'.trans (le_add_of_nonneg_left (add_nonneg hP hQ))
  · rw [if_neg h]
    positivity

/-- The true critical near kernel has restricted integral bounded by a
power of the actual Lebesgue measure, uniformly in translations. -/
theorem mainSingularNear_set_bound {α s γ b:ℝ}(hb:1<b)(hγ:0≤γ)(hκ:actualKernelKappa α s=1/b)
    {U:Set ℝ}(hU:MeasurableSet U)(hU0:0<volume U)(hUfin:volume U<∞)(y:ℝ):
    (∫⁻ x in U,ENNReal.ofReal (mainSingularNear α s γ (x-y)))≤
      ENNReal.ofReal ((2/(1-1/b)+1)*(volume.real U)^(1-1/b)):=by
  let m:=volume.real U
  have hm:0<m:=ENNReal.toReal_pos hU0.ne' hUfin.ne
  let k:=1/b
  have hk:0<k:=one_div_pos.mpr (zero_lt_one.trans hb)
  have hk1:k<1:=(div_lt_one (zero_lt_one.trans hb)).mpr hb
  let J:=mainSingularRadialCutoff k m
  let P:=fun x:ℝ=>ENNReal.ofReal (J (x-y))
  let Q:=fun x:ℝ=>ENNReal.ofReal (J (y-x))
  let D:=ENNReal.ofReal (m^(-k))
  have hJ:Measurable (fun z=>ENNReal.ofReal (J z)):=ENNReal.continuous_ofReal.measurable.comp (mainSingularRadialCutoff_measurable k m)
  have hP:Measurable P:=hJ.comp (measurable_id.sub measurable_const)
  have hQ:Measurable Q:=hJ.comp (measurable_const.sub measurable_id)
  have H:∀x,ENNReal.ofReal (mainSingularNear α s γ (x-y))≤P x+Q x+D:=by
    intro x
    have HH:=mainSingularNear_point_bound (x:=x-y) (zero_lt_one.trans hb) hγ hκ hm
    rw [neg_sub] at HH
    refine (ENNReal.ofReal_le_ofReal HH).trans_eq ?_
    rw [ENNReal.ofReal_add (add_nonneg (mainSingularRadialCutoff_nonneg k m _) (mainSingularRadialCutoff_nonneg k m _)) (Real.rpow_nonneg hm.le _),
      ENNReal.ofReal_add (mainSingularRadialCutoff_nonneg k m _) (mainSingularRadialCutoff_nonneg k m _)]
  have hA:(∫⁻ x in U,P x)≤ENNReal.ofReal (m^(1-k)/(1-k)):=by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
    unfold P
    rw [shortLIntegral_translate _ hJ y,mainSingularRadialCutoff_integral hk1 hm]
  have hB:(∫⁻ x in U,Q x)≤ENNReal.ofReal (m^(1-k)/(1-k)):=by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
    have HE:(∫⁻ x,Q x)=∫⁻ x,ENNReal.ofReal (J x):=(volume:Measure ℝ).measurePreserving_sub_left y |>.lintegral_comp hJ
    rw [HE,mainSingularRadialCutoff_integral hk1 hm]
  have hmEq:volume U=ENNReal.ofReal m:=(ENNReal.ofReal_toReal hUfin.ne).symm
  have hc:(∫⁻ _x:ℝ in U,D)=ENNReal.ofReal (m^(1-k)):=by
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,hmEq,←ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _)]
    congr 1
    calc
      _=m^(-k)*m^(1:ℝ):=by rw [Real.rpow_one]
      _=m^(1-k):=by rw [←Real.rpow_add hm,show -k+1=1-k by ring]
  have hC:(∫⁻ x in U,P x+Q x+D)≤ENNReal.ofReal ((2/(1-k)+1)*m^(1-k)):=by
    have hPQ:Measurable (fun x=>P x+Q x):=hP.add hQ
    rw [lintegral_add_left hPQ,lintegral_add_left hP,hc]
    refine (add_le_add (add_le_add hA hB) (le_refl (ENNReal.ofReal (m^(1-k))))).trans_eq ?_
    rw [←ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hm.le _) (by linarith)) (div_nonneg (Real.rpow_nonneg hm.le _) (by linarith)),
      ←ENNReal.ofReal_add (add_nonneg (div_nonneg (Real.rpow_nonneg hm.le _) (by linarith)) (div_nonneg (Real.rpow_nonneg hm.le _) (by linarith)))]
    congr 1
    ring
    all_goals exact Real.rpow_nonneg hm.le _
  exact (lintegral_mono H).trans hC

end
end R532
