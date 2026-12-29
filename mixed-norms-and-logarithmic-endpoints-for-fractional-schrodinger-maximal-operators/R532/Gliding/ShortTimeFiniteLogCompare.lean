module
public import R532.Gliding.ShortTimeFiniteLogMass

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

theorem shortSmallLogDensity_compare {β:ℝ}(hβ:1<β):
    ∃c>0,∀z:ℝ,0<z→Real.exp 1≤1/z→
      c*shortSmallLogModel β z≤shortSmallLogDensity β z ∧
      shortSmallLogDensity β z≤shortSmallLogModel β z:=by
  let C:=1+Real.log (Real.exp 1+2)
  have hC:1≤C:=by unfold C;have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1]);linarith
  refine ⟨C^(-β),by positivity,?_⟩
  intro z hz hN
  have hN₁:1≤1/z:=(Real.one_le_exp (by norm_num)).trans hN
  have hL:1≤Real.log (1/z):=(Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _) hN)
  have hL₀:0<Real.log (1/z):=zero_lt_one.trans_le hL
  obtain ⟨hComp,hComp'⟩:=glideLogLevel_one_bounds hN₁
  have hComp'':actualLogLevel 1 (1/z)≤C*Real.log (1/z):=by
    have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    unfold C;nlinarith only [hComp',mul_le_mul_of_nonneg_left hL H]
  unfold shortSmallLogDensity shortSmallLogModel
  constructor
  · calc
      _=z⁻¹*(C*Real.log (1/z))^(-β):=by rw [Real.mul_rpow (zero_le_one.trans hC) hL₀.le];ring
      _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (actualLogLevel_pos 1 _) hComp'' (by linarith)) (inv_nonneg.mpr hz.le)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL₀ hComp (by linarith)) (inv_nonneg.mpr hz.le)

theorem shortSmallLogDensity_mass {β:ℝ}(hβ:1<β):
    ∃c>0,∀R:ℝ,0<R→Real.exp 1≤1/R→
      IntegrableOn (shortSmallLogDensity β) (Ioc 0 R) ∧
      c*((Real.log (1/R))^(1-β)/(β-1))≤(∫z in Ioc (0:ℝ) R,shortSmallLogDensity β z) ∧
      (∫z in Ioc (0:ℝ) R,shortSmallLogDensity β z)≤(Real.log (1/R))^(1-β)/(β-1):=by
  obtain ⟨c,hc,hCompare⟩:=shortSmallLogDensity_compare hβ
  refine ⟨c,hc,?_⟩
  intro R hR hR'
  have hR₁:R<1:=by
    have H:1<1/R:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hR'
    linarith only [(lt_div_iff₀ hR).mp H]
  obtain ⟨hI,hEq⟩:=shortSmallLogModel_mass hβ hR hR₁
  have hC:ContinuousOn (shortSmallLogDensity β) (Ioi 0):=by
    unfold shortSmallLogDensity
    have H:ContinuousOn (fun z:ℝ=>1/z) (Ioi 0):=continuousOn_const.div continuousOn_id (fun z hz=>hz.ne')
    have HD:ContinuousOn (fun z:ℝ=>z) (Ioi 0):=continuousOn_id
    have HL:ContinuousOn (fun z:ℝ=>actualLogLevel 1 (1/z)) (Ioi 0):=(actualLogLevel_smooth 1).continuous.comp_continuousOn H
    exact (HD.inv₀ (fun z hz=>hz.ne')).mul (HL.rpow_const (fun z hz=>Or.inl (actualLogLevel_pos 1 _).ne'))
  have hPos:∀z∈Ioc (0:ℝ) R,0≤shortSmallLogDensity β z:=by
    intro z hz;unfold shortSmallLogDensity
    exact mul_nonneg (inv_nonneg.mpr hz.1.le) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _)
  have hP:∀z∈Ioc (0:ℝ) R,c*shortSmallLogModel β z≤shortSmallLogDensity β z ∧ shortSmallLogDensity β z≤shortSmallLogModel β z:=
    fun z hz=>hCompare z hz.1 (hR'.trans (one_div_le_one_div_of_le hz.1 hz.2))
  have hD:IntegrableOn (shortSmallLogDensity β) (Ioc 0 R):=hI.mono' ((hC.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    rw [Real.norm_of_nonneg (hPos z hz)]
    exact (hP z hz).2)
  refine ⟨hD,?_,?_⟩
  · rw [←hEq,←integral_const_mul]
    apply integral_mono_ae (hI.const_mul c) hD
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    exact (hP z hz).1
  · rw [←hEq]
    apply integral_mono_ae hD hI
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    exact (hP z hz).2

theorem shortSmallLogDensity_rate {β k:ℝ}(hβ:1<β)(hk:0<k):
    ∃c>0,∃C>0,∀ᶠ A:ℝ in atTop,
      c*(actualLogLevel 1 A)^(1-β)≤(∫z in Ioc (0:ℝ) (A^(-k)),shortSmallLogDensity β z) ∧
      (∫z in Ioc (0:ℝ) (A^(-k)),shortSmallLogDensity β z)≤C*(actualLogLevel 1 A)^(1-β):=by
  obtain ⟨c,hc,hMass⟩:=shortSmallLogDensity_mass hβ
  let B:=1+Real.log (Real.exp 1+2)
  have hB:1≤B:=by unfold B;have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1]);linarith
  refine ⟨c*k^(1-β)/(β-1),by positivity,k^(1-β)/(β-1)*B^(β-1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),(tendsto_rpow_atTop hk).eventually_ge_atTop (Real.exp 1)] with A hA hAk
  have hA₁:1<A:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hA
  have hA₀:0<A:=zero_lt_one.trans hA₁
  have hR:0<A^(-k):=Real.rpow_pos_of_pos hA₀ _
  have hInv:1/A^(-k)=A^k:=by rw [Real.rpow_neg hA₀.le,one_div,inv_inv]
  obtain ⟨_,hLow,hUp⟩:=hMass (A^(-k)) hR (by rw [hInv];exact hAk)
  rw [hInv,Real.log_rpow hA₀,Real.mul_rpow hk.le (Real.log_pos hA₁).le] at hLow hUp
  obtain ⟨hL,hL'⟩:=glideLogLevel_one_bounds hA₁.le
  have hRate₁:(actualLogLevel 1 A)^(1-β)≤(Real.log A)^(1-β):=Real.rpow_le_rpow_of_nonpos (Real.log_pos hA₁) hL (by linarith)
  have hLog:1≤Real.log A:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hA
  have hCmp:actualLogLevel 1 A≤B*Real.log A:=by
    have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    unfold B;nlinarith only [hL',mul_le_mul_of_nonneg_left hLog H]
  have hRate₂:(Real.log A)^(1-β)≤B^(β-1)*(actualLogLevel 1 A)^(1-β):=by
    have H:actualLogLevel 1 A/B≤Real.log A:=(div_le_iff₀ (zero_lt_one.trans_le hB)).mpr (by linarith only [hCmp])
    have H':=Real.rpow_le_rpow_of_nonpos (div_pos (actualLogLevel_pos 1 A) (zero_lt_one.trans_le hB)) H (show 1-β≤0 by linarith)
    rw [Real.div_rpow (actualLogLevel_pos 1 A).le (zero_le_one.trans hB),div_eq_mul_inv,←Real.rpow_neg (zero_le_one.trans hB),show -(1-β)=β-1 by ring,mul_comm] at H'
    exact H'
  constructor
  · refine (mul_le_mul_of_nonneg_left hRate₁ (by positivity)).trans ?_
    exact (le_of_eq (by ring)).trans hLow
  · refine hUp.trans ?_
    calc
      _=(k^(1-β)/(β-1))*(Real.log A)^(1-β):=by ring
      _≤(k^(1-β)/(β-1))*(B^(β-1)*(actualLogLevel 1 A)^(1-β)):=mul_le_mul_of_nonneg_left hRate₂ (by positivity)
      _=_:=by ring

end
end R532
