module

public import Gap.Geometry.CommonPhysicalEarlyScoreBudget
public import Gap.Moving.PrimitiveNormalBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving YauGap.Endpoint
open scoped ENNReal Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
/-- The normal-score cost of the full common raw source, including
all arbitrarily short heat times before the Pareto part. -/
theorem common_primitive_normal_budget (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t L C : ℝ} (ht : 0 < t) (hC : 0 < C) (htL : t ≤ L)
    (hL : L ≤ 2*cutoffTime t) (htU : 2*t ≤ S.U) (hCut : 4*cutoffTime t ≤ S.U)
    (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : S.scale t x ≤ C*s) :
    let N l := ∫ y,normalHeatScore A l x y*(S.weight y+S.correction l y) ∂weighted ρ
    (∫⁻ l in Ioo 0 L,ENNReal.ofReal (timeKernel t l*l*N l)) ≤
      ENNReal.ofReal ((5/2)*S.scale t x) := by
  intro N
  let w l := l*S.density l x
  let v l := S.scale l x
  let m l := saturatedScale s S.U heatCutoff S.density l x
  let E l := ENNReal.ofReal (timeKernel t l*l*N l)
  have hv₀ := (S.temporal hs hx ht htU).1
  have htU' : t < S.U := by linarith only [ht,htU]
  obtain ⟨hm,hP,_,B,hB,hBound⟩ := S.density_measurable_bounded hs hx
  have hDer (l : ℝ) (hl : l ∈ Ioc 0 t) :
      DifferentiableAt ℝ w l ∧ 0 ≤ deriv w l ∧ l*N l ≤ deriv w l := by
    obtain ⟨hd,_,hN,hD⟩ := actual_common_weight_normal_score S hs hl.1 (hl.2.trans_lt htU') hx
    have hNl : 0 ≤ N l := integral_nonneg_of_ae hN
    have hw : 0 ≤ w l := mul_nonneg hl.1.le (hP l hl.1)
    have hLe : l*N l ≤ deriv w l := by
      apply le_of_mul_le_mul_left _ hl.1
      calc
        l*(l*N l) = l^2*N l := by ring
        _ ≤ _ := hD.trans (sub_le_self _ (mul_nonneg (by norm_num) hw))
    exact ⟨hd,(mul_nonneg hl.1.le hNl).trans hLe,hLe⟩
  have hzero : w 0 = 0 := zero_mul _
  have hCont : ContinuousOn w (Icc 0 t) := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with h₀|h₀
    · subst l
      rw [ContinuousWithinAt,hzero,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      have hlin : Continuous (fun r : ℝ => r*B) := by fun_prop
      have hlim : Tendsto (fun r : ℝ => r*B) (𝓝[Icc 0 t] 0) (𝓝 0) := by
        simpa only [zero_mul] using
          (hlin.continuousAt.continuousWithinAt (s := Icc 0 t) (x := 0)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := Icc 0 t) (a := (0:ℝ))] with l hl
      rcases eq_or_lt_of_le hl.1 with he|he
      · rw [← he,hzero,norm_zero,zero_mul]
      · change ‖l*S.density l x‖ ≤ l*B
        rw [Real.norm_of_nonneg (mul_nonneg he.le (hP l he))]
        exact mul_le_mul_of_nonneg_left (hBound l ⟨he,hl.2.trans htU'.le⟩) he.le
    · exact (hDer l ⟨h₀,hl.2⟩).1.continuousAt.continuousWithinAt
  have hMono : MonotoneOn w (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hCont
    · intro l hl
      rw [interior_Icc] at hl
      exact (hDer l ⟨hl.1,hl.2.le⟩).1.differentiableWithinAt
    · intro l hl
      rw [interior_Icc] at hl
      exact (hDer l ⟨hl.1,hl.2.le⟩).2.1
  have hMono' : MonotoneOn w (uIcc 0 t) := by simpa only [uIcc_of_le ht.le] using hMono
  have hDI := hMono'.intervalIntegrable_deriv
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hCont
    (fun l hl => (hDer l ⟨hl.1,hl.2.le⟩).1.hasDerivAt) hDI
  rw [intervalIntegral.integral_of_le ht.le,hzero,sub_zero] at hFt
  have hLinear := actual_common_central_early_linear S hs ht hC htU hCut htSmall hSmall hx hv
  have hRaw : w t ≤ (3/2)*v t := by
    have hMono (l : ℝ) (hl : l ∈ Icc t S.U) : w t ≤ w l :=
      (le_mul_of_one_le_left (mul_nonneg ht.le (hP t ht))
        (Real.one_le_rpow ((one_le_div ht).mpr hl.1) (by norm_num : (0:ℝ) ≤ 199/400))).trans
        (S.density_growth hs.le hx ht hl.1 hl.2)
    exact movingScale_raw_le_of_small_ceiling hs hP hm ht htU'.le hMono (hLinear t ⟨ht,htL.trans hL⟩).1
  have he₁ : (∫⁻ l in Ioc 0 t,E l) ≤ ENNReal.ofReal ((3/2)*v t) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have h₁ : (∫⁻ l in Ioo 0 t,E l) ≤ ∫⁻ l in Ioo 0 t,ENNReal.ofReal (deriv w l) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with l hl
      unfold E
      rw [timeKernel_eq_one hl.1 hl.2.le,one_mul]
      exact ENNReal.ofReal_le_ofReal (hDer l ⟨hl.1,hl.2.le⟩).2.2
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hDI
    have hi₀ : IntegrableOn (deriv w) (Ioo 0 t) := by rwa [IntegrableOn,restrict_Ioo_eq_restrict_Ioc]
    have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] deriv w :=
      (ae_restrict_mem measurableSet_Ioo).mono fun l hl => (hDer l ⟨hl.1,hl.2.le⟩).2.1
    rw [← ofReal_integral_eq_lintegral_ofReal hi₀ hp,restrict_Ioo_eq_restrict_Ioc,hFt] at h₁
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact h₁.trans (ENNReal.ofReal_le_ofReal hRaw)
  have he₂ : (∫⁻ l in Ioc t L,E l) ≤ ENNReal.ofReal (v t) := by
    have hScore := actual_common_central_early_score_budget S hs ht hC htL hL
      htU hCut htSmall hSmall hx hv
    change (∫⁻ l in Ioc t L,ENNReal.ofReal (movingHeatTimeDensity t l*(l^2*N l))) ≤
      ENNReal.ofReal (t*deriv v t-(49/100 : ℝ)*v t) at hScore
    have hD : t*deriv v t-(49/100 : ℝ)*v t ≤ 96*v t := by
      rw [(S.scale_hasDerivAt hs hx ht htU').deriv]
      change t*(96*(v t-m t)/t)-(49/100 : ℝ)*v t ≤ _
      have hM : 0 ≤ m t := by
        change 0 ≤ saturatedScale s S.U heatCutoff S.density t x
        rw [(hLinear t ⟨ht,htL.trans hL⟩).2]
        exact mul_nonneg ht.le (hP t ht)
      have he : t*(96*(v t-m t)/t) = 96*(v t-m t) := by field_simp [ht.ne']
      rw [he]
      linarith only [hM,hv₀.le]
    have heq : (∫⁻ l in Ioc t L,ENNReal.ofReal (96*(timeKernel t l*l*N l))) =
        ∫⁻ l in Ioc t L,ENNReal.ofReal (movingHeatTimeDensity t l*(l^2*N l)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc t L) measurableSet_Ioc] with l hl
      have hl₀ := ht.trans hl.1
      congr 1
      rw [timeKernel_eq_power ht.le hl₀ hl.1.le]
      unfold movingHeatTimeDensity
      rw [div_pow,show l^97 = l^96*l by ring]
      field_simp [hl₀.ne']
    rw [← heq] at hScore
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96)] at hScore
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hScore
    have h := hScore.trans (ENNReal.ofReal_le_ofReal hD)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96)] at h
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : ENNReal.ofReal 96 ≠ 0) ENNReal.ofReal_ne_top).mp h
  have hDisj : Disjoint (Ioc 0 t) (Ioc t L) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2
  change (∫⁻ l in Ioo 0 L,E l) ≤ _
  rw [restrict_Ioo_eq_restrict_Ioc,← Ioc_union_Ioc_eq_Ioc ht.le htL,lintegral_union measurableSet_Ioc hDisj]
  refine (add_le_add he₁ he₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hv₀.le) hv₀.le]
  congr 1
  ring

end YauGap.Geometry
