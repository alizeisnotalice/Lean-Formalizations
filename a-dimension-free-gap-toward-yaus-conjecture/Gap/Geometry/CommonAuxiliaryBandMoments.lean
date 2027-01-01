module

public import Gap.Geometry.CommonDensityBandMoment
public import Gap.Geometry.CommonAuxiliaryJets
public import Gap.Moving.ActualAuxiliaryZeroBandMoment
public import Gap.Moving.ActualAuxiliaryBandMoment

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function YauGap.Moving YauGap.Endpoint
open scoped ENNReal Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

private theorem auxiliary_zero_mellin {t : ℝ} (ht : 0 < t) :
    (∫⁻ l in Ioo 0 t, ENNReal.ofReal ((t/l)^(3/4:ℝ)*(l^4:ℝ)/l)) =
      ENNReal.ofReal (t^4/(13/4)) := by
  have hi := timeKernel_short_moment (a := 4) (p := 3/4) ht (by norm_num)
  have he (l : ℝ) (hl : l ∈ Ioo 0 t) :
      timeKernel t l * (t/l)^(3/4:ℝ)*l^(4:ℝ)/l = (t/l)^(3/4:ℝ)*(l^4:ℝ)/l := by
    rw [timeKernel_eq_one hl.1 hl.2.le,one_mul,show l^(4:ℝ) = l^(4:ℕ) from Real.rpow_natCast l 4]
  have hj := hi.1.congr_fun (fun l hl => he l hl) measurableSet_Ioo
  have hB : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun l => (t/l)^(3/4:ℝ)*(l^4:ℝ)/l :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl => by have := hl.1; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hj hB,← setIntegral_congr_fun measurableSet_Ioo he,hi.2]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

private theorem aux_mellin {t : ℝ} (ht : 0 < t) :
    (∫⁻ l in Ioi t, ENNReal.ofReal ((t/l)^96*(l^4:ℝ)/l)) = ENNReal.ofReal (t^4/92) := by
  have hi := timeKernel_long_moment (a := 4) ht le_rfl (by norm_num)
  have he (l : ℝ) (hl : l ∈ Ioi t) :
      timeKernel t l*l^(4:ℝ)/l = (t/l)^96*(l^4:ℝ)/l := by
    rw [timeKernel_eq_power ht.le (ht.trans hl) hl.le,show l^(4:ℝ) = l^(4:ℕ) from Real.rpow_natCast l 4]
  have hj := hi.1.congr_fun (fun l hl => he l hl) measurableSet_Ioi
  have hB : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => (t/l)^96*(l^4:ℝ)/l :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => by have := ht.trans hl; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hj hB,
    ← setIntegral_congr_fun measurableSet_Ioi he,hi.2]
  have hh : t^96*t^(4-96:ℝ) = t^4 := by
    rw [← Real.rpow_natCast,← Real.rpow_add ht]
    norm_num
  rw [hh]
  norm_num


set_option maxHeartbeats 1350000 in
theorem common_auxiliary_zero_band_moment (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let σ := Q.law.restrict (centralBand c₀ C₀ s Q.scale t)
    let H := commonHeatedCorrection Q
    let D := (24*C₀*Real.exp 1935000)*commonCorrectionMass Q*s
    AEMeasurable (fun x => ENNReal.ofReal (∫ l in Ioo 0 t,H l x/l)) σ ∧
    (∫⁻ x,ENNReal.ofReal (∫ l in Ioo 0 t,H l x/l) ∂σ) ≤ ENNReal.ofReal ((D/(13/4))*t^3) := by
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s Q.scale t)
  let H := commonHeatedCorrection Q
  let D := (24*C₀*Real.exp 1935000)*commonCorrectionMass Q*s
  let J := Ioo 0 t
  let S := sphere (0:Amb n) (Real.sqrt n)
  let A₀ := fun l (x : Amb n) => H l x/l
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, A₀ l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, A₀ l x) ∂σ) ≤ ENNReal.ofReal ((D/(13/4))*t^3)
  let : IsFiniteMeasure σ₀ := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ' : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hσ : ∀ᵐ x ∂σ, x ∈ S := hσ'.mono fun x hx => by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have htU' : t ≤ Q.U := by linarith only [ht,htU]
  have hPos (l : ℝ) (hl : 0 < l) (hlt : l ≤ t) (x : Amb n) (hx : x ∈ S) :
      0 ≤ H l x ∧ H l x ≤ (commonCorrectionCap Q*p.upper)*l^4 := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact ⟨(common_auxiliary_score Q hl (hlt.trans htU') hx).2.1,
      (common_raw_gradient_cap Q hs ⟨hl,hlt.trans htU'⟩ hx).2.2⟩
  have hjoint (a : ℝ) (ha : 0 < a) : ContinuousOn (uncurry A₀) (Icc a t ×ˢ S) := by
    have hH : ContinuousOn (fun z : Amb n × ℝ => commonHeatedCorrection Q z.2 z.1)
        ((univ : Set (Amb n)) ×ˢ Icc a Q.U) := (common_auxiliary_jets Q hs ha).1
    have hSwap : Continuous (Prod.swap : ℝ × Amb n → Amb n × ℝ) :=
      continuous_snd.prodMk continuous_fst
    have hMap : MapsTo Prod.swap (Icc a t ×ˢ S) ((univ : Set (Amb n)) ×ˢ Icc a Q.U) :=
      fun z hz => ⟨mem_univ z.2,hz.1.1,hz.1.2.trans htU'⟩
    have hcH := hH.comp hSwap.continuousOn hMap
    change ContinuousOn (uncurry H) (Icc a t ×ˢ S) at hcH
    exact hcH.div continuousOn_fst (fun z hz => (ha.trans_le hz.1.1).ne')
  have hA : ContinuousOn (uncurry A₀) (Icc 0 t ×ˢ S) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1.1 with h₀|h₀
    · have hz₀ : uncurry A₀ z = 0 := by change H z.1 z.2/z.1 = 0; rw [← h₀,div_zero]
      rw [ContinuousWithinAt,hz₀,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      let B := commonCorrectionCap Q*p.upper
      have hc : Continuous (fun w : ℝ × Amb n => B*w.1^3) := by fun_prop
      have hL : Tendsto (fun w : ℝ × Amb n => B*w.1^3) (𝓝[Icc 0 t ×ˢ S] z) (𝓝 0) := by
        simpa only [← h₀,zero_pow (by norm_num : 3 ≠ 0),mul_zero] using
          (hc.continuousAt.continuousWithinAt (s := Icc 0 t ×ˢ S) (x := z)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := Icc 0 t ×ˢ S) (a := z)] with w hw
      rcases eq_or_lt_of_le hw.1.1 with he|he
      · change ‖H w.1 w.2/w.1‖ ≤ B*w.1^3
        rw [← he,div_zero,norm_zero,zero_pow (by norm_num : 3 ≠ 0),mul_zero]
      · have h := hPos w.1 he hw.1.2 w.2 hw.2
        change ‖H w.1 w.2/w.1‖ ≤ B*w.1^3
        rw [Real.norm_of_nonneg (div_nonneg h.1 he.le)]
        exact (div_le_div_of_nonneg_right h.2 he.le).trans_eq (by unfold B; field_simp [he.ne'])
    · have hNear : Icc (z.1/2) t ×ˢ S ∈ 𝓝[Icc 0 t ×ˢ S] z := by
        filter_upwards [self_mem_nhdsWithin (s := Icc 0 t ×ˢ S) (a := z),
          (continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self h₀))).filter_mono nhdsWithin_le_nhds]
          with w hw hl
        exact ⟨⟨hl.le,hw.1.2⟩,hw.2⟩
      exact (hjoint (z.1/2) (half_pos h₀) z ⟨⟨(half_lt_self h₀).le,hz.1.2⟩,hz.2⟩).mono_of_mem_nhdsWithin hNear
  have hN (l : ℝ) (hl : l ∈ Ioc 0 t) (x : Amb n) (hx : x ∈ S) : 0 ≤ A₀ l x :=
    div_nonneg (hPos l hl.1 hl.2 x hx).1 hl.1.le
  obtain ⟨P₀,hP₀,hX,_,hSwap⟩ := compact_heat_moment_exchange (isCompact_sphere _ _) isClosed_sphere hσ hA hN
  rw [← restrict_Ioo_eq_restrict_Ioc] at hX hSwap
  have hD : 0 ≤ D := by
    have := hc.trans_le hcc
    have := commonCorrectionMass_nonneg Q
    unfold D
    positivity
  have hPmeas : Measurable (fun l : ℝ => (t/l)^(3/4:ℝ)*(l^4:ℝ)/l) := by fun_prop
  have hm : Measurable (fun x : Amb n => ∫⁻ l in J, P₀ (l,x)) := by
    have hh : Measurable (fun r : Amb n × ℝ => P₀ (r.2,r.1)) := hP₀.comp measurable_swap
    exact hh.lintegral_prod_right' (ν := volume.restrict J)
  refine ⟨hm.aemeasurable.congr (hσ.mono fun x hx => (hX x hx).symm),?_⟩
  rw [hSwap]
  have hBound : (∫⁻ l in J, ENNReal.ofReal (∫ x, A₀ l x ∂σ)) ≤
      ∫⁻ l in J, ENNReal.ofReal (D/t*((t/l)^(3/4:ℝ)*l^4/l)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have hrp : max 1 ((t/l)^(3/4:ℝ)) = (t/l)^(3/4:ℝ) := max_eq_right (Real.one_le_rpow
      ((one_le_div hl.1).mpr hl.2.le) (by norm_num))
    have hh := common_correction_band_mass Q hs hc hcc ht
      ⟨hl.1,hl.2.le.trans htU'⟩ htU hsmall
    change (∫ x,H l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))*
      (commonCorrectionMass Q*l^4) at hh
    rw [hrp] at hh
    have hh' : (∫ x, H l x ∂σ) ≤ (D/t)*((t/l)^(3/4:ℝ)*l^4) := hh.trans_eq (by unfold D; ring)
    rw [show (∫ x, A₀ l x ∂σ) = (∫ x, H l x ∂σ)/l from integral_div _ _]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hh' hl.1.le).trans_eq
      (show ((D/t)*((t/l)^(3/4:ℝ)*l^4))/l = D/t*((t/l)^(3/4:ℝ)*l^4/l) by ring))
  refine hBound.trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  have hPM : Measurable (fun l : ℝ => ENNReal.ofReal ((t/l)^(3/4:ℝ)*(l^4:ℝ)/l)) :=
    ENNReal.measurable_ofReal.comp hPmeas
  rw [lintegral_const_mul _ hPM,auxiliary_zero_mellin ht,
    ← ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  congr 1
  field_simp


set_option maxHeartbeats 1350000 in
theorem common_auxiliary_band_moment (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c₀ C₀ t L : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ Q.U) (hLU : L ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let σ := Q.law.restrict (centralBand c₀ C₀ s Q.scale t)
    let H := commonHeatedCorrection Q
    let D := (24*C₀*Real.exp 1935000)*commonCorrectionMass Q*s
    AEMeasurable (fun x => ENNReal.ofReal (∫ l in Ioc t L,(t/l)^96*H l x/l)) σ ∧
    (∫⁻ x,ENNReal.ofReal (∫ l in Ioc t L,(t/l)^96*H l x/l) ∂σ) ≤ ENNReal.ofReal ((D/92)*t^3) := by
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s Q.scale t)
  let H := commonHeatedCorrection Q
  let D := (24*C₀*Real.exp 1935000)*commonCorrectionMass Q*s
  let P := fun l => (t/l)^96/l
  let J := Ioc t L
  let S := sphere (0:Amb n) (Real.sqrt n)
  let A₀ := fun l x => P l*H l x
  have hAlt (l : ℝ) (x : Amb n) : (t/l)^96*H l x/l = A₀ l x := by unfold A₀ P; ring
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, (t/l)^96*H l x/l)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, (t/l)^96*H l x/l) ∂σ) ≤ ENNReal.ofReal ((D/92)*t^3)
  simp_rw [hAlt]
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, A₀ l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, A₀ l x) ∂σ) ≤ ENNReal.ofReal ((D/92)*t^3)
  let : IsFiniteMeasure σ₀ := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ' : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hσ : ∀ᵐ x ∂σ, x ∈ S := hσ'.mono fun x hx => by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hP : ContinuousOn P (Icc t L) := by
    have h : ContinuousOn (fun l : ℝ => t/l) (Icc t L) := continuousOn_const.div continuousOn_id
      (fun l hl => (ht.trans_le hl.1).ne')
    exact (h.pow 96).div continuousOn_id (fun l hl => (ht.trans_le hl.1).ne')
  have hH : ContinuousOn (fun z : Amb n × ℝ => commonHeatedCorrection Q z.2 z.1)
      ((univ : Set (Amb n)) ×ˢ Icc t Q.U) := (common_auxiliary_jets Q hs ht).1
  have hSwap : Continuous (Prod.swap : ℝ × Amb n → Amb n × ℝ) :=
    continuous_snd.prodMk continuous_fst
  have hMap : MapsTo Prod.swap (Icc t L ×ˢ S) ((univ : Set (Amb n)) ×ˢ Icc t Q.U) :=
    fun z hz => ⟨mem_univ z.2,hz.1.1,hz.1.2.trans hLU⟩
  have hcH := hH.comp hSwap.continuousOn hMap
  change ContinuousOn (uncurry H) (Icc t L ×ˢ S) at hcH
  have hP' : ContinuousOn (fun r : ℝ × Amb n => P r.1) (Icc t L ×ˢ S) :=
    hP.comp continuousOn_fst (fun _ hr => hr.1)
  have hA : ContinuousOn (uncurry A₀) (Icc t L ×ˢ S) := hP'.mul hcH
  have hN (l : ℝ) (hl : l ∈ J) (x : Amb n) (hx : x ∈ S) : 0 ≤ A₀ l x := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    have hl₀ := ht.trans hl.1
    exact mul_nonneg (by unfold P; positivity)
      (common_auxiliary_score Q hl₀ (hl.2.trans hLU) hx).2.1
  obtain ⟨P₀,hP₀,hX,_,hSwap⟩ := compact_heat_moment_exchange (isCompact_sphere _ _) isClosed_sphere hσ hA hN
  have hD : 0 ≤ D := by
    have := hc.trans_le hcc
    have := commonCorrectionMass_nonneg Q
    unfold D
    positivity
  have hPmeas : Measurable (fun l : ℝ => (t/l)^96*(l^4:ℝ)/l) := by fun_prop
  have hm : Measurable (fun x : Amb n => ∫⁻ l in J, P₀ (l,x)) := by
    have hh : Measurable (fun r : Amb n × ℝ => P₀ (r.2,r.1)) := hP₀.comp measurable_swap
    exact hh.lintegral_prod_right' (ν := volume.restrict J)
  refine ⟨hm.aemeasurable.congr (hσ.mono fun x hx => (hX x hx).symm),?_⟩
  rw [hSwap]
  have hBound : (∫⁻ l in J, ENNReal.ofReal (∫ x, A₀ l x ∂σ)) ≤
      ∫⁻ l in J, ENNReal.ofReal (D/t*((t/l)^96*l^4/l)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with l hl
    have hl₀ := ht.trans hl.1
    have hrp : max 1 ((t/l)^(3/4:ℝ)) = 1 := max_eq_left (Real.rpow_le_one
      (div_nonneg ht.le hl₀.le) ((div_le_one hl₀).mpr hl.1.le) (by norm_num))
    have hh := common_correction_band_mass Q hs hc hcc ht
      ⟨hl₀,hl.2.trans hLU⟩ htU hsmall
    change (∫ x,H l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))*
      (commonCorrectionMass Q*l^4) at hh
    rw [hrp,mul_one] at hh
    have hh' : (∫ x, H l x ∂σ) ≤ (D/t)*l^4 := hh.trans_eq (by unfold D; ring)
    rw [show (∫ x, A₀ l x ∂σ) = P l*(∫ x, H l x ∂σ) from integral_const_mul _ _]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hh' (by unfold P; positivity)).trans_eq
      (show P l*(D/t*l^4) = D/t*((t/l)^96*l^4/l) by unfold P; ring))
  refine hBound.trans ?_
  have hSub : J ⊆ Ioi t := fun _ hl => hl.1
  refine (lintegral_mono_set hSub).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  have hPM : Measurable (fun l : ℝ => ENNReal.ofReal ((t/l)^96*(l^4:ℝ)/l)) :=
    ENNReal.measurable_ofReal.comp hPmeas
  rw [lintegral_const_mul _ hPM,aux_mellin ht,
    ← ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  congr 1
  field_simp

end YauGap.Geometry
