module

public import Gap.Geometry.CommonDensityBandMoment
public import Gap.Moving.ActualBandHeatMoments

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function YauGap.Moving YauGap.Endpoint
open scoped ENNReal Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1300000 in
theorem common_tail_band_moment (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ Q.U) (hCut : cutoffTime t ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let σ := Q.law.restrict (centralBand c₀ C₀ s Q.scale t)
    let D := (24*C₀*Real.exp 1935000)*((∫ x,Q.weight x ∂weighted ρ)+commonCorrectionMass Q*Q.U^4)*s
    AEMeasurable (fun x => ENNReal.ofReal (∫ l in Ioc (cutoffTime t) Q.U,timeKernel t l/l*Q.raw l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in Ioc (cutoffTime t) Q.U,timeKernel t l/l*Q.raw l x) ∂σ) ≤
      ENNReal.ofReal ((D/96)*t^7) := by
  let τ := weighted ρ
  let U := Q.U
  let v := Q.scale
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let H := Q.raw
  let D := (24*C₀*Real.exp 1935000)*((∫ x,Q.weight x ∂τ)+commonCorrectionMass Q*U^4)*s
  let L := cutoffTime t
  let P := fun l => timeKernel t l/l
  let J := Ioc L U
  let S := sphere (0:Amb n) (Real.sqrt n)
  let F := fun l x => P l*H l x
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, F l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, F l x) ∂σ) ≤ ENNReal.ofReal ((D/96)*t^7)
  let : IsFiniteMeasure σ₀ := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ' : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hσ : ∀ᵐ x ∂σ, x ∈ S := hσ'.mono fun x hx => by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have htL := cutoffTime_ge ht ht₁
  have hL := ht.trans_le htL
  have hP : ContinuousOn P (Icc L U) := by
    have h : ContinuousOn (fun l : ℝ => t/l) (Icc L U) := continuousOn_const.div continuousOn_id
      (fun l hl => (hL.trans_le hl.1).ne')
    apply ((h.pow 96).div continuousOn_id (fun l hl => (hL.trans_le hl.1).ne')).congr
    intro l hl
    unfold P
    rw [timeKernel_eq_power ht.le (hL.trans_le hl.1) (htL.trans hl.1)]
    rfl
  have hH : ContinuousOn (fun z : Amb n × ℝ => Q.raw z.2 z.1)
      ((univ : Set (Amb n)) ×ˢ Icc t Q.U) := (Q.raw_jets hs.le ht).2.1
  have hSwap : Continuous (Prod.swap : ℝ × Amb n → Amb n × ℝ) :=
    continuous_snd.prodMk continuous_fst
  have hMap : MapsTo Prod.swap (Icc L U ×ˢ S) ((univ : Set (Amb n)) ×ˢ Icc t Q.U) :=
    fun z hz => ⟨mem_univ z.2,htL.trans hz.1.1,hz.1.2⟩
  have hcH := hH.comp hSwap.continuousOn hMap
  change ContinuousOn (uncurry H) (Icc L U ×ˢ S) at hcH
  have hP' : ContinuousOn (fun r : ℝ × Amb n => P r.1) (Icc L U ×ˢ S) :=
    hP.comp continuousOn_fst (fun _ hr => hr.1)
  have hF : ContinuousOn (uncurry F) (Icc L U ×ˢ S) := hP'.mul hcH
  have hPos (l : ℝ) (hl : L ≤ l) : 0 ≤ P l := by
    have hl₀ := hL.trans_le hl
    unfold P
    rw [timeKernel_eq_power ht.le hl₀ (htL.trans hl)]
    positivity
  have hF₀ (l : ℝ) (hl : l ∈ J) (x : Amb n) (hx : x ∈ S) : 0 ≤ F l x := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact mul_nonneg (hPos l hl.1.le)
      (Q.raw_pos hs hx ⟨hL.trans hl.1,hl.2⟩).le
  obtain ⟨P₀,hP₀,hX,_,he⟩ := compact_heat_moment_exchange (isCompact_sphere _ _) (isClosed_sphere)
    hσ hF hF₀
  have hK₀ : 0 ≤ ∫ x,Q.weight x ∂τ := integral_nonneg (Q.weight_bounded hs.le).1
  have hK₁ := commonCorrectionMass_nonneg Q
  have hD : 0 ≤ D := by
    have := hc.trans_le hcc
    unfold D
    positivity
  have hPmeas : Measurable P := by
    unfold P timeKernel
    fun_prop
  have hm : Measurable (fun x : Amb n => ∫⁻ l in J, P₀ (l,x)) := by
    have hh : Measurable (fun r : Amb n × ℝ => P₀ (r.2,r.1)) := hP₀.comp measurable_swap
    exact hh.lintegral_prod_right' (ν := volume.restrict J)
  refine ⟨hm.aemeasurable.congr (hσ.mono fun x hx => (hX x hx).symm),?_⟩
  rw [he]
  have hBound : (∫⁻ l in J, ENNReal.ofReal (∫ x, F l x ∂σ)) ≤
      ∫⁻ l in J, ENNReal.ofReal (P l*(D/t)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with l hl
    have hl₀ := hL.trans hl.1
    have hh := common_raw_band_mass Q hs hc hcc ht ⟨hl₀,hl.2⟩ htU hsmall
    have hm : max 1 ((t/l)^(3/4:ℝ)) = 1 := max_eq_left
      (Real.rpow_le_one (div_nonneg ht.le hl₀.le) ((div_le_one hl₀).mpr (htL.trans hl.1.le)) (by norm_num))
    change (∫ x,H l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))*
      ((∫ x,Q.weight x ∂τ)+commonCorrectionMass Q*l^4) at hh
    rw [hm,mul_one] at hh
    have h' : (∫ x,H l x ∂σ) ≤ D/t := by
      have hU₄ := pow_le_pow_left₀ hl₀.le hl.2 4
      have hC₀ := hc.trans_le hcc
      refine hh.trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU₄ hK₁))
        (show 0 ≤ 24*C₀*Real.exp 1935000*(s/t) by positivity)).trans_eq ?_)
      unfold D
      ring
    have he : (∫ x, F l x ∂σ) = P l*(∫ x, H l x ∂σ) := integral_const_mul _ _
    rw [he]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h' (hPos l hl.1.le))
  refine hBound.trans ?_
  have hSub : J ⊆ Ioi L := fun _ hl => hl.1
  refine (lintegral_mono_set hSub).trans_eq ?_
  have hRe : (∫⁻ l in Ioi L, ENNReal.ofReal (P l*(D/t))) =
      ENNReal.ofReal (D/t)*(∫⁻ l in Ioi L, ENNReal.ofReal (P l)) := by
    have hM₀ : Measurable (fun l => ENNReal.ofReal (P l)) := ENNReal.measurable_ofReal.comp hPmeas
    rw [← lintegral_const_mul _ hM₀]
    apply lintegral_congr
    intro l
    rw [← ENNReal.ofReal_mul (div_nonneg hD ht.le),mul_comm]
  rw [hRe,tail_mellin ht ht₁,← ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  congr 1
  field_simp

end YauGap.Geometry
