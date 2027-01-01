module

public import Gap.Moving.ActualActiveScoreBudget
public import Gap.Moving.WeakScoreContinuity
public import Gap.Moving.HeatErrorMoments
public import Gap.Endpoint.ActualTemporalActivation

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 1050000 in
/-- The exact early primitive normal-score cost. In addition to the
Pareto portion above t, it includes the full integral down to zero. -/
theorem actual_primitive_normal_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := fun l => movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q) l x
    let W := obstacleWeight b (weightedH2Value p u)
    let N := fun l => ∫ y, normalHeatScore A l x y*W y ∂τ
    v t ≤ C₀*s →
      (∫⁻ l in Ioo 0 L, ENNReal.ofReal (timeKernel t l*l*N l)) ≤ ENNReal.ofReal ((5/2)*v t) := by
  let τ := weighted ρ
  let U := ε^2/32
  let H := fun l => actualMovingDensity hn p pair hε b u q l x
  let Q := fun l => l*H l
  let v := fun l => movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q) l x
  let W := obstacleWeight b (weightedH2Value p u)
  let C := auxiliaryCorrectionCoeff ε
  let G := fun l => intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let R := fun l => auxiliaryQuartic C l p (G l)
  let N := fun l => ∫ y, normalHeatScore A l x y*W y ∂τ
  let N' := fun l => ∫ y, normalHeatScore A l x y*(W+R l) y ∂τ
  change v t ≤ C₀*s → _ ≤ ENNReal.ofReal ((5/2)*v t)
  intro hv
  have htU' : t < U := by unfold U; linarith only [ht,htU]
  have hC₀ : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hH (l : ℝ) (hl : 0 < l) : 0 ≤ H l :=
    (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
  have hQ0 : Q 0 = 0 := zero_mul _
  obtain ⟨B,hB,hBig⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  have hDer (l : ℝ) (hl : l ∈ Ioc 0 U) :
      DifferentiableAt ℝ Q l ∧ 0 ≤ deriv Q l ∧ l*N' l ≤ deriv Q l := by
    have h := actual_weight_normal_score hn p pair hs hε hb hM u q hq hq₀ hu hl.1 hl.2 hx
    change DifferentiableAt ℝ Q l ∧ 0 ≤ N' l ∧ l^2*N' l ≤ l*deriv Q l-(1/4)*Q l at h
    have hq : 0 ≤ Q l := mul_nonneg hl.1.le (hH l hl.1)
    have hL : l*N' l ≤ deriv Q l := by
      refine le_of_mul_le_mul_left ?_ hl.1
      calc
        l*(l*N' l) = l^2*N' l := by ring
        _ ≤ _ := h.2.2.trans (sub_le_self _ (mul_nonneg (by norm_num) hq))
    exact ⟨h.1,(mul_nonneg hl.1.le h.2.1).trans hL,hL⟩
  have hQc : ContinuousOn Q (Icc 0 t) := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with h₀|h₀
    · subst l
      rw [ContinuousWithinAt,hQ0,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      have hh : Continuous (fun l : ℝ => l*B) := by fun_prop
      have hlim : Tendsto (fun l : ℝ => l*B) (𝓝[Icc 0 t] 0) (𝓝 0) := by
        simpa only [zero_mul] using
          (hh.continuousAt.continuousWithinAt (s := Icc 0 t) (x := 0)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := Icc 0 t) (a := (0:ℝ))] with l hl
      rcases eq_or_lt_of_le hl.1 with he|he
      · rw [← he,hQ0,norm_zero,zero_mul]
      · change ‖l*H l‖ ≤ l*B
        rw [Real.norm_of_nonneg (mul_nonneg he.le (hH l he))]
        have ha : l ∈ Ioc 0 U := ⟨he,hl.2.trans htU'.le⟩
        have hh := hBig l ha x hx
        rw [actualScaleInput_eq hn p pair hε b u q ha] at hh
        exact mul_le_mul_of_nonneg_left hh he.le
    · exact (hDer l ⟨h₀,hl.2.trans htU'.le⟩).1.continuousAt.continuousWithinAt
  have hDer' (l : ℝ) (hl : l ∈ Ioo 0 t) := hDer l ⟨hl.1,hl.2.le.trans htU'.le⟩
  have hMono : MonotoneOn Q (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hQc
      (fun l hl => (hDer' l (by simpa only [interior_Icc] using hl)).1.differentiableWithinAt)
    intro l hl
    exact (hDer' l (by simpa only [interior_Icc] using hl)).2.1
  have hMono' : MonotoneOn Q (uIcc 0 t) := by simpa only [uIcc_of_le ht.le] using hMono
  have hDI := hMono'.intervalIntegrable_deriv
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hQc
    (fun l hl => (hDer' l hl).1.hasDerivAt) hDI
  rw [intervalIntegral.integral_of_le ht.le,hQ0,sub_zero] at hFt
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hfM : ∀ᵐ y ∂τ, (|(weightedH2Value p q)| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
    exact he.trans_le hy
  have hNam (l : ℝ) (hl : 0 < l) : N l ≤ N' l := by
    have hRi : Integrable (R l) τ := (obstacleWeight_integrable p pair (G l) 0 M
      (intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hfM)).const_mul _
    apply integral_mono_ae (normalHeatScore_integrable_mul hn pair hl hx hWi)
      (normalHeatScore_integrable_mul hn pair hl hx (hWi.add hRi))
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hA
    have hR : 0 ≤ R l y := mul_nonneg (mul_nonneg hC₀ (pow_nonneg hl.le _)) (obstacleWeight_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR)
      (div_nonneg (complement_pos hn hy hA _) (kernel_positive hn hl hx hy).le)
  have hLin := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu ht hC
    htU hCut htSmall hSmall hx hv
  have hQBound : Q t ≤ (3/2)*v t :=
    (actual_raw_scale_small_ceiling_with_budget hn p pair hs hε hb hM u q hq hq₀ hu
      ht htU'.le hx (hLin t ⟨ht,htL.trans hL⟩).1).2
  let E := fun l => ENNReal.ofReal (timeKernel t l*l*N l)
  change (∫⁻ l in Ioo 0 L, E l) ≤ _
  have he₁ : (∫⁻ l in Ioc 0 t, E l) ≤ ENNReal.ofReal ((3/2)*v t) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hq : (∫⁻ l in Ioo 0 t, E l) ≤ ∫⁻ l in Ioo 0 t, ENNReal.ofReal (deriv Q l) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with l hl
      unfold E
      rw [timeKernel_eq_one hl.1 hl.2.le,one_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hNam l hl.1) hl.1.le).trans (hDer' l hl).2.2)
    refine hq.trans ?_
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hDI
    have hi₀ : IntegrableOn (deriv Q) (Ioo 0 t) := by rwa [IntegrableOn,restrict_Ioo_eq_restrict_Ioc]
    have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] deriv Q :=
      (ae_restrict_mem measurableSet_Ioo).mono fun l hl => (hDer' l hl).2.1
    rw [← ofReal_integral_eq_lintegral_ofReal hi₀ hp,restrict_Ioo_eq_restrict_Ioc,hFt]
    exact ENNReal.ofReal_le_ofReal hQBound
  have he₂ : (∫⁻ l in Ioc t L, E l) ≤ ENNReal.ofReal (v t) := by
    have hScore := actual_central_early_score_budget hn p pair hs hε hb hM u q hq hq₀ hu ht hC htL hL
      htU hCut htSmall hSmall hx hv
    change (∫⁻ l in Ioc t L, ENNReal.ofReal (96*t^96*(l^2*N' l/l^97))) ≤
      ENNReal.ofReal (t*deriv v t-(1/4)*v t) at hScore
    have hv₀ := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
    have hd := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht htU' hx
    change HasDerivAt v (96*(v t-saturatedScale s U heatCutoff
      (actualScaleInput hn p pair hε b u q) t x)/t) t at hd
    have hM₀ : 0 ≤ saturatedScale s U heatCutoff (actualScaleInput hn p pair hε b u q) t x := by
      rw [(hLin t ⟨ht,htL.trans hL⟩).2]
      exact mul_nonneg ht.le (hH t ht)
    have hD : t*deriv v t-(1/4)*v t ≤ 96*v t := by
      rw [hd.deriv]
      have he : t*(96*(v t-saturatedScale s U heatCutoff
        (actualScaleInput hn p pair hε b u q) t x)/t) =
        96*(v t-saturatedScale s U heatCutoff (actualScaleInput hn p pair hε b u q) t x) := by field_simp
      rw [he]
      linarith only [hM₀,hv₀.le]
    have hLe : (∫⁻ l in Ioc t L, ENNReal.ofReal (96* (timeKernel t l*l*N l))) ≤
      ∫⁻ l in Ioc t L, ENNReal.ofReal (96*t^96*(l^2*N' l/l^97)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc t L) measurableSet_Ioc] with l hl
      have hl₀ := ht.trans hl.1
      apply ENNReal.ofReal_le_ofReal
      have hmul : 0 ≤ 96*(timeKernel t l*l) := by unfold timeKernel; positivity
      refine (show 96*(timeKernel t l*l*N l) = (96*(timeKernel t l*l))*N l by ring).le.trans
        ((mul_le_mul_of_nonneg_left (hNam l hl₀) hmul).trans_eq ?_)
      rw [timeKernel_eq_power ht.le hl₀ hl.1.le]
      field_simp [hl₀.ne']
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96)] at hLe
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hLe
    have hh := hLe.trans (hScore.trans (ENNReal.ofReal_le_ofReal hD))
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96)] at hh
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : ENNReal.ofReal 96 ≠ 0) ENNReal.ofReal_ne_top).mp hh
  have hdj : Disjoint (Ioc 0 t) (Ioc t L) := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.1.not_ge h₁.2)
  rw [restrict_Ioo_eq_restrict_Ioc,← Ioc_union_Ioc_eq_Ioc ht.le htL,lintegral_union measurableSet_Ioc hdj]
  refine (add_le_add he₁ he₂).trans_eq ?_
  have hV := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hV.le) hV.le]
  congr 1
  ring

end YauGap.Moving
