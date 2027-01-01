module

public import Gap.Moving.ActualRawGradientBound
public import Gap.Moving.EarlyAuxiliaryGradient

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology

namespace YauGap.Moving

set_option maxHeartbeats 1350000 in
/-- The portion below the moving time of the auxiliary gradient budget.
Its first positive factor is controlled by the true moving level. -/
theorem actual_short_auxiliary_gradient_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htCut : t ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let H := fun l => stressHeatApply τ (auxiliaryQuartic C l p (G l)) l
    v t x ≤ C₀*s →
      ‖∫ l in Ioo 0 t, gradS (H l) x‖^2 ≤ 6*v t x*(∫ l in Ioo 0 t, H l x/l) := by
  let τ := weighted ρ
  let U := ε^2/32
  let θ := ε^2
  let C := auxiliaryCorrectionCoeff ε
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let H := fun l => stressHeatApply τ (R l) l
  let Q := fun l => l*H l x
  let E := fun l => H l x/l
  let Z := fun l => gradS (H l) x
  let J := Ioo 0 t
  let B := C*M^4*p.upper
  change v t x ≤ C₀*s → ‖∫ l in J, Z l‖^2 ≤ 6*v t x*(∫ l in J, E l)
  intro hv
  have hCpos : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hB : 0 ≤ B := by
    have := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
    unfold B
    positivity
  have htU' : t < U := by unfold U; linarith only [ht,htU]
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
    exact he.trans_le hy
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hBounds (l : ℝ) (hl : 0 < l) :
      Integrable (R l) τ ∧ (0 ≤ᵐ[τ] R l) ∧ (∀ᵐ y ∂τ, R l y ≤ C*l^4*M^4) := by
    have hG := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hfM
    refine ⟨(obstacleWeight_integrable p pair (G l) 0 M hG).const_mul _,
      ae_of_all _ fun y => mul_nonneg (mul_nonneg hCpos (pow_nonneg hl.le _)) (obstacleWeight_nonneg _ _ _),?_⟩
    filter_upwards [hG] with y hy
    change C*l^4*(max (weightedH2Value p (G l) y-0) 0)^4 ≤ _
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le hy hM) _)
      (mul_nonneg hCpos (pow_nonneg hl.le _))
  have hHR (l : ℝ) (hl : 0 < l) : 0 ≤ H l x ∧ H l x ≤ B*l^4 := by
    obtain ⟨hi,h₀,h₁⟩ := hBounds l hl
    have h := stressHeatApply_bounded_positive hn p pair hi (by positivity) h₀ h₁ hl hx
    exact ⟨h.1,h.2.1.trans_eq (by unfold B; ring)⟩
  have hDer (l : ℝ) (hl : l ∈ J) :
      HasDerivAt Q (deriv Q l) l ∧ 0 ≤ deriv Q l ∧
        ‖Z l‖^2 ≤ (4*deriv Q l)*E l := by
    have h := auxiliary_only_heat_score hn p pair (pow_pos hε 2) hCpos hM hf hfM hl.1
      (hl.2.trans htU').le hx
    change HasDerivAt (fun r => H r x) _ l ∧ 0 ≤ H l x ∧ _ ∧ 2*H l x/l ≤ deriv (fun r => H r x) l at h
    have hP : 0 ≤ deriv (fun r => H r x) l := (div_nonneg (mul_nonneg (by norm_num) h.2.1) hl.1.le).trans h.2.2.2
    have hQ := (hasDerivAt_id l).mul h.1.differentiableAt.hasDerivAt
    change HasDerivAt Q (1*H l x+l*deriv (fun r => H r x) l) l at hQ
    have hEq := hQ.deriv
    have hG := auxiliary_heat_gradient_derivative hn p pair (pow_pos hε 2) hCpos hM hf hfM
      hl.1 (hl.2.trans htU').le hx
    change ‖Z l‖^2 ≤ 4*H l x*deriv (fun r => H r x) l at hG
    refine ⟨hEq.symm ▸ hQ,by rw [hEq]; exact add_nonneg (mul_nonneg zero_le_one h.2.1) (mul_nonneg hl.1.le hP),hG.trans ?_⟩
    rw [hEq]
    change 4*H l x*deriv (fun r => H r x) l ≤ (4*(1*H l x+l*deriv (fun r => H r x) l))*(H l x/l)
    have hNon : 0 ≤ 4*H l x^2/l := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hl.1.le
    calc
      _ ≤ 4*H l x*deriv (fun r => H r x) l+4*H l x^2/l := le_add_of_nonneg_right hNon
      _ = _ := by field_simp [hl.1.ne']; ring
  have hQ0 : Q 0 = 0 := by unfold Q; exact zero_mul _
  have hQc : ContinuousOn Q (Icc 0 t) := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with h₀|h₀
    · subst l
      rw [ContinuousWithinAt,hQ0,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      have hPoly : Continuous (fun l : ℝ => B*l^5) := by fun_prop
      have hh := hPoly.continuousAt.continuousWithinAt (s := Icc (0:ℝ) t) (x := 0)
      have hL : Tendsto (fun l : ℝ => B*l^5) (𝓝[Icc 0 t] 0) (𝓝 0) := by simpa only [zero_pow (by norm_num : 5 ≠ 0),mul_zero] using hh.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := Icc (0:ℝ) t) (a := (0:ℝ))] with l hl
      rcases eq_or_lt_of_le hl.1 with he|he
      · rw [← he,hQ0]; simp
      · have h := hHR l he
        change ‖l*H l x‖ ≤ B*l^5
        rw [Real.norm_of_nonneg (mul_nonneg he.le h.1)]
        exact (mul_le_mul_of_nonneg_left h.2 he.le).trans_eq (by ring)
    · rcases lt_or_eq_of_le hl.2 with hl'|he
      · exact (hDer l ⟨h₀,hl'⟩).1.continuousAt.continuousWithinAt
      · subst l
        have hh := auxiliary_only_heat_score hn p pair (pow_pos hε 2) hCpos hM hf hfM ht htU'.le hx
        exact (continuousAt_id.mul hh.1.continuousAt).continuousWithinAt
  have hMono : MonotoneOn Q (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hQc
      (fun l hl => (hDer l (by simpa only [interior_Icc] using hl)).1.differentiableAt.differentiableWithinAt)
    intro l hl
    exact (hDer l (by simpa only [interior_Icc] using hl)).2.1
  have hMono' : MonotoneOn Q (uIcc 0 t) := by simpa only [uIcc_of_le ht.le] using hMono
  have hDI := hMono'.intervalIntegrable_deriv
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hQc (fun l hl => (hDer l hl).1) hDI
  rw [intervalIntegral.integral_of_le ht.le,← restrict_Ioo_eq_restrict_Ioc,hQ0,sub_zero] at hFt
  have hI : IntegrableOn (deriv Q) J := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hDI
    unfold IntegrableOn at hDI ⊢
    rwa [restrict_Ioo_eq_restrict_Ioc]
  have hW (l : ℝ) (hl : l ∈ J) : ContinuousAt E l :=
    ((auxiliary_only_heat_score hn p pair (pow_pos hε 2) hCpos hM hf hfM hl.1
      (hl.2.trans htU').le hx).1.continuousAt).div continuousAt_id hl.1.ne'
  have hEi : IntegrableOn E J := by
    have ha := ((continuous_id.pow 3).const_mul B).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := t))
    refine (ha.mono_set Ioo_subset_Icc_self).mono'
      ((show ContinuousOn E J from fun l hl => (hW l hl).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := hHR l hl.1
    change ‖H l x/l‖ ≤ B*l^3
    rw [Real.norm_of_nonneg (div_nonneg h.1 hl.1.le)]
    exact (div_le_div_of_nonneg_right h.2 hl.1.le).trans_eq (by field_simp)
  have hZc : ContinuousOn Z J := by
    intro l hl
    have hθt : 0 < θ-2*t := by unfold θ U at *; linarith only [htU,pow_pos hε 2]
    have hGc := auxiliary_heat_gradient_time_continuous hn p pair (C := C)
      (pow_pos hε 2) hM hf hfM (half_pos hl.1) hθt x
    change ContinuousOn Z (Icc (l/2) t) at hGc
    exact ((hGc l ⟨(half_lt_self hl.1).le,hl.2.le⟩).continuousAt
      (Icc_mem_nhds (half_lt_self hl.1) hl.2)).continuousWithinAt
  let C₁ := (C*U^4*M^4)*p.upper
  have hD₀ : IntegrableOn (fun l => C₁*l^(-(1/2:ℝ))) J :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)).const_mul _
  have hZi : IntegrableOn Z J := by
    refine hD₀.mono' (hZc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := (actual_raw_gradient_bound hn p pair hs hε hb hM u q hq hu hl.1 (hl.2.trans htU').le hx).2
    change ‖Z l‖ ≤ (C*l^4*M^4*p.upper)/Real.sqrt l at h
    have hp : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
    have hh : (C*l^4*M^4*p.upper)/Real.sqrt l ≤ (C*U^4*M^4*p.upper)/Real.sqrt l :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl.1.le (hl.2.trans htU').le 4) hCpos) (pow_nonneg hM _)) hp)
      (Real.sqrt_nonneg _)
    refine h.trans (hh.trans_eq ?_)
    rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow]
    unfold C₁
    ring
  have hPos := ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo
  have hCs := integral_norm_sq_le_score_product hZi (hI.const_mul 4) hEi
    (hPos.mono fun l hl => mul_nonneg (by norm_num) (hDer l hl).2.1)
    (hPos.mono fun l hl => div_nonneg (hHR l hl.1).1 hl.1.le)
    (hPos.mono fun l hl => (hDer l hl).2.2)
  have hLin := (actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htU hCut htSmall hSmall hx hv t ⟨ht,htCut⟩).1
  have hUpper := (actual_raw_scale_small_ceiling_with_budget hn p pair hs hε hb hM u q hq hq₀ hu
    ht htU'.le hx hLin).2
  have hQBound : Q t ≤ (3/2)*v t x := by
    have hr : H t x ≤ actualMovingDensity hn p pair hε b u q t x :=
      stressHeatApply_mono hn ht hx pair.2.2.1.2.1 (hBounds t ht).1 (hWi.add (hBounds t ht).1)
        (ae_of_all _ fun _ => le_add_of_nonneg_left (obstacleWeight_nonneg _ _ _))
    exact (mul_le_mul_of_nonneg_left hr ht.le).trans hUpper
  change ‖∫ l in J, Z l‖^2 ≤ (∫ l in J, 4*deriv Q l)*(∫ l in J, E l) at hCs
  rw [integral_const_mul,hFt] at hCs
  have hEP := integral_nonneg_of_ae (hPos.mono fun l hl => div_nonneg (hHR l hl.1).1 hl.1.le)
  exact hCs.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQBound (by norm_num)) hEP).trans_eq (by ring))

end YauGap.Moving
