module
public import Gap.Recovery.ActualPhaseProjectionDual
public import Gap.Recovery.ActualPhaseCenterEnergyIntegral

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phase_restricted_ratio_bounds {m G : Amb n→ℝ}
    {M b : ℝ} (hb : 0<b) (hM : 0≤M)
    (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (hmG : ∀ x,‖x‖=Real.sqrt n→m x≠0→b≤G x) :
    (∀ x,‖x‖=Real.sqrt n→G x=0→m x=0) ∧
    (∀ x,‖x‖=Real.sqrt n→|m x/G x|≤M/b) := by
  refine ⟨?_,?_⟩
  · intro x hx hG
    by_contra hm
    have h:=hmG x hx hm
    rw [hG] at h
    exact (not_le_of_gt hb) h
  · intro x hx
    by_cases hm:m x=0
    · rw [hm,zero_div,abs_zero];positivity
    have hG := hmG x hx hm
    rw [abs_div,abs_of_pos (hb.trans_le hG)]
    exact (div_le_div_of_nonneg_right (hmB x hx) (hb.trans_le hG).le).trans
      (div_le_div_of_nonneg_left hM hb hG)

/-- Pointwise true energy numerator estimate for the actual restricted
normal law under original bounded multiplier support. -/
theorem phase_center_energy_density_le
    (h : SmoothPair ρ A) {m G χ : Amb n→ℝ} (d : Amb n→Amb n)
    {M b : ℝ} (hb : 0<b) (hM : 0≤M)
    (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (hχ : ∀ x,χ x∈Icc 0 1)
    {S : Set (Amb n)}
    (hmG : ∀ x,‖x‖=Real.sqrt n→m x≠0→x∈S ∧ b≤G x)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    phaseCenterEnergyDensity ρ A (m*χ) G d x≤
      (M^2/b)*S.indicator (fun y=>ρ y*χ y*⟪A y (d y),d y⟫_ℝ) x := by
  have hρ₀ := (h.2.2.2 x hx).1.le
  have hStress := (h.2.2.2 x hx).2.1.2.2.1 (d x)
  by_cases hm0:m x=0
  · simp only [phaseCenterEnergyDensity,Pi.mul_apply,hm0,zero_mul,zero_pow (by decide : 2≠0),zero_div,mul_zero]
    by_cases hxS:x∈S
    · rw [Set.indicator_of_mem hxS];exact mul_nonneg (div_nonneg (sq_nonneg _) hb.le) (mul_nonneg (mul_nonneg hρ₀ (hχ x).1) hStress)
    · simp [hxS]
  obtain ⟨hxS,hG⟩ := hmG x hx hm0
  have hG0 := hb.trans_le hG
  have hM2 : m x^2≤M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmB x hx) 2
  have hχ2 : χ x^2≤χ x := by nlinarith [(hχ x).1,(hχ x).2]
  have hbnd : (m x*χ x)^2/G x≤M^2/b*χ x := by
    rw [mul_pow,show M^2/b*χ x=(M^2*χ x)/b by ring]
    exact (div_le_div_of_nonneg_right (mul_le_mul hM2 hχ2 (sq_nonneg _) (sq_nonneg _)) hG0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hχ x).1) hb hG)
  unfold phaseCenterEnergyDensity
  rw [Pi.mul_apply,Set.indicator_of_mem hxS]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd hρ₀) hStress).trans_eq (by ring)

/-- The center scalar energy total is controlled by the original support
energy; a bounded χ factor is retained under any nonnegative heat test. -/
theorem phase_center_energy_integral_le
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {m G χ V : Amb n→ℝ} (d : Amb n→Amb n)
    {M b : ℝ} (hb : 0<b) (hM : 0≤M)
    (hm : Measurable m) (hG : Charge G) (hχm : Measurable χ)
    (hVm : Continuous V) (hV0 : ∀ᵐ x ∂round n,0≤V x)
    (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (hχ : ∀ x,χ x∈Icc 0 1)
    {S : Set (Amb n)} (hS : MeasurableSet S)
    (hmG : ∀ x,‖x‖=Real.sqrt n→m x≠0→x∈S ∧ b≤G x)
    (hd : Continuous d) :
    (∫ x,phaseCenterEnergyDensity ρ A (m*χ) G d x*V x ∂round n)≤
      (M^2/b)*(∫ x in S,ρ x*χ x*⟪A x (d x),d x⟫_ℝ*V x ∂round n) := by
  have hmχ (x : Amb n) (hx : ‖x‖=Real.sqrt n) : |(m*χ) x|≤M := by
    change |m x*χ x|≤M
    rw [abs_mul,abs_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ x).2).trans (hmB x hx)
  have hmχG (x : Amb n) (hx : ‖x‖=Real.sqrt n) (hz : (m*χ) x≠0) : b≤G x :=
    (hmG x hx (fun hm0=>hz (by simp [Pi.mul_apply,hm0]))).2
  have hRat := (phase_restricted_ratio_bounds hb hM hmχ hmχG).2
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hd.continuousOn
  have hF := phaseCenterEnergyDensity_memLp p h (hm.mul hχm) hG hd.measurable hM
    (div_nonneg hM hb.le) hmχ hRat (B:=max 0 B)
    (fun x hx=>(hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _))
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hVm.continuousOn
  have hi : Integrable (fun x=>phaseCenterEnergyDensity ρ A (m*χ) G d x*V x) (round n) :=
    hF.integrable (by norm_num) |>.mul_bdd (round_integrable_of_continuous hVm).aestronglyMeasurable
      hC
  let g x := ρ x*⟪A x (d x),d x⟫_ℝ*V x
  have hg : Continuous g := (h.1.continuous.mul ((h.2.1.continuous.clm_apply hd).inner hd)).mul hVm
  have hχb : ∀ᵐ x ∂round n,‖χ x‖≤1 := ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (hχ x).1];exact (hχ x).2
  have hi' : Integrable (fun x=>g x*χ x) (round n) :=
    (round_integrable_of_continuous hg).mul_bdd hχm.aestronglyMeasurable hχb
  have hDom : Integrable (S.indicator (fun y=>ρ y*χ y*⟪A y (d y),d y⟫_ℝ*V y)) (round n) := by
    have he : (fun y=>ρ y*χ y*⟪A y (d y),d y⟫_ℝ*V y)=(fun y=>g y*χ y) := by funext y;unfold g;ring
    rw [he]
    exact hi'.indicator hS
  rw [← integral_indicator hS,← integral_const_mul]
  have hDom' : Integrable (fun x=>(M^2/b)*S.indicator (fun y=>ρ y*χ y*⟪A y (d y),d y⟫_ℝ*V y) x) (round n) := hDom.const_mul _
  -- Rearrange the exact moving indicator and apply the pointwise bound.
  apply integral_mono_ae hi hDom'
  filter_upwards [round_support n,hV0] with x hx hv
  have hL := mul_le_mul_of_nonneg_right (phase_center_energy_density_le h d hb hM hmB hχ hmG hx) hv
  refine hL.trans_eq ?_
  by_cases hxS:x∈S <;> simp [hxS,mul_assoc]

end YauGap.Recovery
