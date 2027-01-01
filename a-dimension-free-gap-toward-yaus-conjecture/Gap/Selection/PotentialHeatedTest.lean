module

public import Gap.Selection.PotentialSmoothCap
public import Gap.Geometry.RoundScalarHessianBound

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Endpoint YauGap.Recovery

theorem commonPotential_heat_budget (I : ℕ → Input) {C : ℝ} (hC : 0 ≤ C)
    (r : CommonTestResponses I C) :
    ∃ M ≥ 0, ∀ i,
      massSq (weighted (I i).ρ) (r.a i) + massSq (weighted (I i).ρ) (r.b i) ≤ M ∧
      energy (weighted (I i).ρ) (I i).A (r.a i) + energy (weighted (I i).ρ) (I i).A (r.b i) ≤ M ∧
      (∫ x, ‖gradS (Real.sqrt (r.s i) • r.a i) x‖^2 ∂round (I i).dim) ≤ M ∧
      (∫ x, hsSq ((Real.sqrt (r.s i))⁻¹ •
        correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x) ∂round (I i).dim) ≤ M := by
  obtain ⟨K,hK,hK'⟩ := commonPotential_uniform_bounds C hC
  have hE := commonPotential_energy_tendsto I r
  obtain ⟨B,hB,hB'⟩ := potential_uniform_bound_of_tendsto (hE.1.add hE.2)
  have hCor := (selected_response_corrected_tendsto I r).2.1
  obtain ⟨D,hD,hD'⟩ := potential_uniform_bound_of_tendsto hCor
  refine ⟨C+K+B+D,by positivity,fun i => ?_⟩
  have hn₀ : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
  have hm := r.mass_bound i
  have hC₀ : massSq (weighted (I i).ρ) (r.a i) + massSq (weighted (I i).ρ) (r.b i) ≤ C := by
    unfold massSq at hm ⊢
    have hA : 0 ≤ ∫ x, (r.y i x)^2 ∂weighted (I i).ρ := integral_nonneg fun _ => sq_nonneg _
    have hB : 0 ≤ ∫ x, (r.c₂ i x)^2 ∂weighted (I i).ρ := integral_nonneg fun _ => sq_nonneg _
    linarith only [hm,hA,hB]
  have hG : (∫ x, ‖gradS (Real.sqrt (r.s i) • r.a i) x‖^2 ∂round (I i).dim) ≤ K := by
    have h := (hK' I r i).2
    have hA : 0 ≤ massSq (round (I i).dim) (fun x => Real.sqrt (r.s i)*r.a i x) :=
      integral_nonneg fun _ => sq_nonneg _
    change (∫ x, ‖gradS (fun y => Real.sqrt (r.s i)*r.a i y) x‖^2 ∂round (I i).dim) ≤ K
    linarith only [h,hA]
  have hZ : (∫ x, hsSq ((Real.sqrt (r.s i))⁻¹ •
      correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x) ∂round (I i).dim) ≤ D := by
    simp_rw [hsSq_smul]
    rw [integral_const_mul,inv_pow,Real.sq_sqrt (r.scale_pos i).le,← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (normalDefect_nonneg hn₀ (I i).pair (r.b i))) (r.scale_pos i).le).trans (hD' i)
  exact ⟨hC₀.trans (by linarith), (hB' i).trans (by linarith), hG.trans (by linarith),
    hZ.trans (by linarith)⟩

theorem replacement_modulus_tendsto (C M : ℝ) :
    Tendsto (fun h : ℝ => C*(M/(1+|Real.log h|) + h^(1/8:ℝ)*M)) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : Tendsto (fun h : ℝ => 1+|Real.log h|) (𝓝[>] 0) atTop := by
    have h := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply tendsto_atTop.mpr
    intro b
    exact ((tendsto_atTop.mp h) b).mono fun x hx => by change b ≤ |Real.log x| at hx; linarith
  have h₂ : Tendsto (fun h : ℝ => M/(1+|Real.log h|)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h₁
  have h₃ : Tendsto (fun h : ℝ => h^(1/8:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuous_rpow_const (q := (1/8:ℝ)) (by norm_num)
    simpa only [Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)] using ((hc.continuousAt (x := (0:ℝ))).mono_left nhdsWithin_le_nhds)
  simpa only [zero_mul,add_zero,mul_zero] using (h₂.add (h₃.mul_const M)).const_mul C

theorem potential_supNorm_le {n : ℕ} {φ : Amb n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ x, ‖x‖ = Real.sqrt n → |φ x| ≤ M) :
    roundSupNorm φ ≤ M := by
  unfold roundSupNorm
  have hN : (((fun x => |φ x|) '' {x | ‖x‖ = Real.sqrt n}) : Set ℝ).Nonempty := by
    obtain ⟨x,hx⟩ := (round_support n).exists
    exact ⟨|φ x|,x,hx,rfl⟩
  apply csSup_le hN
  rintro _ ⟨x,hx,rfl⟩
  exact hφ x hx

theorem commonPotential_compare_positive_test (I : ℕ → Input) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (r : CommonTestResponses I C) {φ : ∀ i, Amb (I i).dim → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφB : ∀ i x, ‖x‖ = Real.sqrt (I i).dim → 0 ≤ φ i x ∧ φ i x ≤ M)
    (hGrad : ∀ i, Real.sqrt (∫ x, ‖gradS (φ i) x‖^2 ∂round (I i).dim) ≤ M) :
    let v i := Real.sqrt (r.s i) • r.a i
    Tendsto (fun i => max 0 ((∫ x, φ i x*(r.a i x)^2 ∂weighted (I i).ρ) -
      2*(∫ x, φ i x*‖gradS (v i) x‖^2 ∂round (I i).dim))) atTop (𝓝 0) := by
  let τ i := weighted (I i).ρ
  let vol i := round (I i).dim
  let a := r.a
  let v i := Real.sqrt (r.s i) • a i
  let β i (f : Amb (I i).dim → ℝ) := ∫ x, f x*(a i x)^2 ∂τ i
  let η i (f : Amb (I i).dim → ℝ) := ∫ x, f x*‖gradS (v i) x‖^2 ∂vol i
  have hn₀ (i : ℕ) : 0 < (I i).dim := Nat.lt_of_lt_of_le (by decide) (I i).dim_ge
  have hAbs (i : ℕ) (x : Amb (I i).dim) (hx : ‖x‖ = Real.sqrt (I i).dim) : |φ i x| ≤ M :=
    (abs_of_nonneg (hφB i x hx).1).trans_le (hφB i x hx).2
  obtain ⟨K,hK,hK'⟩ := commonPotential_heat_budget I hC r
  obtain ⟨D,hD,hD'⟩ := potential_replacement_integrals K hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hSmall := replacement_modulus_tendsto D M
  have hE := ((hSmall.eventually_lt_const (show 0 < ε/8 by positivity)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).and (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h)
  obtain ⟨h,⟨hSmall',hh₁⟩,hh⟩ := hE.exists
  let ψ i := heatApply (kernel (I i).dim) h (φ i)
  have hψ (i : ℕ) : ContDiff ℝ ∞ (ψ i) := ((heat_solves (hn₀ i) (hφ i)).2.1 h hh)
  let B := M+M/Real.sqrt (2*h)+2*M/h
  have hB : 0 ≤ B := by unfold B; positivity
  have hψB (i : ℕ) (x : Amb (I i).dim) (hx : ‖x‖ = Real.sqrt (I i).dim) :
      |ψ i x| ≤ B ∧ ‖gradS (ψ i) x‖ ≤ B ∧ hsSq (hessS (ψ i) x) ≤ B^2 := by
    have h1 : 0 ≤ M/Real.sqrt (2*h) := by positivity
    have h2 : 0 ≤ 2*M/h := by positivity
    have hV : M ≤ B := by unfold B; linarith only [h1,h2]
    have hG : M/Real.sqrt (2*h) ≤ B := by unfold B; linarith only [hM,h2]
    have hH : 2*M/h ≤ B := by unfold B; linarith only [hM,h1]
    exact ⟨(round_heatKernel_apply_abs_le (actual_heat_kernel (hn₀ i)) (hφ i).continuous M
      (hAbs i) hh.le hx).trans hV,(round_heat_pointwise_gradient_sup (hn₀ i) hh hM (hφ i) hx (hAbs i)).trans hG,
      pow_le_pow_left₀ (norm_nonneg _) ((round_heat_pointwise_hessian_sup (hn₀ i) hh hM
        (hφ i) hx (hAbs i)).trans hH) 2⟩
  let e i := ∫ x, ψ i x*potentialEnergyDensity (I i).A (a i) x ∂τ i
  have he (i : ℕ) : 0 ≤ e i := by
    apply integral_nonneg_of_ae
    filter_upwards [(I i).pair.2.2.1.2.1] with x hx
    apply mul_nonneg _ (((I i).pair.2.2.2 x hx).2.1.2.2.1 (gradS (a i) x))
    rw [show ψ i x = ∫ y,kernel (I i).dim h x y*φ i y ∂vol i from by simp [ψ,vol,heatApply, hh.ne']]
    exact integral_nonneg_of_ae ((round_support (I i).dim).mono fun y hy =>
      mul_nonneg (kernel_positive (hn₀ i) hh hx hy).le (hφB i y hy).1)
  have hNm := commonPotential_scalar_pair_tendsto I hC hB r hψ hψB
  change Tendsto (fun i => e i-η i (ψ i)+(1/2)*β i (ψ i)) atTop (𝓝 0) at hNm
  filter_upwards [hNm.eventually_lt_const (show 0 < ε/8 by positivity)] with i hi
  have hbud := hK' i
  have hR := hD' (I i).dim (I i).dim_ge (I i).ρ (I i).A (I i).pair (r.s i) (r.scale_pos i)
    (a i) (r.b i) (r.smooth i).2.1 (r.smooth i).2.2.1
    (fun x hx => (r.chain i x hx).2.1) hbud.1 hbud.2.1 hbud.2.2.1 hbud.2.2.2 (φ i) (hφ i) h hh hh₁.le
  let F := φ i - ψ i
  have hDiff (f : Amb (I i).dim → ℝ) (hc : Continuous f) (μ : Measure (Amb (I i).dim))
      [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt (I i).dim) :
      (∫ x, (φ i x-ψ i x)*f x ∂μ) =
      (∫ x, φ i x*f x ∂μ) - ∫ x, ψ i x*f x ∂μ := by
    have hi : Integrable (fun x => φ i x*f x) μ := (finite_round_param hμ).integrable ((hφ i).continuous.mul hc)
    have hj : Integrable (fun x => ψ i x*f x) μ := (finite_round_param hμ).integrable ((hψ i).continuous.mul hc)
    rw [← integral_sub hi hj]
    exact integral_congr_ae (ae_of_all _ fun x => sub_mul _ _ _)
  let : IsProbabilityMeasure (τ i) := (I i).pair.2.2.1.1
  change _ ∧ _ at hR
  have hβr := hR.1
  have hηr := hR.2
  change |∫ x,(φ i x-ψ i x)*a i x^2 ∂τ i| ≤ _ at hβr
  change |∫ x,(φ i x-ψ i x)*‖gradS (v i) x‖^2 ∂vol i| ≤ _ at hηr
  rw [hDiff (fun x => a i x^2) ((r.smooth i).2.1.continuous.pow 2) (τ i) (I i).pair.2.2.1.2.1] at hβr
  have hv : ContDiff ℝ ∞ (v i) := (r.smooth i).2.1.const_smul (Real.sqrt (r.s i))
  rw [hDiff (fun x => ‖gradS (v i) x‖^2) ((contDiff_gradS hv).continuous.norm.pow 2) (vol i) (round_support _)] at hηr
  have hR₁ : D*(roundSupNorm (φ i)/(1+|Real.log h|) +
      h^(1/8:ℝ)*Real.sqrt (∫ x, ‖gradS (φ i) x‖^2 ∂vol i)) < ε/8 := by
    apply lt_of_le_of_lt _ hSmall'
    apply mul_le_mul_of_nonneg_left _ hD
    exact add_le_add (div_le_div_of_nonneg_right (potential_supNorm_le hM (hAbs i)) (by positivity))
      (mul_le_mul_of_nonneg_left (hGrad i) (by positivity))
  have hhβ : |β i (φ i)-β i (ψ i)| < ε/8 := hβr.trans_lt hR₁
  have hhη : |η i (φ i)-η i (ψ i)| < ε/8 := hηr.trans_lt hR₁
  have hβup := (le_abs_self _).trans_lt hhβ
  have hηlo := (neg_le_abs _).trans_lt hhη
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left _ _)]
  apply max_lt hε
  change β i (φ i)-2*η i (φ i) < ε
  linarith only [hi,he i,hβup,hηlo,hε]

end YauGap.Selection
