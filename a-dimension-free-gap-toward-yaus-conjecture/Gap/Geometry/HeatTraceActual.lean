module

public import Gap.Geometry.HeatTraceVariation
public import Gap.Geometry.HeatTraceTimeContinuity
public import Gap.Core.Heat
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Dimension-independent trace estimates for the actual scalar heat kernel -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Recovery

variable {n : ℕ} {K : RoundKernel n} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem actual_roundKernelEvolution (hn : 0 < n) : RoundKernelEvolution (Heat.kernel n) := by
  let S := {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)}
  let U := Ioi (0 : ℝ) ×ˢ (S ×ˢ S)
  let z : ℝ × Amb n × Amb n → ℝ × ℝ := fun p => (p.1, Heat.coord p.2.1 p.2.2)
  have hz : Continuous z := continuous_fst.prodMk
    ((Heat.coord_pair_smooth n).continuous.comp continuous_snd)
  have h (a : ℕ) : ContinuousOn (fun p : ℝ × Amb n × Amb n => Heat.series n a 0 p.1
      (Heat.coord p.2.1 p.2.2)) U := by
    intro p hp
    have hd := (Heat.series_continuousAt hn a 0 hp.1 (Heat.coord p.2.1 p.2.2)).comp
      (f := z) (hz.continuousAt (x := p))
    exact hd.continuousWithinAt
  refine ⟨h 0, (h 1).congr ?_, ?_⟩
  · intro p hp
    exact Heat.profile_equation hn hp.2.1 hp.2.2 hp.1
  · intro r hr x y hx hy
    exact Heat.kernel_heat hn hx hy hr

theorem heatApply_stress_dirichlet_bound (hn : 0 < n) (hA : IsStress τ A)
    (hK : IsRoundHeatKernel K) {t D : ℝ} (ht : 0 < t)
    (hDensity : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, K t x y ∂τ) ≤ D / Real.sqrt t)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, heatApply K t (fun y => ‖gradS g y‖ ^ 2) x ∂τ) ≤
      (D / Real.sqrt t) * ∫ y, ‖gradS g y‖ ^ 2 ∂round n := by
  let : IsProbabilityMeasure τ := hA.1
  let v := fun y => ‖gradS g y‖ ^ 2
  have hv : Continuous v := (contDiff_gradS hg).continuous.norm.pow 2
  have hF : Continuous (fun p : Amb n × Amb n => K t p.1 p.2 * v p.2) :=
    (hK.1 t ht).continuous.mul (hv.comp continuous_snd)
  have hJ := smooth_round_prod_integrable hA hF
  have hI : Integrable (fun y => (∫ x, K t x y ∂τ) * v y) (round n) := by
    simpa only [integral_mul_const] using hJ.integral_prod_right
  have hI' : Integrable (fun y => (D / Real.sqrt t) * v y) (round n) :=
    ((isotropic_round_stress hn).integrable hv).const_mul _
  rw [integral_heatApply_eq_density hA hK hv ht, ← integral_const_mul]
  exact integral_mono_ae hI hI' ((round_support n).mono fun y hy =>
    mul_le_mul_of_nonneg_right (hDensity y hy) (sq_nonneg _))

/-- The stress heat variance is bounded by the scalar round Dirichlet
energy, with the constant controlled by the absolute transported density. -/
theorem heat_variance_bound (hn : 0 < n) (hA : IsStress τ A)
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (hJ : RoundKernelEvolution K) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {D : ℝ} (hD : 0 ≤ D)
    (hDensity : ∀ t > 0, t ≤ 1 → ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, K t x y ∂τ) ≤ D / Real.sqrt t)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ x, heatApply K t (fun y => f y ^ 2) x ∂τ) -
    (∫ x, heatApply K t f x ^ 2 ∂τ) ≤
      (4 * D) * Real.sqrt t * ∫ y, ‖gradS f y‖ ^ 2 ∂round n := by
  let u := fun r => heatApply K r f
  let v := fun r y => u r y ^ 2
  let E := ∫ y, ‖gradS f y‖ ^ 2 ∂round n
  let Φ := fun r => ∫ x, heatApply K (t-r) (v r) x ∂τ
  let Ψ := fun r => Φ r - 4 * D * E * Real.sqrt (t-r)
  have hG : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  have hv (r : ℝ) (hr : r ∈ Icc 0 t) : ContDiff ℝ ∞ (v r) :=
    (round_heat_slices_contDiff hK hf hr.1).pow 2
  have hvJ : ContinuousOn (Function.uncurry v)
      (Icc 0 t ×ˢ {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)}) :=
    ((hK.2.2.2 f hf).1.mono (Set.prod_mono_left Icc_subset_Ici_self)).pow 2
  have hΦ : ContinuousOn Φ (Icc 0 t) := heat_moving_integral_continuous hn hA hK hv hvJ
  have hΨ : ContinuousOn Ψ (Icc 0 t) := hΦ.sub
    ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).const_mul (4*D*E)).continuousOn
  let W := fun r => ∫ x, heatApply K (t-r) (fun y => ‖gradS (u r) y‖ ^ 2) x ∂τ
  let R := fun r => -2 * W r + 2 * D * E / Real.sqrt (t-r)
  have hΨd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt Ψ (R r) r := by
    have hp : 0 < t-r := sub_pos.mpr hr.2
    have hPhiD : HasDerivAt Φ (-2 * W r) r :=
      heat_variance_moving_derivative hn hA hK hLap hJ hf hr.1 hr.2
    have hs := (Real.hasDerivAt_sqrt hp.ne').comp r ((hasDerivAt_const r t).sub (hasDerivAt_id r))
    have hh := hPhiD.sub (hs.const_mul (4*D*E))
    apply hh.congr_deriv
    simp only [R,zero_sub,mul_neg,mul_one]
    have hpos : 0 < Real.sqrt (t-r) := Real.sqrt_pos.mpr hp
    field_simp
    ring
  have hRp (r : ℝ) (hr : r ∈ Ioo 0 t) : 0 ≤ R r := by
    have hp : 0 < t-r := sub_pos.mpr hr.2
    have h1 : t-r ≤ 1 := (sub_le_self _ hr.1.le).trans ht1
    have hu : ContDiff ℝ ∞ (u r) := round_heat_slices_contDiff hK hf hr.1.le
    have hB := heatApply_stress_dirichlet_bound hn hA hK hp (hDensity _ hp h1) hu
    have hC := round_heat_dirichlet_contract hn hK hLap hf hr.1
    have hE := hB.trans (mul_le_mul_of_nonneg_left hC (div_nonneg hD (Real.sqrt_nonneg _)))
    have hEq : (D / Real.sqrt (t-r)) * E = D * E / Real.sqrt (t-r) := by ring
    change W r ≤ (D / Real.sqrt (t-r)) * E at hE
    rw [hEq] at hE
    change 0 ≤ -2 * W r + 2 * D * E / Real.sqrt (t-r)
    rw [mul_assoc, mul_div_assoc]
    linarith only [hE]
  obtain ⟨c,hc,hEq⟩ := exists_hasDerivAt_eq_slope Ψ R ht hΨ hΨd
  have hp := hRp c hc
  rw [hEq, sub_zero] at hp
  have hΨle : Ψ 0 ≤ Ψ t := sub_nonneg.mp (by
    have hh := (le_div_iff₀ ht).mp hp
    simpa only [zero_mul] using hh)
  have hZ (g : Amb n → ℝ) : heatApply K 0 g = g := funext fun x => by simp [heatApply]
  unfold Ψ at hΨle
  rw [sub_zero, sub_self t, Real.sqrt_zero, mul_zero, sub_zero] at hΨle
  unfold Φ v u at hΨle
  simp only [sub_zero, sub_self, hZ] at hΨle
  change _ ≤ (4*D) * Real.sqrt t * E
  linarith only [hΨle]

/-- The three scalar inequalities in Corollary 2.3, on any stationary
probability, with a single absolute constant and the same actual heat. -/
theorem round_scalar_trace_corollary :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (τ : Measure (Amb n)) (A : Amb n → End n),
      ∀ (hA : IsStress τ A) (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f), ∀ t : ℝ, 0 < t → t ≤ 1 →
        let hK := Heat.actual_heat_kernel (show 0 < n from by omega)
        let L := ∫ x, f x ^ 2 ∂round n
        let G := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
        ‖stressHeatLp hA hK hf 0 - stressHeatLp hA hK hf t‖ ≤ C * t ^ (1/4 : ℝ) * Real.sqrt G ∧
        ‖stressHeatLp hA hK hf 0‖ ≤ C * Real.sqrt (L+G) ∧
        |(∫ y, (∫ x, Heat.kernel n t x y ∂τ) * f y ^ 2 ∂round n) - (∫ y, f y ^ 2 ∂τ)| ≤
          C * t ^ (1/4 : ℝ) * (L+G) := by
  let B := Real.sqrt 6 / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))
  let J := Real.sqrt 3 + B
  let C := max B (max J (12+(2*J+B)*B))
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _)
    (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le)
  refine ⟨C,hB.trans (le_max_left _ _),?_⟩
  intro n hn τ A hA f hf t ht ht1
  let K := Heat.kernel n
  have hK := Heat.actual_heat_kernel (show 0 < n by omega)
  have hLap := Heat.joint_laplacian (show 0 < n by omega)
  have hDen (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (x : Amb n)
      (hx : ‖x‖ = Real.sqrt (n : ℝ)) : (∫ y, K r y x ∂τ) ≤ 3 / Real.sqrt r := by
    simp_rw [show ∀ y, K r y x = K r x y from fun y => Heat.kernel_symm r y x]
    exact Heat.mass_upper (show 0 < n by omega) hA hx hr (hr1.trans (by norm_num))
  have hh := scalar_heat_trace_bounds (show 0 < n by omega) hA hK hf
    (D := 3) (F := 12) (by norm_num) (by norm_num) hDen
    (fun r hr x hx => heat_trace_compose (show 0 < n by omega) hK hLap hf hr hx)
    (fun r hr _ => round_heat_dirichlet_step (show 0 < n by omega) hK hLap hf hr)
    (fun r hr hr1 => by
      convert heat_variance_bound (show 0 < n by omega) hA hK hLap
        (actual_roundKernelEvolution (show 0 < n by omega)) hf (D := 3) (by norm_num) hDen hr hr1 using 1 <;> norm_num)
    ht ht1
  dsimp only at hh ⊢
  have hBB : B ≤ C := le_max_left _ _
  have hJJ : J ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hFF : 12+(2*J+B)*B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC2 : Continuous (fun y => f y ^ 2) := hf.continuous.pow 2
  rw [← integral_heatApply_eq_density hA hK hC2 ht]
  norm_num only [show (2 : ℝ) * 3 = 6 by norm_num] at hh
  have hG : 0 ≤ ∫ y, ‖gradS f y‖ ^ 2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ ∫ y, f y ^ 2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  refine ⟨hh.1.trans ?_, hh.2.1.trans ?_, hh.2.2.trans ?_⟩
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB (Real.rpow_nonneg ht.le (1/4 : ℝ)))
      (Real.sqrt_nonneg (∫ y, ‖gradS f y‖ ^ 2 ∂round n))
    simpa only [B] using h
  · have h := mul_le_mul_of_nonneg_right hJJ (Real.sqrt_nonneg
      ((∫ y, f y ^ 2 ∂round n) + ∫ y, ‖gradS f y‖ ^ 2 ∂round n))
    simpa only [J,B] using h
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFF (Real.rpow_nonneg ht.le (1/4 : ℝ)))
      (add_nonneg hL hG)
    simpa only [J,B] using h

end YauGap.Geometry
