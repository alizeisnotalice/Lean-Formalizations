module

public import Gap.Moving.ActualAngularCurvature
public import Gap.Moving.StressHeatSourceMoments

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Comparison YauGap.Selection YauGap.Transfer

def actualAngularCurvature {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (l : ℝ) (G H : Amb n → ℝ) : ℝ :=
  (((n:ℝ)+1)/n)*(physicalRotationHeatPair angularTensorAction hn l
    (fun x => Geometry.tensorCoordinates (normalChargeTensor ρ A G x))
    (fun x => Geometry.tensorCoordinates (normalChargeTensor ρ A H x))-
    physicalRotationHeatPair angularScalarAction hn l (ρ*G) (ρ*H)/((n:ℝ)+1))

set_option maxHeartbeats 1600000 in
/-- The complete curvature integrand in the weak moving angular identity,
averaged with the original truncated heat weight, has the scalar W9
budget. There is no ellipticity or density constant. -/
theorem actual_angular_curvature_log_budget {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {D : ℝ} {F H : ℝ → Amb n → ℝ}
    (hD : 0 ≤ D) (hW : Charge W) (hLaw : raw (ρ*W) = B.law) (m : MovingMask B D F)
    (hH : ∀ t ∈ Ioc 0 T, Charge (H t))
    (hHW : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → H t x ≤ W x) :
    (∫⁻ a in Iic (Real.log T), ∫⁻ l in Ioo 0 (cutoffTime (Real.exp a)),
      ENNReal.ofReal (timeKernel (Real.exp a) l*
        |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp a)) (H (Real.exp a))|)) ≤
      ENNReal.ofReal D*ENNReal.ofReal ((96/94 : ℝ)*bandLogTimeConstant c C*s)*(raw (ρ*W)) univ := by
  let ν := raw (ρ*W)
  let σ := fun t => B.law.restrict (B.central t)
  have hν := (rho_charge B.p pair).mul hW
  let : IsFiniteMeasure ν := hν.finite
  have hν₀ := raw_support (ρ*W)
  let : IsFiniteMeasure B.law := B.finite
  have hσ (t : ℝ) : ∀ᵐ y ∂σ t, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae (obstacleMeasure_support B.p pair B.u b)
  have hPt (t l : ℝ) (ht : t ∈ Ioc 0 T) (hl : 0 < l) :
      ENNReal.ofReal |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F t) (H t)| ≤
        ENNReal.ofReal D*(∫⁻ x, positiveHeatSource ν l x ∂σ t) := by
    let μ := raw (ρ*H t)
    let ξ := raw (ρ*(W*F t))
    have hM := (rho_charge B.p pair).mul (hH _ ht)
    have hX := (rho_charge B.p pair).mul (hW.mul (m.bd _ ht).charge)
    let : IsFiniteMeasure μ := hM.finite
    let : IsFiniteMeasure ξ := hX.finite
    have hμ : μ ≤ ν := by
      apply withDensity_mono
      filter_upwards [round_support n] with x hx
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hHW _ ht _ hx) (pair.2.2.2 x hx).1.le)
    have hξ : ξ ≤ ENNReal.ofReal D • σ t := by
      unfold ξ
      rw [← mul_assoc]
      exact B.mask_le ht hν hLaw (m.bd _ ht)
    refine (ENNReal.ofReal_le_ofReal (actual_angular_curvature_pointwise hn B.p pair hl
      (hW.mul (m.bd _ ht).charge) (hH _ ht))).trans ?_
    rw [← positiveHeatSource_inner_exchange hn (raw_support (ρ*H t)) (raw_support (ρ*(W*F t))) hl]
    calc
      _ ≤ ∫⁻ x, positiveHeatSource ν l x ∂ξ :=
        lintegral_mono (fun x => lintegral_mono' hμ le_rfl)
      _ ≤ ∫⁻ x, positiveHeatSource ν l x ∂ENNReal.ofReal D • σ t := lintegral_mono' hξ le_rfl
      _ = _ := by rw [lintegral_smul_measure]; rfl
  let I := Iic (Real.log T)
  let J := fun t => Ioo 0 (cutoffTime t)
  let U := fun z : Amb n × ℝ => positiveHeatSource ν z.2 z.1
  have hU : Measurable U := (positiveHeatSource_measurable hn ν).comp measurable_swap
  have hBound (a : ℝ) (ha : a ≤ Real.log T) :
      (∫⁻ l in J (Real.exp a), ENNReal.ofReal (timeKernel (Real.exp a) l*
        |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp a)) (H (Real.exp a))|)) ≤
        ENNReal.ofReal D*(∫⁻ x, (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel (Real.exp a) l)*
          positiveHeatSource ν l x) ∂σ (Real.exp a)) := by
    let t := Real.exp a
    have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp ha⟩
    let : IsFiniteMeasure (σ t) := by dsimp only [σ]; infer_instance
    have hk : Measurable (fun l => ENNReal.ofReal (timeKernel t l)) := by unfold timeKernel; fun_prop
    have hj : Measurable (fun l => ENNReal.ofReal (timeKernel t l)*(∫⁻ x, positiveHeatSource ν l x ∂σ t)) :=
      hk.mul ((hU.comp measurable_swap).lintegral_prod_right' (ν := σ t))
    calc
      _ ≤ ∫⁻ l in J t, ENNReal.ofReal D*(ENNReal.ofReal (timeKernel t l)*
          (∫⁻ x, positiveHeatSource ν l x ∂σ t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
        have hK : 0 ≤ timeKernel t l :=
          le_min zero_le_one (pow_nonneg (div_nonneg ht.1.le hl.1.le) _)
        rw [ENNReal.ofReal_mul hK,mul_left_comm]
        exact mul_le_mul_right (hPt t l ht hl.1) _
      _ ≤ ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal D*(ENNReal.ofReal (timeKernel t l)*
          (∫⁻ x, positiveHeatSource ν l x ∂σ t)) := lintegral_mono_set Ioo_subset_Ioi_self
      _ = _ := by
        rw [lintegral_const_mul _ hj]
        have hJ : Measurable (fun z : ℝ × Amb n => ENNReal.ofReal (timeKernel t z.1)*
            positiveHeatSource ν z.1 z.2) :=
          (hk.comp measurable_fst).mul (hU.comp measurable_swap)
        have hE (l : ℝ) : ENNReal.ofReal (timeKernel t l)*(∫⁻ x, positiveHeatSource ν l x ∂σ t) =
            ∫⁻ x, ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x ∂σ t := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hE]
        rw [lintegral_lintegral_swap (f := fun l x =>
          ENNReal.ofReal (timeKernel t l)*positiveHeatSource ν l x) hJ.aemeasurable]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Iic).mono hBound)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
  exact mul_le_mul_right (actual_moving_primitive_pair_budget hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hc B.hcc B.hT B.hTU B.hsmall hν₀) _

end YauGap.Moving
