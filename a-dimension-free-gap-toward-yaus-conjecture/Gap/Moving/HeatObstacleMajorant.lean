module

public import Gap.Moving.IntrinsicAuxiliaryIntegral

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace NNReal Topology Interval

namespace YauGap.Moving

open YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem ordered_intervalIntegral_mono_on {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : ℝ} {f g : ℝ → Lp ℝ 2 μ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ r ∈ Icc a b, f r ≤ g r) :
    (∫ r in a..b, f r) ≤ ∫ r in a..b, g r := by
  simp only [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_on hf.1 hg.1 measurableSet_Ioc (fun r hr => hfg r (Ioc_subset_Icc_self hr))

/-- The paper's forcing average is dominated by the corresponding average
of heat applied to the absolute value. -/
theorem obstacleForcing_abs_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) :
    |obstacleForcing θ (fun r => intrinsicHeatFlow hn p h r.toNNReal) f| ≤
      obstacleForcing θ (fun r => intrinsicHeatFlow hn p h r.toNNReal) |f| := by
  let H := fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal f
  let Habs := fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal |f|
  have hH : Continuous H := (intrinsicHeatFlow_continuous_time hn p h f).comp continuous_real_toNNReal
  have hHabs : Continuous Habs :=
    (intrinsicHeatFlow_continuous_time hn p h |f|).comp continuous_real_toNNReal
  have hθθ : θ ≤ 2*θ := by linarith
  rw [abs_le']
  have hCmp (r : ℝ) : |H r| ≤ Habs r := intrinsicHeatFlow_abs_le hn p h r.toNNReal f
  constructor
  · change θ⁻¹ • (∫ r in θ..2*θ, H r) ≤ θ⁻¹ • ∫ r in θ..2*θ, Habs r
    apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr hθ.le)
    exact ordered_intervalIntegral_mono_on (f := H) (g := Habs) hθθ (hH.intervalIntegrable _ _)
      (hHabs.intervalIntegrable _ _) fun r _ => (le_abs_self (H r)).trans (hCmp r)
  · change -(θ⁻¹ • ∫ r in θ..2*θ, H r) ≤ θ⁻¹ • ∫ r in θ..2*θ, Habs r
    rw [← smul_neg, ← intervalIntegral.integral_neg]
    apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr hθ.le)
    have hN : Continuous (fun r => -H r) := hH.neg
    exact ordered_intervalIntegral_mono_on (f := fun r => -H r) (g := Habs) hθθ (hN.intervalIntegrable _ _)
      (hHabs.intervalIntegrable _ _) fun r _ => (neg_le_abs (H r)).trans (hCmp r)

/-- The exact heat-average forcing in the Bellman equation is dominated
in the actual L² order by the original auxiliary heat. -/
theorem obstacleForcing_le_auxiliary (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) {l : ℝ}
    (hl : 0 ≤ l) (hlU : l ≤ θ/32) :
    |obstacleForcing θ (fun r => intrinsicHeatFlow hn p h r.toNNReal) f| ≤
      Real.exp 2 • weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ |f| l) := by
  let a := θ - 2*l
  let z := 2*l / θ
  let H := fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal |f|
  let F := fun w : ℝ => Real.exp (-w) • H (a+θ*w)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hz : 0 ≤ z := div_nonneg (by positivity) hθ.le
  have hz₁ : z ≤ 1 := (div_le_iff₀ hθ).mpr (by linarith)
  have hH : Continuous H :=
    (intrinsicHeatFlow_continuous_time hn p h |f|).comp continuous_real_toNNReal
  have hHpos r : 0 ≤ H r := intrinsicHeatFlow_nonneg hn p h _ (abs_nonneg _)
  have hFpos w : 0 ≤ F w := smul_nonneg (Real.exp_pos _).le (hHpos _)
  have hF : Continuous F :=
    (Real.continuous_exp.comp continuous_neg).smul (hH.comp (by fun_prop))
  have hAZ : θ*z + a = θ := by dsimp [z,a]; field_simp; ring
  have hBZ : θ*(1+z) + a = 2*θ := by rw [mul_add, mul_one, add_assoc, hAZ]; ring
  have hchange : obstacleForcing θ (fun r => intrinsicHeatFlow hn p h r.toNNReal) |f| =
      ∫ w in z..(1+z), H (a+θ*w) := by
    unfold obstacleForcing
    have he := intervalIntegral.integral_comp_mul_add (a := z) (b := 1+z) H hθ.ne' a
    rw [hAZ, hBZ] at he
    simpa only [add_comm a] using he.symm
  have hle : (∫ w in z..(1+z), H (a+θ*w)) ≤ (∫ w in z..(1+z), Real.exp 2 • F w) := by
    have hh : Continuous (fun w => H (a+θ*w)) := hH.comp (by fun_prop)
    have hExpF : Continuous (fun w => Real.exp 2 • F w) := hF.const_smul (Real.exp 2)
    apply ordered_intervalIntegral_mono_on (f := fun w => H (a+θ*w)) (g := fun w => Real.exp 2 • F w) (show z ≤ 1+z by linarith)
      (hh.intervalIntegrable _ _) (hExpF.intervalIntegrable _ _)
    intro w hw
    change H (a+θ*w) ≤ Real.exp 2 • (Real.exp (-w) • H (a+θ*w))
    rw [smul_smul, ← Real.exp_add]
    have hW : 0 ≤ 2-w := by linarith only [hw.2, hz₁]
    simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (Real.one_le_exp (show 0 ≤ 2 + -w by linarith)) (hHpos _)
  have hset : Ioc z (1+z) ⊆ Ioi (0 : ℝ) := fun w hw => hz.trans_lt hw.1
  have hFi : IntegrableOn F (Ioi (0 : ℝ)) := integrable_intrinsicAuxiliary_heat hn p h θ a |f|
  have hsub : (∫ w in z..(1+z), F w) ≤ ∫ w in Ioi 0, F w := by
    rw [intervalIntegral.integral_of_le (show z ≤ 1+z by linarith)]
    exact integral_mono_measure (Measure.restrict_mono hset le_rfl) (ae_of_all _ hFpos) hFi
  calc
    _ ≤ obstacleForcing θ (fun r => intrinsicHeatFlow hn p h r.toNNReal) |f| :=
      obstacleForcing_abs_le hn p h hθ f
    _ = _ := hchange
    _ ≤ _ := hle
    _ ≤ _ := by
      rw [intervalIntegral.integral_smul, intrinsicAuxiliaryGraph_integral hn p h hθ |f| ha]
      exact smul_le_smul_of_nonneg_left hsub (Real.exp_pos _).le

/-- Absolute L² mass of the auxiliary heat contracts. -/
theorem intrinsicAuxiliaryGraph_contracts (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) {l : ℝ}
    (hl : 0 ≤ θ-2*l) :
    ‖weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ |f| l)‖ ≤ ‖f‖ := by
  rw [intrinsicAuxiliaryGraph_integral hn p h hθ |f| hl]
  have hM := (integrableOn_exp_neg_Ioi 0).mul_const ‖f‖
  have hb := norm_integral_le_of_norm_le hM (f := fun w : ℝ =>
    Real.exp (-w) • intrinsicHeatFlow hn p h (θ-2*l+θ*w).toNNReal |f|)
  have hnorm : ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ)),
      ‖Real.exp (-w) • intrinsicHeatFlow hn p h (θ-2*l+θ*w).toNNReal |f|‖ ≤
        Real.exp (-w) * ‖f‖ := by
    apply Eventually.of_forall
    intro w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hc := intrinsicHeatFlow_contracts hn p h (θ-2*l+θ*w).toNNReal |f|
    rw [norm_abs_eq_norm] at hc
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  have he := hb hnorm
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul] at he
  exact he

end YauGap.Moving
