module

public import Gap.Recovery.AnnulusAngularMass

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Transfer Metric InnerProductSpace TensorProduct
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

variable {n : ℕ}

/-- The normalized-sphere representation of the physical positive weighted
stress area. -/
def annulusWeightMeasure (ρ V : Amb n → ℝ) : Measure (UnitRound n) :=
  (Rotation.sphericalProbability (Amb n)).withDensity
    (fun x => ENNReal.ofReal ((ρ*V) (radial n x)))

theorem annulusWeightMeasure_integral (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : Continuous V)
    (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (F : UnitRound n → ℝ) :
    (∫ x,F x ∂annulusWeightMeasure ρ V) =
      ∫ x,(ρ*V) (radial n x)*F x ∂Rotation.sphericalProbability (Amb n) := by
  let f := fun x : UnitRound n => (ρ*V) (radial n x)
  have hf : Continuous f := (h.1.continuous.mul hV).comp (continuous_radial n)
  have hF (x : UnitRound n) : 0 ≤ f x :=
    mul_nonneg (h.2.2.2 (radial n x) (norm_radial x)).1.le (hV₀ _ (norm_radial x))
  unfold annulusWeightMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (ENNReal.ofReal (f x)).toReal • F x = _
    rw [ENNReal.toReal_ofReal (hF x),smul_eq_mul]

theorem annulusWeightMeasure_finite {ρ V : Amb n → ℝ} (hρ : Continuous ρ) (hV : Continuous V) :
    IsFiniteMeasure (annulusWeightMeasure ρ V) := by
  let area := Rotation.sphericalProbability (Amb n)
  have hf := (hρ.mul hV).comp (continuous_radial n)
  have hi : Integrable (fun x : UnitRound n => (ρ*V) (radial n x)) area :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

theorem annulusWeightMeasure_integral_pullback (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : Continuous V)
    (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {F : Amb n → ℝ} (hF : Continuous F) :
    (∫ x,F (radial n x) ∂annulusWeightMeasure ρ V) = ∫ x,F x*V x ∂weighted ρ := by
  rw [annulusWeightMeasure_integral hn h hV hV₀,weighted_integral_eq_mul h]
  unfold round
  have hi : AEStronglyMeasurable (fun x => ρ x*(F x*V x))
      ((Rotation.sphericalProbability (Amb n)).map (radial n)) :=
    (h.1.continuous.mul (hF.mul hV)).aestronglyMeasurable
  rw [integral_map (continuous_radial n).measurable.aemeasurable hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring

/-- The product of the actual averaged exterior density and the actual
annulus normal score, on the positive weighted stress area. -/
theorem actual_annulus_score_product_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n) {ρ V e : Amb n → ℝ} {A : Amb n → End n}
      (h : SmoothPair ρ A) (hV : ContDiff ℝ ∞ V) (he : ContDiff ℝ ∞ e)
      (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {l s d C₀ : ℝ}
      (hl : 0 < l) (hs : 0 < s) (hd : 0 ≤ d) (hC : 0 ≤ C₀)
      (hVJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l (ρ*V) x.1 ≤ C₀*s)
      (heJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s),
      let Q := fun x : UnitRound n => ∫ t in l/2..l,
        ∫ y, normalScoreEnergy n A (radial n x) t y*e y^2 ∂weighted ρ
      let H := annulusExteriorRowMass hn ρ V A l
      let M := 2*(∫ t in l/2..l, RoundNormal.angularI n hn ρ A t (V ∘ radial n) (V ∘ radial n)) +
        4096*l*(C₀*s)*(∫ x,V x ∂weighted ρ)
      let D := (5440*C₀/(1-Real.exp (-1))^2)*(d*s^2*energy (weighted ρ) A e/l)
      let U := weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l)
        (divS (chargeCurrent ρ A (fun x => e x^2)))
      let S := fun x : UnitRound n => C*d*s/l+|U (radial n x)|
      (∀ᵐ x ∂annulusWeightMeasure ρ V, Q x ≤ S x) ∧
        (∫ x,H x*S x ∂annulusWeightMeasure ρ V) ≤ (C*d*s/l)*M+Real.sqrt ((C₀*s)*M*D) := by
  obtain ⟨C,hCN,hN⟩ := actual_annulus_normalScore_small
  refine ⟨C,hCN,?_⟩
  intro n hn ρ V e A h hV he hV₀ l s d C₀ hl hs hd hC hVJ heJ
  let μ := annulusWeightMeasure ρ V
  let H := annulusExteriorRowMass hn ρ V A l
  let Q := fun x : UnitRound n => ∫ t in l/2..l,
    ∫ y, normalScoreEnergy n A (radial n x) t y*e y^2 ∂weighted ρ
  let R := chargeCurrent ρ A (fun x => e x^2)
  let U := weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l) (divS R)
  let M := 2*(∫ t in l/2..l, RoundNormal.angularI n hn ρ A t (V ∘ radial n) (V ∘ radial n)) +
    4096*l*(C₀*s)*(∫ x,V x ∂weighted ρ)
  let D := (5440*C₀/(1-Real.exp (-1))^2)*(d*s^2*energy (weighted ρ) A e/l)
  let _ : IsFiniteMeasure μ := annulusWeightMeasure_finite h.1.continuous hV.continuous
  have hH : Continuous H := annulusExteriorRowMass_continuous hn h hV.continuous hl
  have hHB (x : UnitRound n) : 0 ≤ H x ∧ H x ≤ C₀*s :=
    annulusExteriorRowMass_bounds hn h hV hV₀ hl hVJ x
  have hHp : MemLp H 2 μ := MemLp.of_bound hH.aestronglyMeasurable (C₀*s) (ae_of_all _ fun x =>
    by rw [Real.norm_of_nonneg (hHB x).1]; exact (hHB x).2)
  have hHm : (∫ x,H x ∂μ) ≤ M := by
    unfold μ
    rw [annulusWeightMeasure_integral hn h hV.continuous hV₀,annulusExteriorRowMass_integral hn h hV.continuous hl]
    exact actual_annulus_angle_integrated hn h hV hV₀ hl (mul_nonneg hC hs.le) hVJ
  have hM : 0 ≤ M := (integral_nonneg fun x => (hHB x).1).trans hHm
  have hU : ContDiff ℝ ∞ U := weightedAnnulusHeat_smooth hn (by positivity) (by linarith)
    (annulusTimeWeight_smooth l) (contDiff_divS (chargeCurrent_smooth h (he.pow 2)))
  have hUM : MemLp (U ∘ radial n) 2 μ := by
    let F : UnitRound n → ℝ := U ∘ radial n
    have hf : Continuous F := hU.continuous.comp (continuous_radial n)
    obtain ⟨m,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable m (ae_of_all _ fun x => hm x (mem_univ _))
  have hUB : (∫ x, U (radial n x)^2 ∂μ) ≤ D := by
    unfold μ
    have hPow : Continuous (fun x => U x^2) := hU.continuous.pow 2
    rw [annulusWeightMeasure_integral_pullback hn h hV.continuous hV₀ hPow]
    exact actual_annulus_weighted_residual hn h hV he hV₀ hl hs hd hC
      ((round_support n).mono fun x hx => hVJ ⟨x,hx⟩) heJ
  have hD : 0 ≤ D := (integral_nonneg fun x => sq_nonneg (U (radial n x))).trans hUB
  have hQ_B : ∀ᵐ x ∂μ, Q x ≤ C*d*s/l+|U (radial n x)| := by
    have hPull : QuasiMeasurePreserving (radial n) (Rotation.sphericalProbability (Amb n)) (round n) :=
      (continuous_radial n).measurable.quasiMeasurePreserving (Rotation.sphericalProbability (Amb n))
    exact (withDensity_absolutelyContinuous _ _).ae_le (hPull.ae (hN n hn h he hl hs hd heJ))
  refine ⟨hQ_B,?_⟩
  exact annulus_product_budget μ hHp (hHp.integrable (by norm_num)) hUM (mul_nonneg hC hs.le)
    hM hD (ae_of_all _ fun x => (hHB x).1) (ae_of_all _ fun x => (hHB x).2)
    hHm hUB (ae_of_all _ fun _ => add_nonneg (by positivity) (abs_nonneg _)) (ae_of_all _ fun _ => le_rfl) (by positivity)

end YauGap.Recovery
