module

public import Gap.Moving.AuxiliaryQuarticMass

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace YauGap.Moving

open YauGap.Heat

/-- The positive finite law of a weak integrable real source gives
exactly its real scalar heat convolution. -/
theorem measureHeat_withDensity_real {n : ℕ} {τ : Measure (Amb n)} {w : Amb n → ℝ}
    (hw : AEMeasurable w τ) (hw₀ : 0 ≤ᵐ[τ] w) (l : ℝ) (x : Amb n) :
    measureHeat (τ.withDensity fun y => ENNReal.ofReal (w y)) l x = stressHeatApply τ w l x := by
  unfold measureHeat stressHeatApply
  have hm : AEMeasurable (fun y => ENNReal.ofReal (w y)) τ := ENNReal.measurable_ofReal.comp_aemeasurable hw
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hw₀.mono fun y hy => by
    change (ENNReal.ofReal (w y)).toReal*kernel n l x y = kernel n l x y*w y
    rw [ENNReal.toReal_ofReal hy,mul_comm])

/-- The exact absolute mixed heat budget for the genuine auxiliary law
when the receiving measure is the original central obstacle band. -/
theorem actual_auxiliary_band_heat {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ ε^2/32) (hlU : l ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
    let R := auxiliaryQuartic C l p G
    (∫ x, stressHeatApply τ R l x ∂σ) ≤
      (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))*(C*l^4*M^2*K) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let C := auxiliaryCorrectionCoeff ε
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let R := auxiliaryQuartic C l p G
  let ν := τ.withDensity (fun y => ENNReal.ofReal (R y))
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hR₀ : 0 ≤ᵐ[τ] R := ae_of_all _ fun y =>
    mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _)) (obstacleWeight_nonneg _ _ y)
  have hθ : 0 ≤ ε^2-2*l := by linarith only [hlU,sq_nonneg ε]
  have hRi := auxiliary_quartic_mass hn p pair (pow_pos hε 2) hC hM hl hθ
    (weightedH2Value p q) hq hqK
  have hνMass : ν univ = ENNReal.ofReal (∫ y, R y ∂τ) := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hRi.1 hR₀]
  let : IsFiniteMeasure ν := ⟨by rw [hνMass]; exact ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hH (x : Amb n) : measureHeat ν l x = stressHeatApply τ R l x :=
    measureHeat_withDensity_real hRi.1.aestronglyMeasurable.aemeasurable hR₀ l x
  have hh := actual_band_heat_source_mass hn p pair hs hε hb hM u q hq hq₀ hu
    hc hcc ht hl htU hsmall hν
  change (∫ x, measureHeat ν l x ∂σ) ≤ _ at hh
  simp_rw [hH,hνMass,ENNReal.toReal_ofReal (integral_nonneg_of_ae hR₀)] at hh
  have hConst : 0 ≤ (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ)) := by
    have hC₀ := hc.trans_le hcc
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  exact hh.trans (mul_le_mul_of_nonneg_left hRi.2 hConst)

end YauGap.Moving
