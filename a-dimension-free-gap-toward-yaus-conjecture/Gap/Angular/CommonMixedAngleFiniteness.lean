module

public import Gap.Angular.CommonShortCurvature
public import Gap.Core.Comparison.CommonAngle
public import Gap.Geometry.CommonLocalTensorTimeBudget

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The two mixed angles, in either endpoint order, have finite positive
logarithmic-time masses uniformly over the short heat fraction at fixed data. -/
theorem common_mixed_angle_uniform_finite (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ}
    (m : CommonMask Q c C T 1 F) {W : Amb n → ℝ} (hW : Charge W) (hLaw : raw (ρ*W) = Q.law) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ η : ℝ,
      mixedTime T η (RoundNormal.angularI n hn ρ A) W W F ≤ D ∧
      mixedTime T η (RoundNormal.angularIHat n hn ρ A) W W F ≤ D := by
  let w := ρ*W
  have hw := (rho_charge p pair).mul hW
  obtain ⟨M,hM⟩ := hw.bdd
  have hν : ∀ᵐ x ∂Q.law, ‖x‖ = Real.sqrt n := hLaw ▸ raw_support (ρ*W)
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  let D := ENNReal.ofReal M * (ENNReal.ofReal (commonBandLength c C)*Q.law univ)
  have hD : D < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  refine ⟨D,hD,?_⟩
  intro η
  have hAll (L : Test n) (hL : Observable L) (hB : ∀ x, ‖x‖ = Real.sqrt n → ∀ g, L x g ≤ 1) :
      (∫⁻ t,Comparison.pair hn (η*t) (ρ*W) ((ρ*W)*F t) L ∂logTime T) ≤ D := by
    have hPt (t : ℝ) (ht : t ∈ Ioc 0 T) :
        Comparison.pair hn (η*t) (ρ*W) ((ρ*W)*F t) L ≤
          ENNReal.ofReal M * (Q.law.restrict (centralBand c C s Q.scale t)) univ := by
      let G := ρ*(W*F t)
      have hG := (rho_charge p pair).mul (hW.mul (m.mask t ht).charge)
      have hRaw := common_short_masked_source_le Q B (m.mask t ht) hW hLaw
      rw [mul_assoc ρ W (F t),pair_comm hn (η*t) hw hG hL]
      change Comparison.pair hn (η*t) G w L ≤ _
      have hRow (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : row hn (η*t) w L x ≤ M := by
        unfold row
        let : IsProbabilityMeasure (tensorHeatLaw n hn (Real.toNNReal (η*t))) := tensorHeatLaw_probability hn _
        have hBound (g : TensorRotationGroup n) : w ((g : End n) x)*L x g ≤ M := by
          have hR : ‖(g : End n) x‖ = Real.sqrt n := by rw [Unitary.norm_map,hx]
          exact (mul_le_of_le_one_right (hw.pos _ hR) (hB x hx g)).trans
            ((le_abs_self _).trans (hM _ hR))
        have he := integral_mono (row_int hn (η*t) hw.meas hM hx (continuous_slice hL.cont x))
          (integrable_const M) hBound
        simpa only [integral_const,probReal_univ,one_smul] using he
      calc
        _ ≤ ∫⁻ x,ENNReal.ofReal (G x)*ENNReal.ofReal M ∂round n := by
          unfold Comparison.pair
          apply lintegral_mono_ae
          filter_upwards [round_support n] with x hx
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hRow x hx)) _
        _ = ENNReal.ofReal M*(raw G) univ := by
          rw [lintegral_mul_const _ hG.meas.ennreal_ofReal,show (raw G) univ =
            ∫⁻ x,ENNReal.ofReal (G x) ∂round n by rw [raw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ],mul_comm]
        _ ≤ _ := mul_le_mul_right (hRaw Set.univ) _
    refine (lintegral_mono_ae ((ae_time T).mono hPt)).trans ?_
    let S t := Q.law.restrict (centralBand c C s Q.scale t)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hh := common_fixed_band_time_lintegral B hν (f := fun _ ↦ (1:ℝ≥0∞)) aemeasurable_const
    simp only [lintegral_const,one_mul] at hh
    exact mul_le_mul_right hh _
  obtain ⟨hI,hIhat⟩ := mixedTime_eq Q m hW hW η
  rw [hI,hIhat]
  exact ⟨hAll _ (tangent_obs hn pair) (fun x hx g ↦ (losses_range hn pair hx g).1.2),
    hAll _ (exterior_obs hn pair) (fun x hx g ↦ (losses_range hn pair hx g).2.2)⟩

end YauGap.Geometry
