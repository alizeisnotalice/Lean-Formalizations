module

public import Gap.Moving.ActualAngularScalarBound
public import Gap.Core.Comparison.CommonLaw
public import Gap.Moving.BandHeatPair

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Selection YauGap.Geometry YauGap.Comparison

/-- The scalar pairing for the actual mixed-angle identity is the same
pairing of positive source measures that occurs in the band heat bound. -/
theorem actual_scalar_pairing_raw {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) (hF : Charge F) (hW : Charge W) :
    (∫ x, F x*heatApply (kernel n) l (ρ*W) x ∂weighted ρ) =
    ∫ x, measureHeat (raw (ρ*W)) l x ∂raw (ρ*F) := by
  have hWF : Charge (ρ*W) := (rho_charge p pair).mul hW
  have hFF : Charge (ρ*F) := (rho_charge p pair).mul hF
  rw [weighted_integral_eq_mul pair,raw,
    integral_withDensity_eq_integral_toReal_smul hFF.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [ENNReal.toReal_ofReal (hFF.pos _ hx),smul_eq_mul,← heat_raw hWF hl]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 900000 in
/-- The genuine angular forms against any band mask are bounded by its
scalar mixed heat envelope, using the original receiving law and the
original nonnegative source. -/
theorem actual_masked_angles_le_of_heat_envelope {n : ℕ} {ρ F W H : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {t l D K : ℝ}
    (ht : t ∈ Ioc 0 T) (hl : 0 < l) (hW : Charge W) (hH : Charge H)
    (hLaw : raw (ρ*W) = B.law) (m : MaskAt (B.central t) D F)
    (hK : ∀ᵐ y ∂raw (ρ*H), measureHeat (B.law.restrict (B.central t)) l y ≤ K) :
    let C₁ := D*K*((raw (ρ*H)) univ).toReal
    RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ ∧
    RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ := by
  let ν := raw (ρ*H)
  let μ := raw (ρ*(W*F))
  let σ := B.law.restrict (B.central t)
  have hμ : Charge (ρ*(W*F)) := (rho_charge B.p pair).mul (hW.mul m.charge)
  have hν : Charge (ρ*H) := (rho_charge B.p pair).mul hH
  let : IsFiniteMeasure ν := hν.finite
  let : IsFiniteMeasure μ := hμ.finite
  have hb : (∫ x, measureHeat ν l x ∂μ) ≤ D*K*(ν univ).toReal := by
    apply integral_measureHeat_le_of_density hn (raw_support _) (raw_support _) hl
    filter_upwards [hK,raw_support (ρ*H)] with y hy hY
    have hh := B.mask_heat ht ((rho_charge B.p pair).mul hW) hLaw m hl hY
    rw [mul_assoc,heat_raw hμ hl] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hy m.hd)
  obtain ⟨h₁,h₂⟩ := actual_angles_le_scalar hn B.p pair hl (hW.mul m.charge) hH
  have hE := actual_scalar_pairing_raw B.p pair hl (hW.mul m.charge) hH
  change _ = (∫ x, measureHeat ν l x ∂μ) at hE
  exact ⟨⟨h₁.1,h₁.2.trans (hE.trans_le hb)⟩,⟨h₂.1,h₂.2.trans (hE.trans_le hb)⟩⟩

/-- Exact large-time pointwise cost for both angles, before averaging the
Pareto tail. Its absolute coefficient is independent of the dimension. -/
theorem actual_long_angular_tail {n : ℕ} {ρ F W H : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {t l D : ℝ}
    (ht : t ∈ Ioc 0 T) (htl : t ≤ l) (hW : Charge W) (hH : Charge H)
    (hLaw : raw (ρ*W) = B.law) (m : MaskAt (B.central t) D F) :
    let C₁ := D*((24*C*Real.exp 1935000)*(s/t))*((raw (ρ*H)) univ).toReal
    RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ ∧
    RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ := by
  apply actual_masked_angles_le_of_heat_envelope B ht (ht.1.trans_le htl) hW hH hLaw m
  filter_upwards [raw_support (ρ*H)] with y hy
  exact actual_global_time_band_heat hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
    B.hc B.hcc ht.1 htl (B.small ht).1 (B.small ht).2 hy

end YauGap.Moving
