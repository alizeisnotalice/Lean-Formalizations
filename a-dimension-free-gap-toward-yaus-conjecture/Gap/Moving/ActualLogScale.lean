module

public import Gap.Moving.ActualSpatialScale
public import Gap.Moving.ActualTemporalScale
public import Gap.Moving.RoundLogChain

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace YauGap.Moving

/-- All three differential estimates (W:2) for the actual positive scale.
The numerical constants apply to every dimension and every smooth positive stress. -/
theorem actual_moving_log_scale {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let g := Real.log ∘ v t
    0 < v t x ∧
      (-48 ≤ t*deriv (fun l => Real.log (v l x)) t ∧ t*deriv (fun l => Real.log (v l x)) t ≤ 96) ∧
      ‖gradS g x‖ ≤ 68/Real.sqrt t ∧ |lapS g x| ≤ 9360/t := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let g := Real.log ∘ v t
  have htime := actual_temporal_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU hx
  have hspace := actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
    (show t ≤ ε^2/32 by linarith only [ht,htU]) hx
  have hv : 0 < v t x := htime.1
  have hchain := round_log_chain hn hspace.2.2.1 hx hv hspace.2.2.2
  have hgrad : t*‖gradS g x‖^2 ≤ 4608 := by
    change gradS g x = (v t x)⁻¹ • gradS (v t) x ∧ _ at hchain
    rw [hchain.1,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),mul_pow,inv_pow]
    have hbnd := hspace.1
    change t*‖gradS (v t) x‖^2 ≤ 4608*(v t x)^2 at hbnd
    have he : t*((v t x)^2)⁻¹*‖gradS (v t) x‖^2 =
        (t*‖gradS (v t) x‖^2)/(v t x)^2 := by ring
    rw [← mul_assoc,he]
    exact (div_le_iff₀ (pow_pos hv 2)).mpr hbnd
  have hLap : t*|lapS g x| ≤ 9360 := by
    have hEq₁ : lapS g x = (v t x)⁻¹*lapS (v t) x - ((v t x)^2)⁻¹*‖gradS (v t) x‖^2 := hchain.2
    have htri := mul_le_mul_of_nonneg_left (abs_sub ( (v t x)⁻¹*lapS (v t) x)
      (((v t x)^2)⁻¹*‖gradS (v t) x‖^2)) ht.le
    have hAbs : |((v t x)^2)⁻¹*‖gradS (v t) x‖^2| = ((v t x)^2)⁻¹*‖gradS (v t) x‖^2 :=
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
    rw [← hEq₁,abs_mul (v t x)⁻¹,abs_of_nonneg (inv_nonneg.mpr hv.le),hAbs] at htri
    have h₁ : t*((v t x)⁻¹*|lapS (v t) x|) ≤ 4752 := by
      have he : t*((v t x)⁻¹*|lapS (v t) x|) = (t*|lapS (v t) x|)/(v t x) := by ring
      rw [he]
      exact (div_le_iff₀ hv).mpr hspace.2.1
    have h₂ : t*(((v t x)^2)⁻¹*‖gradS (v t) x‖^2) ≤ 4608 := by
      have he : t*(((v t x)^2)⁻¹*‖gradS (v t) x‖^2) =
          (t*‖gradS (v t) x‖^2)/(v t x)^2 := by ring
      rw [he]
      exact (div_le_iff₀ (pow_pos hv 2)).mpr hspace.1
    linarith only [htri,h₁,h₂]
  refine ⟨hv,htime.2.1,?_,?_⟩
  · have hG : (‖gradS g x‖ * Real.sqrt t)^2 ≤ (68 : ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt ht.le]
      linarith only [hgrad]
    exact (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr (by nlinarith only [hG,show 0 ≤ ‖gradS g x‖*Real.sqrt t by positivity])
  · exact (le_div_iff₀ ht).mpr (by linarith only [hLap])

end YauGap.Moving
