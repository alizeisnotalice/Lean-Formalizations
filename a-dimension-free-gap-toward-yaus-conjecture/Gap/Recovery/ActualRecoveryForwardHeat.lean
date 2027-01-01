module

public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonLawMassBudget
public import Gap.Recovery.RecoveryRowChargeData

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Moving Endpoint Selection Heat Geometry
open scoped ENNReal

/-- The actual row-relative logarithmic coordinate is equivalent to the
half-open moving dyadic band, at every positive scale. -/
theorem logBand_eq_dyadicBand {X : Type*} {v : ℝ → X → ℝ} {s t : ℝ}
    (hs : 0 < s) {x : X} (hx : 0 < v t x) (j : ℤ) :
    x ∈ logarithmicDyadicBands (fun z => Real.log (v t z/s)) j ↔
    x ∈ dyadicBand s v j t := by
  unfold logarithmicDyadicBands dyadicBand
  simp only [mem_setOf_eq]
  have h₁ := Real.log_le_log_iff (zpow_pos (by norm_num : (0:ℝ)<2) j) (div_pos hx hs)
  have h₂ := Real.log_lt_log_iff (div_pos hx hs) (zpow_pos (by norm_num : (0:ℝ)<2) (j+1))
  rw [Real.log_zpow] at h₁ h₂
  simp only [Int.cast_add,Int.cast_one] at h₂
  exact and_congr h₁ h₂

/-- Gaussian index bound on the logarithmic scale used by the recovery
law. Unlike the score estimate, its input is directly the physical
row-coordinate partition, not a separately chosen central center. -/
theorem row_log_gaussian {c C u s : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hu : 0 < u) (hs : 0 < s) (j : ℤ)
    (hj : (j:ℝ)*Real.log 2 ≤ Real.log (u/s) ∧ Real.log (u/s) < ((j:ℝ)+1)*Real.log 2) :
    let R := |Real.log c|+|Real.log C|+Real.log 2
    let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log u)
    Real.exp (-(d^2/245760000)) ≤
      Real.exp (R^2/245760000)*Real.exp (-((Real.log 2)^2/491520000)*(j:ℝ)^2) := by
  let R := |Real.log c|+|Real.log C|+Real.log 2
  let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log u)
  let z := Real.log (u/s)
  let b := Real.log 2
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hR : 0 ≤ R := by unfold R; positivity [hb]
  have hd : 0 ≤ d := le_max_left _ _
  have hdlo : Real.log c-z ≤ d := by
    unfold d logBandDistance z
    rw [Real.log_mul hc.ne' hs.ne',Real.log_div hu.ne' hs.ne']
    exact (le_of_eq (by ring : Real.log c-(Real.log u-Real.log s) = Real.log c+Real.log s-Real.log u)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hdhi : z-Real.log C ≤ d := by
    unfold d logBandDistance z
    rw [Real.log_mul hC.ne' hs.ne',Real.log_div hu.ne' hs.ne']
    exact (le_of_eq (by ring : Real.log u-Real.log s-Real.log C = Real.log u-(Real.log C+Real.log s))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hJ₁ : (j:ℝ)*b ≤ z := hj.1
  have hJ₂ : z < ((j:ℝ)+1)*b := hj.2
  have hAbs : |(j:ℝ)*b| ≤ d+R := by
    apply abs_le.mpr
    constructor
    · unfold R b z at *
      nlinarith only [hJ₂,hdlo,neg_le_abs (Real.log c),abs_nonneg (Real.log C)]
    · unfold R b z at *
      linarith only [hJ₁,hdhi,le_abs_self (Real.log C),abs_nonneg (Real.log c),hb.le]
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs,mul_pow] at hSq
  change Real.exp (-(d^2/245760000)) ≤ Real.exp (R^2/245760000)*Real.exp (-(b^2/491520000)*(j:ℝ)^2)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hSq,sq_nonneg (d-R)]

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Actual forward heat on every logarithmic row band, including for any
law dominated by a multiple of the restricted common source. All constants
precede dimension, source, time and band index. -/
theorem actual_recovery_forward_heat {c C K : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hK : 0 ≤ K) :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
      (hSmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) {σ : Measure (Amb n)}
      (hσ : σ ≤ ENNReal.ofReal K • (Q.law.restrict (centralBand c C s Q.scale t)))
      {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n),
      (∫ y,kernel n l x y ∂σ) ≤ D*(s/t)*(t/l)^(51/100:ℝ) ∧
      ∀ j : ℤ, x ∈ logarithmicDyadicBands (fun y => Real.log (Q.scale t y/s)) j →
        (∫ y,kernel n l y x ∂σ) ≤ D*(s/t)*(t/l)^(51/100:ℝ)*
          Real.exp (-((Real.log 2)^2/491520000)*(j:ℝ)^2) := by
  let R := |Real.log c|+|Real.log C|+Real.log 2
  let D₀ := 24*C*Real.exp 1935000
  let D := K*D₀*Real.exp (R^2/245760000)
  have hC := hc.trans_le hcc
  refine ⟨D,by unfold D D₀; positivity,?_⟩
  intro n hn ρ A p pair s ι Q hs t ht htU hSmall σ hσ l hl x hx
  let ν := Q.law.restrict (centralBand c C s Q.scale t)
  let _ : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let _ : IsFiniteMeasure (ENNReal.ofReal K • ν) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hM := measureHeat_mono hn (Measure.ae_smul_measure hν _) hσ hl.1 hx
  unfold measureHeat at hM
  rw [integral_smul_measure,ENNReal.toReal_ofReal hK,smul_eq_mul] at hM
  let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (Q.scale t x))
  have hB := Q.restricted_band_heat hs hc hcc ht htU hSmall hl hx
  change measureHeat ν l x ≤ D₀*(s/t)*(t/l)^(51/100:ℝ)*Real.exp (-(d^2/245760000)) at hB
  have hBound : (∫ y,kernel n l x y ∂σ) ≤ K*(D₀*(s/t)*(t/l)^(51/100:ℝ))*Real.exp (-(d^2/245760000)) := by
    exact hM.trans ((mul_le_mul_of_nonneg_left hB hK).trans_eq (by ring))
  have hBase : 0 ≤ K*(D₀*(s/t)*(t/l)^(51/100:ℝ)) := by unfold D₀; positivity [hl.1]
  have hExp : Real.exp (-(d^2/245760000)) ≤ Real.exp (R^2/245760000) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg d,sq_nonneg R]
  refine ⟨hBound.trans ((mul_le_mul_of_nonneg_left hExp hBase).trans_eq ?_),?_⟩
  · unfold D; ring
  · intro j hj
    have hj' : (j:ℝ)*Real.log 2 ≤ Real.log (Q.scale t x/s) ∧
      Real.log (Q.scale t x/s) < ((j:ℝ)+1)*Real.log 2 := hj
    have hG := row_log_gaussian hc hC (Q.temporal hs hx ht htU).1 hs j hj'
    simp_rw [kernel_symm l (y := x)]
    exact hBound.trans ((mul_le_mul_of_nonneg_left hG hBase).trans_eq (by unfold D; ring))

end YauGap.Recovery
