module

public import Gap.Endpoint.BoundedRoundGraphAlgebra
public import Gap.Endpoint.RoundHeatSmoothingBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Moving Geometry Selection Recovery
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- The weak gradient of the heat-smoothed exceptional-set cutoff
multiplied by the positive second marker. -/
def defectCutoffGradient (χ : ℝ → ℝ) (F : RoundDomain n)
    (p : Amb n → ℝ) (x : Amb n) : Amb n :=
  p x • weakProfileGradient F χ x+weakProfile F χ x • gradS p x

/-- The physical gradient of the fixed-order coefficient in the mixed
test, including its tail cutoff. -/
def defectCoefficientGradient (Φ ζ : ℝ → ℝ) (J H : RoundDomain n)
    (x : Amb n) : Amb n :=
  weakProfile H ζ x • weakProfileGradient J Φ x+weakProfile J Φ x • weakProfileGradient H ζ x

/-- The actual (P:24) per-time test form. The wedge is the genuine weak
exterior derivative with one derivative on the fixed-order coefficient. -/
theorem actual_defect_cutoff_exterior (hn : 0 < n)
    (F J H : RoundDomain n) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ x ∂round n, |roundH2Value F x| ≤ B)
    (hJ : ∀ᵐ x ∂round n, |roundH2Value J x| ≤ B)
    (hH : ∀ᵐ x ∂round n, |roundH2Value H x| ≤ B)
    {p : Amb n → ℝ} (hp : ContDiff ℝ ∞ p)
    (χ Φ ζ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζ) :
    ∃ q : Form n, ∃ d : Two n,
      (q =ᵐ[round n] fun x => (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x) ∧
      (d =ᵐ[round n] fun x => wedgeComponents (defectCoefficientGradient Φ ζ J H x)
        (defectCutoffGradient χ F p x)) ∧ Exterior q d := by
  let μ := round n
  have build (U : RoundDomain n) (hU : ∀ᵐ x ∂μ, |roundH2Value U x| ≤ B)
      (e : ℝ → ℝ) (he : ContDiff ℝ 2 e) (hec : HasCompactSupport e) :
      ∃ (V : RoundDomain n) (C : ℝ), 0 ≤ C ∧
        (∀ᵐ x ∂μ, |roundH2Value V x| ≤ C) ∧
        (roundH2Value V =ᵐ[μ] weakProfile U e) ∧
        roundH2Gradient V =ᵐ[μ] weakProfileGradient U e := by
    obtain ⟨V,hV,hDV,-⟩ := bounded_round_graph_profile hn U hB hU he hec
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (-B) B) he.continuous.abs.continuousOn
    refine ⟨V,max 0 C,le_max_left _ _,?_,hV,hDV⟩
    filter_upwards [hU,hV] with x hx hPx
    rw [hPx]
    exact (hC ⟨roundH2Value U x,abs_le.mp hx,rfl⟩).trans (le_max_right _ _)
  obtain ⟨U,Bχ,hBχ,hU,hUV,hDU⟩ := build F hF χ hχ hχc
  obtain ⟨V,BΦ,hBΦ,hV,hVV,hDV⟩ := build J hJ Φ hΦ hΦc
  obtain ⟨Z,Bζ,hBζ,hZ,hZV,hDZ⟩ := build H hH ζ hζ hζc
  let p₀ := smoothRoundH2 μ (round_support n) p hp
  have hp₀ : roundH2Value p₀ =ᵐ[μ] p :=
    (memLp_roundSupport (round_support n) hp.continuous).coeFn_toLp
  have hdp₀ : roundH2Gradient p₀ =ᵐ[μ] gradS p :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hp).continuous).coeFn_toLp
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hp.continuous.continuousOn
  have hpC : ∀ᵐ x ∂μ, |roundH2Value p₀ x| ≤ max 0 C := by
    filter_upwards [hp₀,hC] with x hx hy
    rw [hx,← Real.norm_eq_abs]
    exact hy.trans (le_max_right _ _)
  obtain ⟨B₀,hBV,hDG,-⟩ := bounded_round_graph_product hn U p₀ hBχ (le_max_left _ _) hU hpC
  obtain ⟨A₀,hAV,hDA,-⟩ := bounded_round_graph_product hn V Z hBΦ hBζ hV hZ
  have hB₀ : ∀ᵐ x ∂μ, |roundH2Value B₀ x| ≤ Bχ*max 0 C := by
    filter_upwards [hBV,hU,hpC] with x hx hy hz
    rw [hx,abs_mul]
    exact mul_le_mul hy hz (abs_nonneg _) hBχ
  have hA₀ : ∀ᵐ x ∂μ, |roundH2Value A₀ x| ≤ BΦ*Bζ := by
    filter_upwards [hAV,hV,hZ] with x hx hy hz
    rw [hx,abs_mul]
    exact mul_le_mul hy hz (abs_nonneg _) hBΦ
  have hBgrad : roundH2Gradient B₀ =ᵐ[μ] defectCutoffGradient χ F p := by
    filter_upwards [hDG,hUV,hDU,hp₀,hdp₀] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,h₄,h₅]
    rfl
  have hAgrad : roundH2Gradient A₀ =ᵐ[μ] defectCoefficientGradient Φ ζ J H := by
    filter_upwards [hDA,hVV,hDV,hZV,hDZ] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,h₄,h₅]
    rfl
  obtain ⟨q,d,hq,hd,hEx⟩ := bounded_round_graph_exterior_product hn A₀ B₀
    (mul_nonneg hBΦ hBζ) (mul_nonneg hBχ (le_max_left _ _)) hA₀ hB₀
  refine ⟨q,d,?_,?_,hEx⟩
  · filter_upwards [hq,hAV,hVV,hZV,hBgrad] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,h₄,h₅]
  · filter_upwards [hd,hAgrad,hBgrad] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]

/-- The exceptional cutoff can be the heat of an arbitrary measurable
center set, exactly as in (P:23). -/
theorem actual_exceptional_cutoff_exterior (hn : 0 < n)
    (D : Set (Amb n)) (hD : MeasurableSet D) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (F J H : RoundDomain n) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ x ∂round n, |roundH2Value F x| ≤ B)
    (hJ : ∀ᵐ x ∂round n, |roundH2Value J x| ≤ B)
    (hH : ∀ᵐ x ∂round n, |roundH2Value H x| ≤ B)
    (χ Φ ζ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζ) :
    let p := heatApply (Heat.kernel n) (ε*t) (D.indicator (fun _ => (1 : ℝ)))
    ∃ q : Form n, ∃ d : Two n,
      (q =ᵐ[round n] fun x => (weakProfile J Φ x*weakProfile H ζ x) • defectCutoffGradient χ F p x) ∧
      (d =ᵐ[round n] fun x => wedgeComponents (defectCoefficientGradient Φ ζ J H x)
        (defectCutoffGradient χ F p x)) ∧ Exterior q d := by
  let f : RoundL2 n := indicatorConstLp 2 hD.nullMeasurableSet (measure_ne_top (round n) D) (1 : ℝ)
  have hp := roundHeatL2_smooth (Heat.actual_heat_kernel hn) (mul_pos hε ht) f
  have he : heatApply (Heat.kernel n) (ε*t) f =
      heatApply (Heat.kernel n) (ε*t) (D.indicator (fun _ => (1 : ℝ))) :=
    Recovery.heatApply_congr_ae_of_ne_zero (Heat.kernel n) (mul_pos hε ht).ne' indicatorConstLp_coeFn
  rw [he] at hp
  exact actual_defect_cutoff_exterior hn F J H hB hF hJ hH hp χ Φ ζ hχ hΦ hζ hχc hΦc hζc

end YauGap.Endpoint
