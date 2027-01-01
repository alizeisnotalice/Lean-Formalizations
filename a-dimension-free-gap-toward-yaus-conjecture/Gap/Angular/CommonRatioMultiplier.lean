module

public import Gap.Angular.ActualRatioCore
public import Gap.Recovery.CommonWeight
public import Gap.Geometry.LocalChargeDualM16

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery
open scoped ContDiff InnerProductSpace Topology ENNReal BigOperators

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Insert a positive common weight in the component's actual weak ratio
bound. This is the component estimate (M11) with a common scalar trace on
its localized smooth test. -/
theorem actual_common_ratio_multiplier {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (n : ℕ) (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) (hs : 0 < s)
      (u q : RoundDomain n)
      (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
      (hXq : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s q y| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ y ∂weighted ρ, max
        (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
        (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0),
    let W := obstacleWeight b (weightedH2Value p u)
    ∃ dξ : Amb n → Amb n, VolumeHOne (fun x ↦ W x / weightedH2Value p q x) dξ ∧
      (∀ᵐ x ∂round n,
        obstacleWeightedGrad b p u x-(W x/weightedH2Value p q x) • roundH2Gradient q x =
          weightedH2Value p q x • dξ x) ∧
      (∀ᵐ x ∂weighted ρ, |W x/weightedH2Value p q x| ≤ b⁻¹*W x) ∧
        ∀ {t c K : ℝ}, 0 < t → 0 < c → 0 ≤ K →
        ∀ {j : ℤ} {B : Set (Amb n)} {V η : Amb n → ℝ}, ContDiff ℝ ∞ η →
        (∀ x, x ∉ B → η x = 0) →
        (∀ᵐ x ∂(weighted ρ).restrict B, c*W x ≤ V x) →
        Integrable V ((weighted ρ).restrict B) →
        (∫ x in B,V x*η x^2 ∂weighted ρ) ≤ K*(2:ℝ)^j*s*scalarFirstEnergy t η →
        (∫ x,η x^2*‖dξ x‖^2 ∂round n) ≤ (C₀+C₁*K*(2:ℝ)^j/c)*scalarFirstEnergy t η := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hRatio⟩ := actual_ratio_multiplier_before_trace hε hε₁ hb hM
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro n hn ρ A p h s hs u q hq hXq hq₀ hu
  obtain ⟨dξ,hξ,hDiff,hBound,hEnergy⟩ := hRatio n hn ρ A p h s hs u q hq hXq hq₀ hu
  refine ⟨dξ,hξ,hDiff,hBound,?_⟩
  intro t c K ht hc hK j B V η hη hSupp hDom hVI hTrace
  let μ := round n
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let E := ∫ x,W x*η x^2 ∂τ
  let F := scalarFirstEnergy t η
  have H := h.2.2.1
  obtain ⟨U,hU⟩ := norm_ae_bounded_round H.2.1 (hη.continuous.pow 2).continuousOn
  have hTimes {f : Amb n → ℝ} (hf : Integrable f (τ.restrict B)) :
      Integrable (fun x ↦ f x*η x^2) (τ.restrict B) := by
    have hm : AEStronglyMeasurable (fun x ↦ η x^2) (τ.restrict B) := (hη.continuous.pow 2).aestronglyMeasurable
    simpa only [mul_comm (f _) (_^2)] using hf.bdd_mul hm (ae_restrict_of_ae hU)
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hh
    exact hx.trans ((le_abs_self _).trans hh)
  have hWI := (obstacleWeight_integrable p h u b M huM).restrict (s := B)
  have hE : c*E ≤ ∫ x in B,V x*η x^2 ∂τ := by
    have hWhole : E = ∫ x in B,W x*η x^2 ∂τ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hSupp x hx]; simp)).symm
    rw [hWhole,← integral_const_mul]
    apply integral_mono_ae ((hTimes hWI).const_mul _) (hTimes hVI)
    exact hDom.mono fun x hx ↦ by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hx (sq_nonneg (η x))
  have hEt : E ≤ K*(2:ℝ)^j*s*F/c := (le_div_iff₀ hc).2 (by
    rw [mul_comm]; exact hE.trans hTrace)
  have hGrad : (∫ x,‖gradS η x‖^2 ∂μ) ≤ F := by
    apply integral_mono ((isotropic_round_stress hn).integrable ((contDiff_gradS hη).continuous.norm.pow 2))
    · exact (isotropic_round_stress hn).integrable
        (((hη.continuous.pow 2).const_mul _).add ((contDiff_gradS hη).continuous.norm.pow 2))
    · exact fun x ↦ le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
  refine (hEnergy hη).trans ((add_le_add (mul_le_mul_of_nonneg_left hEt (div_nonneg hC₁ hs.le))
    (mul_le_mul_of_nonneg_left hGrad hC₀)).trans_eq ?_)
  change C₁/s*(K*(2:ℝ)^j*s*F/c)+C₀*F = (C₀+C₁*K*(2:ℝ)^j/c)*F
  field_simp [hs.ne',hc.ne']
  ring

end YauGap.Geometry
