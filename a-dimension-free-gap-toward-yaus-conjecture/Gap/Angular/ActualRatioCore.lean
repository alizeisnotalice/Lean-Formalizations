module

public import Gap.Angular.ActualObstacleSecondMultiplier
public import Gap.Angular.WeakLocalRatio

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Intrinsic bound for the actual weak ratio before applying a local trace
for the obstacle measure. Constants depend only on the clipping and obstacle
parameters, allowing a common positive weight to supply the trace. -/
theorem actual_ratio_multiplier_before_trace {ε b M : ℝ}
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
        ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
        (∫ x,(η x)^2*‖dξ x‖^2 ∂round n) ≤
          (C₁/s)*(∫ x,W x*η x^2 ∂weighted ρ)+C₀*(∫ x,‖gradS η x‖^2 ∂round n) := by
  obtain ⟨ψ,hψ,hψC,hVal,hDeriv,B₀,B₁,hB₀,hB₁,hψ₀,hψ₁⟩ := exists_local_ratio_cutoff_jet (M := M) hb
  let A₀ := 16*M^4/ε
  let A₁ := 2*M^6+128*M^6/ε
  let C₀ := 2*B₀^2*(4*M^8)+2*B₁^2*(40*M^10)
  let C₁ := 2*B₀^2*A₀+2*B₁^2*A₁
  refine ⟨C₀,C₁,by unfold C₀; positivity,by unfold C₁ A₀ A₁; positivity,?_⟩
  intro n hn ρ A p h s hs u q hq hXq hq₀ hu
  let μ := round n
  let τ := weighted ρ
  let Q := roundH2Value q
  let dQ := roundH2Gradient q
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  have hab : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hQ : weightedH2Value p q =ᵐ[μ] Q := hab (p.volumeToWeighted_ae Q)
  have huq := obstacle_solution_below hn p h hs.le hε.le hu
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [huq,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huM
  have huM' : ∀ᵐ x ∂μ, weightedH2Value p u x ≤ M := hab huM
  have hBound : ∀ᵐ x ∂μ, |W x| ≤ M^4 := huM'.mono fun x hx ↦ by
    let z := max (weightedH2Value p u x-b) 0
    change |z^4| ≤ _
    rw [abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx,hb.le]) hM) 4
  let ξ x := W x*ψ (Q x)
  let dξ x := ψ (Q x) • dW x+(W x*deriv ψ (Q x)) • dQ x
  have hRatio : ξ =ᵐ[μ] fun x ↦ W x/weightedH2Value p q x := by
    filter_upwards [hQ,hab huq,hab hq] with x hx hy hz
    change W x*ψ (Q x) = W x/weightedH2Value p q x
    by_cases hActive : b ≤ weightedH2Value p q x
    · rw [← hx,hVal _ hActive hz]
      simp only [div_eq_mul_inv,one_mul]
    · have hZ : max (weightedH2Value p u x-b) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (hy.trans (le_of_not_ge hActive)))
      have hWZ : W x = 0 := by simp [W,obstacleWeight,hZ]
      rw [hWZ,zero_mul,zero_div]
  have hWL (x : Amb n) (hx : weightedH2Value p u x ≤ b) : W x = 0 ∧ dW x = 0 := by
    have hz : max (weightedH2Value p u x-b) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
    simp [W,dW,obstacleWeight,obstacleWeightedGrad,hz]
  have hDiff : ∀ᵐ x ∂μ, dW x-(W x/weightedH2Value p q x) • dQ x =
      weightedH2Value p q x • dξ x := by
    filter_upwards [hQ,hab huq,hab hq] with x hx hy hz
    by_cases hxA : b < weightedH2Value p q x
    · let a := weightedH2Value p q x
      have ha : a ≠ 0 := (hb.trans hxA).ne'
      have hc : a*(1/a)=1 := by field_simp
      have he : a*(W x * (-(a^2)⁻¹)) = -(W x/a) := by field_simp
      change dW x-(W x/a) • dQ x =
        a • (ψ (Q x) • dW x+(W x*deriv ψ (Q x)) • dQ x)
      rw [← hx,hVal _ hxA.le hz,hDeriv _ hxA hz,smul_add,smul_smul,smul_smul,hc,he,one_smul,neg_smul,sub_eq_add_neg]
    · obtain ⟨hw,hdw⟩ := hWL x (hy.trans (le_of_not_gt hxA))
      simp [hw,hdw,dξ]
  have hByWeight : ∀ᵐ x ∂τ, |W x/weightedH2Value p q x| ≤ b⁻¹*W x := by
    filter_upwards [huq] with x hx
    by_cases hActive : b ≤ weightedH2Value p q x
    · have hqpos : 0 < weightedH2Value p q x := hb.trans_le hActive
      have hw := obstacleWeight_nonneg b (weightedH2Value p u) x
      rw [abs_of_nonneg (div_nonneg hw hqpos.le),div_eq_mul_inv,mul_comm (W x)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hb hActive) hw
    · simp [(hWL x (hx.trans (le_of_not_ge hActive))).1]
  have hE (η : Amb n → ℝ) (hη : ContDiff ℝ ∞ η) :=
    weak_local_ratio_energy hW (pow_nonneg hM 4) hBound q hψ hψC hB₀ hψ₀ hψ₁ hη
  refine ⟨dξ,volumeHOne_congr_ae (hE (fun _ ↦ 0) contDiff_const).1 hRatio (EventuallyEq.rfl),
    hDiff,hByWeight,?_⟩
  intro η hη
  let F := ∫ x,‖gradS η x‖^2 ∂μ
  let E := ∫ x,W x*(η x)^2 ∂τ
  have hFirst := actual_obstacle_weight_multiplier hn p h hs hε hε₁ hb.le hM u q hq hXq hu hη
  have hSecond := actual_obstacle_second_multiplier hn p h hs hε hε₁ hb.le hM u q hq hXq hu hη
  refine (hE η hη).2.trans ((add_le_add (mul_le_mul_of_nonneg_left hFirst (by positivity))
    (mul_le_mul_of_nonneg_left hSecond (by positivity))).trans_eq ?_)
  change 2*B₀^2*((16*M^4/(ε*s))*E+4*M^8*F)+
    2*B₁^2*((2*M^6/s+128*M^6/(ε*s))*E+40*M^10*F) = C₁/s*E+C₀*F
  unfold C₀ C₁ A₀ A₁
  field_simp [hs.ne',hε.ne']
  ring

end YauGap.Geometry
