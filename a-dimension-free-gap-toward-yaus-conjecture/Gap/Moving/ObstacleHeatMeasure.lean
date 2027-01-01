module

public import Gap.Moving.ObstacleMassBudget
public import Gap.Moving.RoundTransition

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem obstacleMeasure_bound (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (hb : 0 ≤ b)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0) :
    obstacleMeasure (weighted ρ) b (weightedH2Value p u) ≤
      ENNReal.ofReal (M^4*p.upper) • round n := by
  have huq := obstacle_solution_below hn p h hs hε hu
  have hW : ∀ᵐ x ∂weighted ρ, obstacleWeight b (weightedH2Value p u) x ≤ M^4 := by
    filter_upwards [huq,hq] with x hux hqx
    change (max ((weightedH2Value p u) x-b) 0)^4 ≤ M^4
    have hMx := (abs_nonneg _).trans hqx
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le
      ((sub_le_self _ hb).trans (hux.trans ((le_abs_self _).trans hqx))) hMx) _
  have hupper : 0 ≤ p.upper := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    have hx' : ‖x‖ = Real.sqrt n := by simpa only [mem_sphere,dist_zero_right] using hx
    exact (p.lower_pos.le.trans (p.lower_le x hx')).trans (p.le_upper x hx')
  have hLe : obstacleMeasure (weighted ρ) b (weightedH2Value p u) ≤ ENNReal.ofReal (M^4) • weighted ρ := by
    rw [← withDensity_const,obstacleMeasure]
    exact withDensity_mono (hW.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  refine hLe.trans ?_
  have hM4 : 0 ≤ M^4 := by rw [show M^4 = (M^2)^2 by ring]; positivity
  rw [ENNReal.ofReal_mul hM4,mul_smul]
  gcongr
  exact p.weighted_le

theorem obstacleMeasure_support (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b : ℝ) :
    ∀ᵐ x ∂obstacleMeasure (weighted ρ) b (weightedH2Value p u), ‖x‖ = Real.sqrt n :=
  (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1

theorem measureHeat_obstacle_eq (p : RoundDensityBounds ρ) (u : RoundDomain n) (b t : ℝ) (x : Amb n) :
    measureHeat (obstacleMeasure (weighted ρ) b (weightedH2Value p u)) t x =
      stressHeatApply (weighted ρ) (obstacleWeight b (weightedH2Value p u)) t x := by
  unfold measureHeat obstacleMeasure stressHeatApply
  rw [integral_withDensity_eq_integral_toReal_smul₀]
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [ENNReal.toReal_ofReal (obstacleWeight_nonneg _ _ _),smul_eq_mul,mul_comm]
  · have he : (fun y => obstacleWeight b (weightedH2Value p u) y) =
        fun y => posPow 4 ((weightedH2Value p u) y-b) := rfl
    change AEMeasurable (fun x => ENNReal.ofReal (posPow 4 ((weightedH2Value p u) x-b))) (weighted ρ)
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((continuous_posPow 4).measurable.comp_aemeasurable
      ((Lp.aestronglyMeasurable _).aemeasurable.sub aemeasurable_const))
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem measureHeat_mono (hn : 0 < n) {σ ν : Measure (Amb n)} [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n) (hσν : σ ≤ ν) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : measureHeat σ t x ≤ measureHeat ν t x := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hs : ∀ᵐ y ∂ν, y ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hν
  have hi : Integrable (kernel n t x) ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem hs]
    exact (kernel_slice hn ht x).continuous.continuousOn.integrableOn_compact (isCompact_sphere _ _)
  exact integral_mono_measure hσν (hν.mono fun y hy => (kernel_positive hn ht hx hy).le) hi

theorem measureHeat_le_of_le_smul_round (hn : 0 < n) {σ : Measure (Amb n)} {L : ℝ} (hL : 0 ≤ L)
    (hσ : σ ≤ ENNReal.ofReal L • round n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : measureHeat σ t x ≤ L := by
  let : IsFiniteMeasure (ENNReal.ofReal L • round n) := ⟨by
    rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hh : ∀ᵐ y ∂ENNReal.ofReal L • round n, ‖y‖ = Real.sqrt n :=
    Measure.ae_smul_measure (round_support n) _
  have h := measureHeat_mono hn hh hσ ht hx
  unfold measureHeat at h
  rwa [integral_smul_measure,ENNReal.toReal_ofReal hL,smul_eq_mul,kernel_mass hn ht hx,mul_one] at h

end YauGap.Moving
