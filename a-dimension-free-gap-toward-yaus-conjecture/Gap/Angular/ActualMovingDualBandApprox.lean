module

public import Gap.Angular.MovingDualBandApprox
public import Gap.Angular.ActualSingleSourceTraces

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Actual smooth spatial test approximants for the published unmodified
single-obstacle logarithmic moving partition. -/
theorem actual_movingDualBandCutoff_approx
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {D : ℝ} (hD : 0 ≤ D) (hDB : ∀ j : ℤ, ∀ r, |deriv (movingDualBandBump j) r| ≤ D)
    (j : ℤ) {α : ℝ} (hα : 0 < α) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-movingDualBandCutoff s (v t) j x| ≤ α ∧
        (x ∉ centralBand ((2:ℝ)^(j-2)) ((2:ℝ)^(j+2)) s v t → χ x = 0) ∧
        ‖gradS χ x‖ ≤ (174*D/Real.log 2)/Real.sqrt t := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := Metric.sphere (0:Amb n) (Real.sqrt n)
  have ht₁ : t ≤ ε^2/32 := by linarith only [ht,htU]
  have hSp {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :=
    actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht ht₁ hx
  have hNE : S.Nonempty := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  obtain ⟨x,hx⟩ := hNE
  have hxR (z : Amb n) (hz : z ∈ S) : ‖z‖ = Real.sqrt n := by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hz
  have hv : Continuous (v t) := (hSp (hxR x hx)).2.2.1.continuous
  obtain ⟨z,hz,hMin⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_isMinOn ⟨x,hx⟩ hv.continuousOn
  have hm : 0 < v t z := (actual_moving_log_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU (hxR z hz)).1
  have hm' (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : v t z ≤ v t y :=
    hMin (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy)
  exact movingDualBandCutoff_uniform_approx hn ht hm hs hm'
    (fun _ hx ↦ (hSp hx).1) (fun _ hx ↦ (hSp hx).2.1)
    (fun _ hδ ↦ actual_scale_smooth_approx hn p h hs hε hM u q hq hu ht ht₁ hδ)
    hD hDB j hα

end YauGap.Geometry
