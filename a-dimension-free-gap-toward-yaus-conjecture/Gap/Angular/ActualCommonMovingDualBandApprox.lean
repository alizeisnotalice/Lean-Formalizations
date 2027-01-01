module

public import Gap.Angular.MovingDualBandApprox
public import Gap.Endpoint.CommonLogDisplacement

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Actual smooth spatial test approximants for the common logarithmic
moving partition, with a derivative independent of the dyadic band. -/
theorem actual_common_movingDualBandCutoff_approx
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    {D : ℝ} (hD : 0 ≤ D) (hDB : ∀ j : ℤ, ∀ r, |deriv (movingDualBandBump j) r| ≤ D)
    (j : ℤ) {α : ℝ} (hα : 0 < α) :
    let v := Q.scale
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-movingDualBandCutoff s (v t) j x| ≤ α ∧
        (x ∉ centralBand ((2:ℝ)^(j-2)) ((2:ℝ)^(j+2)) s v t → χ x = 0) ∧
        ‖gradS χ x‖ ≤ (174*D/Real.log 2)/Real.sqrt t := by
  let v := Q.scale
  let S := Metric.sphere (0:Amb n) (Real.sqrt n)
  have ht₁ : t ≤ Q.U := by linarith only [ht,htU]
  have hSp {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :=
    Q.spatial hs ht ht₁ hx
  have hNE : S.Nonempty := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
    (Real.sqrt_nonneg _)
  obtain ⟨x,hx⟩ := hNE
  have hxR (z : Amb n) (hz : z ∈ S) : ‖z‖ = Real.sqrt n := by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hz
  have hv : Continuous (v t) := (hSp (hxR x hx)).2.2.1.continuous
  obtain ⟨z,hz,hMin⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_isMinOn ⟨x,hx⟩ hv.continuousOn
  have hm : 0 < v t z := (Q.temporal hs (hxR z hz) ht htU).1
  have hm' (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : v t z ≤ v t y :=
    hMin (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy)
  exact movingDualBandCutoff_uniform_approx hn ht hm hs hm'
    (fun _ hx ↦ (hSp hx).1) (fun _ hx ↦ (hSp hx).2.1)
    (fun _ hδ ↦ Q.smooth_approx hs ht ht₁ hδ)
    hD hDB j hα

end YauGap.Geometry
