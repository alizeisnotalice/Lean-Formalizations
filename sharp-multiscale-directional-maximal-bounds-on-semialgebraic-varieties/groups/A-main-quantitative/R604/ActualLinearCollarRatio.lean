module
public import R604.ActualGeneralLinearTestLift

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem actual_kernel_ball_collar_mass {n k:ℕ}(L:Ambient n→ₗ[ℝ] Ambient k)
    {R A:ℝ}(hR:0<R)(hA:A<R):
    (Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 (R-A))=
      (ENNReal.ofReal ((R-A)/R))^(Module.finrank ℝ (LinearMap.ker L))*
      (Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 R):=by
  have hPos:0<(R-A)/R:=div_pos (sub_pos.mpr hA) hR
  have he:((R-A)/R)*R=R-A:=div_mul_cancel₀ _ hR.ne'
  have H:=Measure.addHaar_ball_mul_of_pos
    (Measure.addHaar:Measure (LinearMap.ker L)) 0 hPos R
  rw [he] at H
  simpa [ENNReal.ofReal_pow hPos.le] using H

theorem actual_kernel_ball_collar_ratio {n k:ℕ}(L:Ambient n→ₗ[ℝ] Ambient k)
    {R A:ℝ}(hR:0<R)(hA:A<R):
    (Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 (R-A))/
      (Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 R)=
      (ENNReal.ofReal ((R-A)/R))^(Module.finrank ℝ (LinearMap.ker L)):=by
  have hp:0<(Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 R):=
    measure_ball_pos _ _ hR
  rw [actual_kernel_ball_collar_mass L hR hA,ENNReal.mul_div_cancel_right hp.ne' measure_ball_lt_top.ne]

theorem actual_kernel_ball_collar_tendsto {n k:ℕ}(L:Ambient n→ₗ[ℝ] Ambient k)(A:ℝ):
    Tendsto (fun R:ℝ=>(Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 (R-A))/
      (Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 R)) atTop (𝓝 1):=by
  have hA:Tendsto (fun R:ℝ=>A/R) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_id
  have hB:Tendsto (fun R:ℝ=>1-A/R) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=1)).sub hA
  have hDReal:Tendsto (fun R:ℝ=>(1-A/R)^(Module.finrank ℝ (LinearMap.ker L))) atTop (𝓝 1):=by
    simpa using hB.pow (Module.finrank ℝ (LinearMap.ker L))
  have hD:Tendsto (fun R:ℝ=>ENNReal.ofReal ((1-A/R)^(Module.finrank ℝ (LinearMap.ker L)))) atTop (𝓝 1):=by
    change Tendsto (ENNReal.ofReal ∘ (fun R:ℝ=>(1-A/R)^(Module.finrank ℝ (LinearMap.ker L)))) atTop (𝓝 1)
    simpa using (ENNReal.continuous_ofReal.tendsto 1).comp hDReal
  apply hD.congr'
  filter_upwards [eventually_gt_atTop (max 0 A)] with R hR
  have hR0:0<R:=(le_max_left _ _).trans_lt hR
  have hRA:A<R:=(le_max_right _ _).trans_lt hR
  rw [actual_kernel_ball_collar_ratio L hR0 hRA]
  have he:1-A/R=(R-A)/R:=by field_simp
  rw [he,ENNReal.ofReal_pow (div_nonneg (sub_nonneg.mpr hRA.le) hR0.le)]

end
end R604
