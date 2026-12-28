module
public import R543.ActualGroupedMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def ballSmoothVolume (d:ℕ)(h:ℝ):ℝ≥0∞:=volume (closedBall (0:EVec d) h)

theorem ballSmoothVolume_pos {d:ℕ}{h:ℝ}(hh:0 < h):0 < ballSmoothVolume d h:=
  measure_closedBall_pos volume 0 hh
theorem ballSmoothVolume_lt_top (d:ℕ)(h:ℝ):ballSmoothVolume d h<∞:=measure_closedBall_lt_top


def ballVolumeFactor (d:ℕ):ℝ:=Real.sqrt Real.pi ^ d/Real.Gamma ((d:ℝ)/2+1)

theorem ballVolumeFactor_pos (d:ℕ):0 < ballVolumeFactor d:=by
  unfold ballVolumeFactor
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

theorem ballSmoothVolume_formula {d:ℕ}(hd:0 < d){h:ℝ}(hh:0 < h):
    ballSmoothVolume d h=ENNReal.ofReal (h^d*ballVolumeFactor d):=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  rw[ballSmoothVolume,EuclideanSpace.volume_closedBall,Fintype.card_fin,
    ←ENNReal.ofReal_pow hh.le,←ENNReal.ofReal_mul (by positivity)]
  rfl


def actualUniformBall (d:ℕ)(h:ℝ):Measure (EVec d):=
  (ballSmoothVolume d h)⁻¹•volume.restrict (closedBall 0 h)
theorem actualUniformBall_probability {d:ℕ}{h:ℝ}(hh:0 < h):IsProbabilityMeasure (actualUniformBall d h):=by
  constructor
  rw[actualUniformBall,smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel (ballSmoothVolume_pos hh).ne' (ballSmoothVolume_lt_top d h).ne

theorem actualUniformBall_supported {d:ℕ}{h:ℝ}:∀ᵐz∂actualUniformBall d h,‖z‖≤h:=by
  unfold actualUniformBall
  apply Measure.ae_smul_measure
  filter_upwards[ae_restrict_mem (μ:=volume) (s:=closedBall (0:EVec d) h) measurableSet_closedBall] with x hx
  simpa[mem_closedBall,dist_zero_right] using hx


end
end R545.Actual
