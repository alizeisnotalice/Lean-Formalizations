module
public import R587.ActualCircleProbability
public import R587.ActualContinuousTrace
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem circleProbability_open_pos (U:Set Circle)(hU:IsOpen U)(hne:U.Nonempty):
    0<circleProbability U:=by
  obtain ⟨z,hz⟩:=hne
  have hR:Circle.exp '' Ioc (0:ℝ) (2*Real.pi)=univ:=by
    rw [show (2*Real.pi:ℝ)=0+2*Real.pi by ring,Circle.periodic_exp.image_Ioc Real.two_pi_pos]
    exact Circle.exp_surjective.range_eq
  obtain ⟨θ,hθ,hθz⟩:z∈Circle.exp '' Ioc (0:ℝ) (2*Real.pi):=hR.symm ▸ mem_univ z
  let V:=Circle.exp ⁻¹' U
  have hV:IsOpen V:=hU.preimage Circle.exp.continuous
  have hθV:θ∈V:=by change Circle.exp θ∈U;rw [hθz];exact hz
  have hθcl:θ∈closure (Ioo (0:ℝ) (2*Real.pi)):=by
    rw [closure_Ioo (by positivity)]
    exact ⟨hθ.1.le,hθ.2⟩
  have hne':(V∩Ioo (0:ℝ) (2*Real.pi)).Nonempty:=by
    have HH:=mem_closure_iff_nhds.mp hθcl V (hV.mem_nhds hθV)
    simpa only [inter_comm] using HH
  have hVol:0<volume (V∩Ioo (0:ℝ) (2*Real.pi)):=(hV.inter isOpen_Ioo).measure_pos volume hne'
  unfold circleProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply Circle.exp.continuous.measurable hU.measurableSet,
    Measure.restrict_apply (hU.measurableSet.preimage Circle.exp.continuous.measurable)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (show 0<(2*Real.pi)⁻¹ by positivity)).ne'
    (hVol.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))).ne'

instance circleProbability_fullSupport : Measure.IsOpenPosMeasure circleProbability where
  open_pos U hU hne:=(circleProbability_open_pos U hU hne).ne'

end R587
