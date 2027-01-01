module
public import Gap.Recovery.Section10.PhaseWedgeJoint
public import Gap.Endpoint.TransferWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving

set_option maxHeartbeats 1000000 in
theorem phase_wedge_tensor_cost_measurable {n:ℕ}{X:Type*}[MeasurableSpace X]
    {x y:X→Amb n}{u:X→RoundBivector n}
    (hx:Measurable x)(hy:Measurable y)(hu:Measurable u):
    Measurable (fun z=>ENNReal.ofReal (‖bivector (sphereBivector n (x z) (y z)) (u z)‖^2)):=by
  let v:X→RoundBivector n:=fun z=>sphereBivector n (x z) (y z)
  let k:X→Amb n×Amb n:=fun z=>(x z,y z)
  have hk:Measurable k:=hx.prodMk hy
  have hV:Measurable v:=by
    change Measurable ((fun p:Amb n×Amb n=>sphereBivector n p.1 p.2) ∘ k)
    exact (sphereBivector_continuous continuous_fst continuous_snd : Continuous (fun p:Amb n×Amb n=>sphereBivector n p.1 p.2)).measurable.comp hk
  change Measurable (fun z=>ENNReal.ofReal (‖bivector (v z) (u z)‖^2))
  simp_rw [bivector_norm_sq_gram]
  exact (((hV.norm.pow_const 2).mul (hu.norm.pow_const 2)).sub ((hV.inner hu).pow_const 2)).ennreal_ofReal
end YauGap.Recovery
