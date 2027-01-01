module
public import Gap.Recovery.Section10.ActualPhaseP31FiniteWedgeSplit
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct
set_option maxHeartbeats 1800000 in
theorem M23_split_stress (hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {x H:Amb n}(hx:‖x‖=Real.sqrt n)(hTan:⟪H,x⟫_ℝ=0)
    {P Q S:RoundBivector n}(he:sphereBivector n x H=P-Q+S):
    ⟪A x H,H⟫_ℝ≤4*(‖P‖^2+‖Q‖^2)+2*roundBivectorStressQuad n A x S:=by
  have hEq:=roundBivectorStressQuad_at_tangent hn pair hx hTan
  rw [he] at hEq
  have hB:=roundBivectorStressQuad_split hn pair hx (P-Q) S
  have hD:‖P-Q‖^2≤2*(‖P‖^2+‖Q‖^2):=by
    have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le P Q) 2
    nlinarith only [h,sq_nonneg (‖P‖-‖Q‖)]
  linarith only [hEq,hB,hD]

set_option maxHeartbeats 1800000 in
theorem M23_split_wedge (hn:0<n){x H Y:Amb n}(hx:‖x‖=Real.sqrt n)(hTan:⟪H,x⟫_ℝ=0)(hY:⟪Y,x⟫_ℝ=0)
    {P Q S:RoundBivector n}(he:sphereBivector n x H=P-Q+S):
    ‖bivector Y H‖^2≤4*(‖Y‖^2*‖P‖^2+‖Y‖^2*‖Q‖^2)+2*‖bivector (sphereBivector n x Y) S‖^2:=by
  let a:=sphereBivector n x Y
  rw [←sphereBivector_wedge_norm_sq hn hx hY hTan,he,bivector_add_second]
  have hP:‖bivector a (P-Q)‖^2≤‖Y‖^2*‖P-Q‖^2:=by
    rw [bivector_norm_sq_gram,show ‖a‖^2=‖Y‖^2 from sphereBivector_norm_sq_tangent hn hx hY]
    exact sub_le_self _ (sq_nonneg _)
  have hQ:‖P-Q‖^2≤2*(‖P‖^2+‖Q‖^2):=by
    have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le P Q) 2
    nlinarith only [h,sq_nonneg (‖P‖-‖Q‖)]
  have hQ':=mul_le_mul_of_nonneg_left hQ (sq_nonneg ‖Y‖)
  have hh:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (bivector a (P-Q)) (bivector a S)) 2
  change ‖bivector a (P-Q)+bivector a S‖^2≤_
  nlinarith only [hh,hP,hQ',sq_nonneg (‖bivector a (P-Q)‖-‖bivector a S‖)]
end YauGap.Recovery
