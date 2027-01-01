module

public import Gap.Recovery.Section10.PhaseWedgeJoint
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusScore
public import Gap.Moving.MovingKernelContinuity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval

theorem phase_wedge_density_integrable_time {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(H:SmoothPair ρ A){x:Amb n}
    {e:Amb n}{a b:ℝ}(ha:0<a)(hab:a≤b)
    {W:Amb n→ℝ}(hW:MemLp W 2 (weighted ρ)):
    IntervalIntegrable (fun l=>wedgeDensity n l ρ A W x e) volume a b:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=H.2.2.1.1
  let S:=sphere (0:Amb n) (Real.sqrt n)
  have hS:∀ᵐy∂τ,y∈S:=H.2.2.1.2.1.mono fun y hy=>mem_sphere_zero_iff_norm.mpr hy
  let W₂:=hW.toLp W
  let K:ℝ×Amb n→ℝ:=fun p=>series n 0 0 (max a p.1) (coord x p.2)
  have hK:Continuous K:=eval_series_continuous hn 0 ha continuous_fst ((coord_smooth x).continuous.comp continuous_snd)
  have hK' : ContinuousOn (Function.uncurry (fun l y=>kernel n l x y*roundBivectorStressQuad n A y (sphereBivector n x e)))
      (Icc a b ×ˢ S):=by
    apply (hK.mul (((phase_wedge_quad_joint_continuous H).comp (continuous_id.prodMk (continuous_const (y:=sphereBivector n x e)))).comp continuous_snd)).continuousOn.congr
    intro p hp
    change _=series n 0 0 (max a p.1) (coord x p.2)*roundBivectorStressQuad n A p.2 (sphereBivector n x e)
    rw [max_eq_right hp.1.1]
    rfl
  have hC:=continuousOn_moving_kernel_pairing (isCompact_sphere _ _) hS
    (isClosed_Icc (a:=a) (b:=b)) hK' (g:=fun _=>W₂) continuousOn_const
  unfold wedgeDensity
  apply (hC.congr ?_).intervalIntegrable_of_Icc hab
  intro l hl
  apply integral_congr_ae
  filter_upwards [hW.coeFn_toLp] with y hy
  change kernel n l x y*W y*roundBivectorStressQuad n A y (sphereBivector n x e)=
      W₂ y • (kernel n l x y*roundBivectorStressQuad n A y (sphereBivector n x e))
  rw [show W₂ y=W y from hy,smul_eq_mul]
  ring

end YauGap.Recovery
