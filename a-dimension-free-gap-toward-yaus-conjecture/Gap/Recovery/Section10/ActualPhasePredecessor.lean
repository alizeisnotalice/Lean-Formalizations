module
public import Gap.Recovery.ActualRecoveryRetainedSelection
public import Gap.Endpoint.SelectedResponseBudgets
public import Gap.Endpoint.WeakCorrectedTensor

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
namespace RecoveryRetainedSelection

/-- The exact normalized global predecessor from the original selected
response chain, not an independently chosen obstacle predecessor. -/
def phasePredecessor (_P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) (i:ℕ):RoundDomain (I k).dim:=
  (amplitudeLevel i)⁻¹ • smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.y k) (r.smooth k).1

theorem phasePredecessor_charge (i:ℕ):
    ∀ᵐx∂round (I k).dim,r.s k*roundH2D (I k).dim (phasePredecessor P i) x=(I k).ρ x*P.list.f i x:=by
  let n:=(I k).dim
  let Y:=smoothRoundH2 (round n) (round_support n) (r.y k) (r.smooth k).1
  have hD:roundH2D n Y=ᵐ[round n] fun x=> -lapS (r.y k) x:=roundH2D_smooth_ae (r.smooth k).1
  have hc:∀ᵐx∂round n,r.s k*roundH2D n Y x=(I k).ρ x*r.a k x:=by
    filter_upwards [hD,round_support n] with x hx hs
    have h:=potential_charge_of_chain (I k).pair (fun y hy=>(r.chain k y hy).1) hs
    rw [hx]
    linarith only [h]
  have hDY:roundH2D n (phasePredecessor P i)=ᵐ[round n] fun x=>(amplitudeLevel i)⁻¹*roundH2D n Y x:=by
    unfold phasePredecessor
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [hDY,hc] with x hd hx
  rw [hd]
  change r.s k*((amplitudeLevel i)⁻¹*roundH2D n Y x)=(I k).ρ x*((amplitudeLevel i)⁻¹*r.a k x)
  calc
    _ = (amplitudeLevel i)⁻¹*(r.s k*roundH2D n Y x):=by ring
    _ = _ := by rw [hx];ring

theorem phasePredecessor_gradient (i:ℕ):
    roundH2Gradient (phasePredecessor P i)=ᵐ[round (I k).dim] fun x=>(amplitudeLevel i)⁻¹ • gradS (r.y k) x:=by
  unfold phasePredecessor
  rw [map_smul]
  have hG:roundH2Gradient (smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.y k) (r.smooth k).1)=ᵐ[round (I k).dim] gradS (r.y k):=
    (memLp_roundSupport (round_support (I k).dim) (contDiff_gradS (r.smooth k).1).continuous).coeFn_toLp
  exact (Lp.coeFn_smul _ _).trans (hG.mono fun x hx=>by rw [Pi.smul_apply,hx])

theorem phasePredecessor_corrected (i:ℕ):
    (fun x=>‖roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k) (phasePredecessor P i) x‖^2)=ᵐ[round (I k).dim]
      fun x=>((amplitudeLevel i)⁻¹)^2*hsSq (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x):=by
  let n:=(I k).dim
  let Y:=smoothRoundH2 (round n) (round_support n) (r.y k) (r.smooth k).1
  let Z:=roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k)
  have hD:roundH2D n Y=ᵐ[round n] fun x=> -lapS (r.y k) x:=roundH2D_smooth_ae (r.smooth k).1
  have hQ:∀ᵐx∂round n,r.s k*roundH2D n Y x=(I k).ρ x*r.a k x:=by
    filter_upwards [hD,round_support n] with x hx hs
    have h:=potential_charge_of_chain (I k).pair (fun y hy=>(r.chain k y hy).1) hs
    rw [hx]
    linarith only [h]
  have hZ:(fun x=>‖Z Y x‖^2)=ᵐ[round n] fun x=>hsSq (correctedTensor (I k).ρ (I k).A (r.s k) (r.y k) (r.a k) x):=by
    filter_upwards [roundGraphCorrectedTensor_ae (I k).pair.2.1.continuous (r.s k) Y,
      roundH2Hess_smooth_ae (r.smooth k).1,hQ] with x hx hess hY
    change ‖Z Y x‖^2=_
    rw [hx,hess,hY]
    rfl
  have hscale: Z (phasePredecessor P i)=ᵐ[round n] fun x=>(amplitudeLevel i)⁻¹ • Z Y x:=by
    change Z ((amplitudeLevel i)⁻¹ • Y)=ᵐ[round n] _
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [hscale,hZ] with x hs hz
  change ‖Z (phasePredecessor P i) x‖^2=_
  rw [hs,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hz]

end RecoveryRetainedSelection
end YauGap.Recovery
