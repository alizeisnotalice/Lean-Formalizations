module

public import Gap.Recovery.Section10.ActualRetainedPhaseVolume
public import Gap.Endpoint.PhasePrimitiveGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- The actual round heat equation for measurable L² source, without a false
continuity hypothesis on the physical retained activation. -/
theorem actual_weak_phase_load_heat_ae {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(h:SmoothPair ρ A)
    {t:ℝ}(ht:0<t){g:Amb n→ℝ}(hg:MemLp (ρ*g) 2 (round n)):
    roundHeatL2At hn t (hg.toLp (ρ*g))=ᵐ[round n]
      fun x=>∫ y,kernel n t x y*g y∂weighted ρ:=by
  let L:=hg.toLp (ρ*g)
  have hL:L=ᵐ[round n] ρ*g:=hg.coeFn_toLp
  have hP:roundHeatL2At hn t L=roundHeatL2 (actual_heat_kernel hn) ht L:=by
    simp [roundHeatL2At,roundHeatOperator,ht]
  rw [hP]
  apply (roundHeatL2_ae (actual_heat_kernel hn) ht L).trans
  apply Eventually.of_forall
  intro x
  change heatApply (kernel n) t L x=∫ y,kernel n t x y*g y∂weighted ρ
  rw [heatApply_congr_ae_of_ne_zero (kernel n) ht.ne' hL,heatApply,ite_eq_right ht.ne',
    weighted_integral_eq_mul h]
  apply integral_congr_ae
  exact Eventually.of_forall fun _=>by simp only [Pi.mul_apply];ring

/-- Any literal physical phase graph produced by the actual retained
volume theorem has exactly the displaced source of P32. -/
theorem actual_weak_phase_primitive_equation {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(H:SmoothPair ρ A)
    {t s:ℝ}(ht:0<t)(hs:0<s){g:Amb n→ℝ}(hg:MemLp (ρ*g) 2 (round n))
    (Q:RoundDomain n)
    (hQ:roundH2D n Q=s⁻¹ • (hg.toLp (ρ*g)-roundHeatL2At hn t (hg.toLp (ρ*g)))):
    (fun x=>s*roundH2D n Q x)=ᵐ[round n]
      fun x=>ρ x*g x-∫ y,kernel n t x y*g y∂weighted ρ:=by
  let L:=hg.toLp (ρ*g)
  have hDiv:s • roundH2D n Q=L-roundHeatL2At hn t L:=by
    rw [hQ,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  filter_upwards [Lp.coeFn_smul s (roundH2D n Q),Lp.coeFn_sub L (roundHeatL2At hn t L),
    hg.coeFn_toLp,actual_weak_phase_load_heat_ae hn H ht hg] with x hsmul hsub hLoad hHeat
  change (s • roundH2D n Q) x = s*roundH2D n Q x at hsmul
  change L x=(ρ*g) x at hLoad
  change roundHeatL2At hn t L x=∫ y,kernel n t x y*g y∂weighted ρ at hHeat
  rw [←hsmul,hDiv,hsub,Pi.sub_apply,hLoad,hHeat]
  rfl

end YauGap.Recovery
