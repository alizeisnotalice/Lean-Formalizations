module
public import Gap.Recovery.WeakPrimitiveAnnularJet
public import Gap.Recovery.AnnulusChargeLinearity
public import Gap.Recovery.Section10.ActualPhaseP29Scaled
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 2100000

/-- The very same scaled annular heat primitive as M40, realized as
a linear map on the genuine closed round graph. -/
def phaseAnnularGraphMap {n:ℕ}(hn:0<n){l:ℝ}(hl:0<l)(s:ℝ):RoundL2 n→L[ℝ]RoundDomain n:=
  s⁻¹ • (roundPrimitiveGraphMap hn hl.le-roundPrimitiveGraphMap hn (half_pos hl).le)

theorem phaseAnnularGraph_gradient {n:ℕ}(hn:0<n){l:ℝ}(hl:0<l){s:ℝ}
    {ρ g:Amb n→ℝ}(hg:MemLp (ρ*g) 2 (round n)):
    roundH2Gradient (phaseAnnularGraphMap hn hl s (hg.toLp (ρ*g)))=ᵐ[round n]
      gradS (scaledChargeAnnulus n l s ρ g):=by
  let U:=roundPrimitiveGraphMap hn hl.le (hg.toLp (ρ*g))-
    roundPrimitiveGraphMap hn (half_pos hl).le (hg.toLp (ρ*g))
  have hU:roundH2Gradient U=ᵐ[round n] gradS (fun y=>∫t in l/2..l,heatApply (kernel n) t (ρ*g) y):=
    roundPrimitiveGraphMap_gradient_difference hn (half_pos hl) (by linarith only [hl]) hg
  have hEq:scaledChargeAnnulus n l s ρ g=s⁻¹ • (fun y=>∫t in l/2..l,heatApply (kernel n) t (ρ*g) y):=by
    funext x
    simp only [scaledChargeAnnulus,chargeAnnulusPrimitive,weightedAnnulusHeat,one_mul,Pi.smul_apply,smul_eq_mul]
  have hJ:ContDiff ℝ ∞ (fun y=>∫t in l/2..l,heatApply (kernel n) t (ρ*g) y):=
    by
      have h:chargeAnnulusPrimitive n l ρ g=(fun y=>∫t in l/2..l,heatApply (kernel n) t (ρ*g) y):=by
        funext x
        simp only [chargeAnnulusPrimitive,weightedAnnulusHeat,one_mul]
      rw [←h]
      exact (chargeAnnulus_smooth_integrable hn hl (hg.integrable (by norm_num))).1
  rw [hEq,gradS_smul _ hJ]
  change roundH2Gradient (s⁻¹ • U)=ᵐ[round n] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (s⁻¹) (roundH2Gradient U),hU] with x hx hy
  rw [hx,Pi.smul_apply,Pi.smul_apply,hy]

theorem phaseAnnularGraph_sum {n:ℕ}(hn:0<n){l:ℝ}(hl:0<l)(s:ℝ)
    {ρ u v w:Amb n→ℝ}(hu:MemLp (ρ*u) 2 (round n))(hv:MemLp (ρ*v) 2 (round n))(hw:MemLp (ρ*w) 2 (round n))
    (he:u=ᵐ[round n] v+w):
    phaseAnnularGraphMap hn hl s (hu.toLp (ρ*u))=
      phaseAnnularGraphMap hn hl s (hv.toLp (ρ*v))+phaseAnnularGraphMap hn hl s (hw.toLp (ρ*w)):=by
  rw [←map_add]
  congr 1
  apply Lp.ext
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp,hw.coeFn_toLp,Lp.coeFn_add (hv.toLp (ρ*v)) (hw.toLp (ρ*w)),he] with x hux hvx hwx hx hEx
  rw [hux,hx,Pi.add_apply,hvx,hwx]
  change ρ x*u x=ρ x*v x+ρ x*w x
  rw [hEx,Pi.add_apply,mul_add]
end YauGap.Recovery
