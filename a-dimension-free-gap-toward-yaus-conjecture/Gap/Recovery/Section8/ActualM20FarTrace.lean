module
public import Gap.Recovery.Section8.ActualM20FarSchur
public import Gap.Core.Transport.Representative
@[expose] public noncomputable section
namespace YauGap.Transport
open MeasureTheory Filter Set Geometry Selection Moving Recovery Endpoint Comparison Transfer Heat
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {S:CommonPhysicalSources hn p pair s ι}
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
def M20FarValue (S:CommonPhysicalSources hn p pair s ι)(c C T r L:ℝ)(Y:ℝ→Amb n→E)(x:Amb n):E:=
  s⁻¹ • ∫t,(if L<distBand c C s S.scale t x then integrateHeat (r*t) (weighted ρ) (Y t) x else 0)∂logTime T

set_option maxHeartbeats 2000000 in
theorem M20_far_trace (B:Range S c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    {Y:ℝ→Amb n→E}(hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hb:centralSource S c C T Y)(hi:sourceCost S T Y≠⊤):
    (∫⁻x,‖M20FarValue S c C T r L Y x‖ₑ^2∂S.law)≤
      ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*gainExponent))*sourceCost S T Y:=by
  let _ : IsFiniteMeasure S.law:=law_finite S B.hs.le
  let μ:=logTime T
  obtain ⟨v,hv,hRep,hCost⟩:=ratio_exists S B.hs hY hb hi
  let F:=M20FarKernel S c C r L
  let K:=Real.exp (-(Comparison.rate*L^2))*residence c C
  have hK:0≤K:=mul_nonneg (Real.exp_nonneg _) (residence_nonneg B.hc B.hcc)
  have hBounds:Schur.Bounds S.law (μ.prod S.law) F (ENNReal.ofReal (spatialMass C s r*K)) (ENNReal.ofReal (columnMass C s r)):=by
    have h:=M20_far_schur B hr hL
    simpa only [F,K,mul_assoc] using h
  have hvFin: (∫⁻q,‖v q‖ₑ^2∂μ.prod S.law)≠⊤:=hCost.trans_ne hi
  have hRep':∀ᵐx∂S.law, M20FarValue S c C T r L Y x=s⁻¹ • Schur.transform (μ.prod S.law) F v x:=by
    filter_upwards [actual_ae B hr hv hvFin hRep,hBounds.product_integral ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hvFin] with x hx hProd
    have he:∀ᵐt∂μ,(if L<distBand c C s S.scale t x then integrateHeat (r*t) (weighted ρ) (Y t) x else 0)=
      ∫y,(F x (t,y)).toReal • v (t,y)∂S.law:=by
      filter_upwards [hx] with t ht
      by_cases hFar:L<distBand c C s S.scale t x
      · rw [if_pos hFar,ht]
        unfold Schur.transform F M20FarKernel
        simp only [if_pos hFar,summedKernel]
      · rw [if_neg hFar]
        unfold F M20FarKernel
        simp [if_neg hFar]
    unfold M20FarValue
    rw [integral_congr_ae he,hProd.2]
  rw [←hCost]
  refine le_trans ?_ (normalize_bound (B.hc.trans_le B.hcc) B.hs hr.1 hK (hBounds.square hv))
  apply lintegral_mono_ae
  filter_upwards [hRep'] with x hx
  rw [hx]
end YauGap.Transport
