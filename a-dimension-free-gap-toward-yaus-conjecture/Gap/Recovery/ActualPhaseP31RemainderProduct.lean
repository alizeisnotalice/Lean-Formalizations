module
public import Gap.Recovery.ActualPhaseP31RemainderTime
public import Gap.Recovery.ActualPhaseP31AccumulatedBounds
public import Gap.Recovery.ActualPhaseP31FiniteTensorProjection
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}
  (W:ActualP31CommonJet B f)

set_option maxHeartbeats 2300000 in
theorem actual_P31_remainder_product
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
    {H:ℝ→Amb n→End n}(hH:Measurable (Function.uncurry H))
    (hHe:∀t,H t=ᵐ[round n] roundH2Hess (actualP31CommonGraph W h t)):
    let F(z:Amb n×ℝ):=Geometry.tensorCoordinates
        (s • H z.2 z.1+normalChargeTensor ρ A (W.val z.2) z.1-P31rotatedNormal W h z.2 z.1)
    MemLp F 2 ((round n).prod (logTime T))∧
    (∀ᵐt∂logTime T,⇑(localSymProjection n (Z.tensor t))=ᵐ[round n]fun x=>F (x,t)):=by
  intro F
  let μ:=round n
  let ν:=logTime T
  let C:=tensorCoordinatesCLM n
  have hFm:Measurable F:=C.continuous.measurable.comp
    ((((hH.comp measurable_swap).const_smul s).add
      (((pair.1.continuous.measurable.comp measurable_fst).mul (W.measurable_val.comp measurable_swap)).smul
        ((continuous_complement pair.2.1.continuous).measurable.comp measurable_fst))).sub
      ((actual_P31_rotated_fields_measurable W h).1.comp measurable_swap))
  have hRep:∀ᵐt∂ν,⇑(localSymProjection n (Z.tensor t))=ᵐ[μ]fun x=>F (x,t):=by
    filter_upwards [ae_time T] with t ht
    filter_upwards [actual_P31_remainder_projection_at W hh hT Z ht,hHe t] with x hx hy
    change localSymProjection n (Z.tensor t) x=Geometry.tensorCoordinates
      (s • H t x+normalChargeTensor ρ A (W.val t) x-P31rotatedNormal W h t x)
    rw [hy]
    exact hx
  have hSlice:∀ᵐt∂ν,MemLp (fun x=>F (x,t)) 2 μ∧
      (∫x,‖F (x,t)‖^2∂μ)≤‖Z.tensor t‖^2:=by
    filter_upwards [hRep] with t ht
    have hL:= (Lp.memLp (localSymProjection n (Z.tensor t))).ae_eq ht
    refine ⟨hL,?_⟩
    have he:(∫x,‖F (x,t)‖^2∂μ)=‖localSymProjection n (Z.tensor t)‖^2:=by
      rw [hilbert_Lp_normSq]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (localSymProjection_norm _) 2
  refine ⟨(memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).mpr ?_,hRep⟩
  apply (integrable_prod_iff' (hFm.aestronglyMeasurable.norm.pow 2)).mpr
  refine ⟨hSlice.mono fun t ht=>ht.1.integrable_norm_pow (p:=2) (by norm_num),?_⟩
  apply Z.integrable.mono' (hFm.norm.pow_const (2:ℕ) |>.norm |>.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
  filter_upwards [hSlice] with t ht
  change ‖∫x,‖‖F (x,t)‖^2‖∂μ‖≤‖Z.tensor t‖^2
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>sq_nonneg _)]
  exact ht.2
end YauGap.Recovery
