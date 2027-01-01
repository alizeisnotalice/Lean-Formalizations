module
public import Gap.Recovery.Section8.ActualM20GaussianTail
@[expose] public noncomputable section
namespace YauGap.Transport
open MeasureTheory Filter Set Geometry Selection Moving Recovery Endpoint Comparison Transfer Heat
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {S:CommonPhysicalSources hn p pair s ι}
def M20FarKernel (S:CommonPhysicalSources hn p pair s ι)(c C r L:ℝ)(x:Amb n)(q:ℝ×Amb n):ℝ≥0∞:=
  if L<distBand c C s S.scale q.1 x then summedKernel s c C r S.scale x q else 0

theorem M20FarKernel_measurable (B:Range S c C T)(r L:ℝ):Measurable (Function.uncurry (M20FarKernel S c C r L)):=by
  have hV:Measurable (fun q:Amb n×(ℝ×Amb n)=>S.scale q.2.1 q.1):=(S.scale_joint_measurable B.hs.le).comp (measurable_snd.fst.prodMk measurable_fst)
  have hD:Measurable (fun q:Amb n×(ℝ×Amb n)=>distBand c C s S.scale q.2.1 q.1):=by
    unfold distBand logBandDistance
    have h:=Real.measurable_log.comp hV
    exact measurable_const.max ((measurable_const.sub h).max (h.sub measurable_const))
  unfold Function.uncurry M20FarKernel
  exact (local_measurable s c C r (S.scale_joint_measurable B.hs.le)
      (measurable_fst.comp measurable_snd) measurable_fst (measurable_snd.comp measurable_snd)).ite
    (measurableSet_lt measurable_const hD) measurable_const

set_option maxHeartbeats 1800000 in
theorem M20_far_schur (B:Range S c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L):
    Schur.Bounds S.law ((logTime T).prod S.law) (M20FarKernel S c C r L)
      (ENNReal.ofReal (spatialMass C s r*Real.exp (-(Comparison.rate*L^2))*residence c C))
      (ENNReal.ofReal (columnMass C s r)):=by
  let _ : IsFiniteMeasure S.law:=law_finite S B.hs.le
  let F:=M20FarKernel S c C r L
  have hF:=M20FarKernel_measurable B r L
  have hDom(x:Amb n)(q:ℝ×Amb n):F x q≤summedKernel s c C r S.scale x q:=by
    unfold F M20FarKernel
    split <;> simp
  refine ⟨hF,?_,?_⟩
  · filter_upwards [law_support S] with x hx
    rw [lintegral_prod _ (measurable_at hF x).aemeasurable]
    let K:=spatialMass C s r*Real.exp (-(Comparison.rate*L^2))
    have hC:=B.hc.trans_le B.hcc
    have hK:0≤K:=by unfold K spatialMass massConstant;have hs:=B.hs;have hr₀:=hr.1;positivity
    have hB:(∫⁻t,∫⁻y,F x (t,y)∂S.law∂logTime T)≤
       ENNReal.ofReal K*(∫⁻t,ENNReal.ofReal (Real.exp (-(Comparison.rate*(distBand c C s S.scale t x)^2)))∂logTime T):=by
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [Comparison.ae_time T] with t ht
      by_cases hFar:L<distBand c C s S.scale t x
      · simp only [F,M20FarKernel,if_pos hFar,summedKernel]
        rw [local_row B.hs S c C r t hx]
        refine (M20_single_upper_strong S B.hs B.hc B.hcc ht.1 (B.time ht).1 (B.time ht).2 hr hx).trans ?_
        rw [←ENNReal.ofReal_mul hK]
        apply ENNReal.ofReal_le_ofReal
        unfold K
        rw [show spatialMass C s r * Real.exp (-(Comparison.rate*L^2))*Real.exp (-(Comparison.rate*(distBand c C s S.scale t x)^2))=spatialMass C s r*(Real.exp (-(Comparison.rate*L^2))*Real.exp (-(Comparison.rate*(distBand c C s S.scale t x)^2))) from mul_assoc _ _ _,←Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by unfold spatialMass massConstant;have hs:=B.hs;have hr₀:=hr.1;positivity)
        apply Real.exp_le_exp.mpr
        have hRate:0≤Comparison.rate:=by unfold Comparison.rate bandHeatExponent;positivity
        have hSq:L^2≤(distBand c C s S.scale t x)^2:=pow_le_pow_left₀ hL hFar.le 2
        nlinarith only [mul_le_mul_of_nonneg_left hSq hRate]
      · simp only [F,M20FarKernel,if_neg hFar,lintegral_zero]
        exact zero_le
    exact hB.trans ((mul_le_mul' le_rfl (common_residence S B.hs B.hc B.hcc B.hT B.hU hx)).trans_eq (ENNReal.ofReal_mul hK).symm)
  · filter_upwards [(summed_schur B hr).columns] with q hq
    exact (lintegral_mono fun x=>hDom x q).trans hq
end YauGap.Transport
