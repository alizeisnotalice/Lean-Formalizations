module
public import Gap.Recovery.ActualPhaseP31AnnulusWedge
public import Gap.Recovery.Section10.ActualCommonM21PointAngle
public import Gap.Core.Transfer.PositiveJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
set_option maxHeartbeats 1200000 in
theorem phase_wedge_quad_joint_continuous (pair:SmoothPair ρ A):
    Continuous (fun q:Amb n×RoundBivector n=>roundBivectorStressQuad n A q.1 q.2):=by
  unfold roundBivectorStressQuad
  have hLine:Continuous (fun q:Amb n×RoundBivector n=>lineTensor q.2):=((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp continuous_snd).clm_apply continuous_snd
  have hr:Continuous (fun q:Amb n×RoundBivector n=>(Real.sqrt (n:ℝ))⁻¹ • q.1):=(continuous_const (y:=(Real.sqrt (n:ℝ))⁻¹)).smul continuous_fst
  have hB:Continuous (fun q:Amb n×RoundBivector n=>bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • q.1) (complement A q.1)):=continuous_bivectorTensor (Heat.basis n) hr ((continuous_complement pair.2.1.continuous).comp continuous_fst)
  exact (continuous_snd.norm.pow 2).sub (hLine.inner hB)

set_option maxHeartbeats 3200000 in
theorem phase_wedge_density_joint (pair:SmoothPair ρ A){ψ:ℝ→Amb n→ℝ}{Y:ℝ→Amb n→Amb n}
    (hψ:Measurable (Function.uncurry ψ))(hY:Measurable (Function.uncurry Y)):
    Measurable (fun q:(ℝ×ℝ)×Amb n=>wedgeDensity n (q.1.1*q.1.2) ρ A (ψ q.1.2) q.2 (Y q.1.2 q.2)):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let D:=fun q:((ℝ×ℝ)×Amb n)×Amb n=>kernel n (q.1.1.1*q.1.1.2) q.1.2 q.2*ψ q.1.1.2 q.2*
    roundBivectorStressQuad n A q.2 (sphereBivector n q.1.2 (Y q.1.1.2 q.1.2))
  let karg(q:((ℝ×ℝ)×Amb n)×Amb n):ℝ×(Amb n×Amb n):=(q.1.1.1*q.1.1.2,q.1.2,q.2)
  have hkarg:Measurable karg:=(measurable_fst.fst.fst.mul measurable_fst.fst.snd).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hK:Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>kernel n (q.1.1.1*q.1.1.2) q.1.2 q.2):=(measurable_round_kernel n).comp hkarg
  have hP:Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>ψ q.1.1.2 q.2):=hψ.comp (measurable_fst.fst.snd.prodMk measurable_snd)
  have hY':Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>Y q.1.1.2 q.1.2):=hY.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)
  let argZ(q:((ℝ×ℝ)×Amb n)×Amb n):Amb n×Amb n:=(q.1.2,Y q.1.1.2 q.1.2)
  have hArgZ:Measurable argZ:=measurable_fst.snd.prodMk hY'
  have hZ:Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>sphereBivector n q.1.2 (Y q.1.1.2 q.1.2)):=by
    change Measurable ((fun q:Amb n×Amb n=>sphereBivector n q.1 q.2) ∘ argZ)
    exact (sphereBivector_continuous continuous_fst continuous_snd : Continuous (fun q:Amb n×Amb n=>sphereBivector n q.1 q.2)).measurable.comp hArgZ
  let arg(q:((ℝ×ℝ)×Amb n)×Amb n):Amb n×RoundBivector n:=(q.2,sphereBivector n q.1.2 (Y q.1.1.2 q.1.2))
  have harg:Measurable arg:=measurable_snd.prodMk hZ
  have hQ:Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>roundBivectorStressQuad n A q.2 (sphereBivector n q.1.2 (Y q.1.1.2 q.1.2))):=
    by change Measurable ((fun q:Amb n×RoundBivector n=>roundBivectorStressQuad n A q.1 q.2) ∘ arg);exact (phase_wedge_quad_joint_continuous pair).measurable.comp harg
  have hD:Measurable D:=(hK.mul hP).mul hQ
  change Measurable (fun q:(ℝ×ℝ)×Amb n=>∫y,D (q,y)∂τ)
  exact hD.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 2600000 in
theorem phase_wedge_density_monotone (hn:0<n)(pair:SmoothPair ρ A){u v:Amb n→ℝ}(hu:Measurable u)(hv:Measurable v)
    {M:ℝ}(hM:0≤M)(hB:∀ᵐy∂weighted ρ,|u y|≤M∧|v y|≤M)(hUV:u≤ᵐ[weighted ρ]v)
    {l:ℝ}(hl:0<l){x:Amb n}(hx:‖x‖=Real.sqrt n)(a:Amb n):
    wedgeDensity n l ρ A u x a≤wedgeDensity n l ρ A v x a:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let Q y:=roundBivectorStressQuad n A y (sphereBivector n x a)
  let qarg(y:Amb n):Amb n×RoundBivector n:=(y,sphereBivector n x a)
  have hqarg:Continuous qarg:=continuous_id.prodMk continuous_const
  have hQ:Continuous Q:=by
    change Continuous ((fun q:Amb n×RoundBivector n=>roundBivectorStressQuad n A q.1 q.2) ∘ qarg)
    exact (phase_wedge_quad_joint_continuous pair).comp hqarg
  have hk:Continuous (kernel n l x):=(kernel_slice hn hl x).continuous
  obtain ⟨C,hC⟩:=(isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn (hk.mul hQ).continuousOn
  have hI (g:Amb n→ℝ)(hgm:Measurable g)(hgB:∀ᵐ y∂τ,|g y|≤M):Integrable (fun y=>kernel n l x y*g y*Q y) τ:=by
    apply Integrable.of_bound ((hk.measurable.mul hgm).mul hQ.measurable).aestronglyMeasurable (C*M)
    filter_upwards [pair.2.2.1.2.1,hgB] with y hy hg
    have hC':‖kernel n l x y*Q y‖≤C:=hC y (mem_sphere_zero_iff_norm.mpr hy)
    change ‖kernel n l x y*g y*Q y‖≤C*M
    rw [show kernel n l x y*g y*Q y=(kernel n l x y*Q y)*g y by ring,norm_mul,Real.norm_eq_abs (g y)]
    exact mul_le_mul hC' hg (abs_nonneg _) ((norm_nonneg _).trans hC')
  unfold wedgeDensity
  apply integral_mono_ae (hI u hu (hB.mono fun _ h=>h.1)) (hI v hv (hB.mono fun _ h=>h.2))
  filter_upwards [pair.2.2.1.2.1,hUV] with y hy huv
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv (kernel_positive hn hl hx hy).le) (roundBivectorStressQuad_nonneg_le_norm hn pair hy _).1
end YauGap.Recovery
