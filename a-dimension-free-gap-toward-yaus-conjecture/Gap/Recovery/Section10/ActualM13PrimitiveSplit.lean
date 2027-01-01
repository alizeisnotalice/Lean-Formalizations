module
public import Gap.Angular.CommonShortIntrinsicPrimitive
public import Gap.Angular.CommonOmittedShortBand
public import Gap.Moving.PrimitiveGradientIntegrable
public import Gap.Moving.MovingScoreBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- Bochner gradient splitting of the actual positive stress heat
primitive; no unsupported exchange with the singular zero-time limit. -/
theorem positive_stress_primitive_gradient_add {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    {f g:Amb n→ℝ}(hf:MemLp f 2 (weighted ρ))(hg:MemLp g 2 (weighted ρ))
    {B C:ℝ}(hB:0≤B)(hC:0≤C)
    (hf₀:0≤ᵐ[weighted ρ] f)(hg₀:0≤ᵐ[weighted ρ] g)
    (hfB:∀ᵐx∂weighted ρ,f x≤B)(hgC:∀ᵐx∂weighted ρ,g x≤C)
    {t l:ℝ}(ht:0<t)(hl:0<l){x:Amb n}(hx:‖x‖=Real.sqrt n):
    stressHeatPrimitiveGradient (weighted ρ) (f+g) t l x=
      stressHeatPrimitiveGradient (weighted ρ) f t l x+stressHeatPrimitiveGradient (weighted ρ) g t l x:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hfi:=hf.integrable (by norm_num)
  have hgi:=hg.integrable (by norm_num)
  have hF:=stressHeatPrimitive_gradient_integrable hn p pair hfi hf hB hf₀ hfB ht hl hx
  have hG:=stressHeatPrimitive_gradient_integrable hn p pair hgi hg hC hg₀ hgC ht hl hx
  unfold stressHeatPrimitiveGradient
  rw [←integral_add hF hG]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 l) measurableSet_Ioo] with a ha
  have he:stressHeatApply τ (f+g) a=stressHeatApply τ f a+stressHeatApply τ g a:=by
    funext y
    exact stressHeatApply_add hn ha.1 pair.2.2.1.2.1 hfi hgi
  rw [he,gradS_add (stressHeatApply_smooth hn pair ha.1 hfi) (stressHeatApply_smooth hn pair ha.1 hgi),
    Pi.add_apply,smul_add]

/-- The original common retained primitive plus the original omitted
high primitive equal the full actual primitive. -/
theorem common_retained_omitted_primitive_gradient {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s:ℝ}{ι:Type*}
    (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s){t l:ℝ}(ht:0<t)(htU:2*t≤Q.U)(hl:0<l)
    {x:Amb n}(hx:‖x‖=Real.sqrt n):
    stressHeatPrimitiveGradient (weighted ρ) Q.weight t l x=
      stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q Q.weight t) t l x+
        stressHeatPrimitiveGradient (weighted ρ) (commonOmittedWeight Q t) t l x:=by
  let F:=commonRetainedWeight Q Q.weight t
  let G:=commonOmittedWeight Q t
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let M:=∑i∈Q.indices,Q.c i*(Q.component i).M^4
  have hM:0≤M:=Finset.sum_nonneg fun i hi=>mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _)
  obtain ⟨hW₀,hWm,hWB⟩:=Q.weight_bounded hs.le
  have hχ(x:Amb n):sharpHighMovingCutoff s t (Q.scale t) x∈Icc (0:ℝ) 1:=sharpHighScalarCutoff_mem_Icc _ _
  have hF₀(x:Amb n):0≤F x∧F x≤Q.weight x:=by
    change 0≤(1-sharpHighMovingCutoff s t (Q.scale t) x)*Q.weight x∧_≤Q.weight x
    exact ⟨mul_nonneg (sub_nonneg.mpr (hχ x).2) (hW₀ x),mul_le_of_le_one_left (hW₀ x) (sub_le_self _ (hχ x).1)⟩
  have hG₀:∀x,0≤G x∧G x≤Q.weight x:=(common_omitted_jet Q hs ht htU).2.1
  have hG:MemLp G 2 τ:=((common_omitted_jet Q hs ht htU).1.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have he:(F+G)=Q.weight:=by
    funext x
    change (1-sharpHighMovingCutoff s t (Q.scale t) x)*Q.weight x+
      Q.weight x*sharpHighMovingCutoff s t (Q.scale t) x=Q.weight x
    ring
  have hW:MemLp Q.weight 2 τ:=((actual_common_weight_HOne Q hs.le).1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have hF:MemLp F 2 τ:=by
    have eq:F=Q.weight-G:=by
      funext x
      have h:=congrFun he x
      change F x+G x=Q.weight x at h
      change F x=Q.weight x-G x
      linarith
    rw [eq]
    exact hW.sub hG
  have H:=positive_stress_primitive_gradient_add hn p pair hF hG hM hM
    (Eventually.of_forall fun x=>(hF₀ x).1) (Eventually.of_forall fun x=>(hG₀ x).1)
    (hWB.mono fun x hx=>(hF₀ x).2.trans hx) (hWB.mono fun x hx=>(hG₀ x).2.trans hx) ht hl hx
  rw [he] at H
  exact H

end YauGap.Recovery
