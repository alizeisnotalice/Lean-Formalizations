module
public import Gap.Angular.CommonShortNormalBinBorel
public import Gap.Recovery.Section10.PhaseNormalKernelTensor

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace TensorProduct
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct YauGap.Moving

theorem phase_parameter_kernel_integral_measurable
    {X Y Z E:Type*}[MeasurableSpace X][MeasurableSpace Y][MeasurableSpace Z]
    [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
    {μ:Measure Y}[SFinite μ]{g:X×Y→ℝ}(hg:Measurable g){W:Z×Y→E}(hW:Measurable W):
    Measurable (fun z:X×Z=>-(∫y,g (z.1,y) • W (z.2,y)∂μ)):=by
  let a:(X×Z)×Y→X×Y:=fun z=>(z.1.1,z.2)
  let q:(X×Z)×Y→Z×Y:=fun z=>(z.1.2,z.2)
  have ha:Measurable a:=measurable_fst.fst.prodMk measurable_snd
  have hq:Measurable q:=measurable_fst.snd.prodMk measurable_snd
  have hp:Measurable (fun z:(X×Z)×Y=>(g ∘ a) z • (W ∘ q) z):=(hg.comp ha).smul (hW.comp hq)
  exact hp.stronglyMeasurable.integral_prod_right'.measurable.neg

set_option maxHeartbeats 400000 in
theorem moving_phase_normal_score_borel {X:Type*}[MeasurableSpace X]{n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {g:X→Amb n→ℝ}(hg:Measurable (Function.uncurry g)):
    ∃N:X×ℝ×Amb n→Amb n ⊗[ℝ] Amb n,Measurable N∧
      ∀ t l,0<l→∀ x,N (t,l,x)=normalScoreVector n (weighted ρ) A (g t) l x:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  obtain ⟨W,hW,hWe⟩:=Moving.phase_normal_score_kernel_borel' hn pair.2.1.continuous
  let N:X×ℝ×Amb n→Amb n ⊗[ℝ] Amb n:=fun z=>-(∫y,g z.1 y • W (z.2,y)∂τ)
  have hN:Measurable N:=phase_parameter_kernel_integral_measurable (μ:=τ) hg hW
  refine ⟨N,hN,?_⟩
  intro t l hl x
  unfold N normalScoreVector
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change g t y • W ((l,x),y)=_
  rw [hWe l hl x y]

set_option maxHeartbeats 1800000 in
theorem moving_phase_annulus_normal_borel {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g)){b:ℝ}(hb:0<b):
    ∃ N:ℝ×Amb n→Amb n ⊗[ℝ] Amb n,Measurable N∧
      ∀t>0,∀x,N (t,x)=∫ℓ in b*t/2..b*t,normalScoreVector n (weighted ρ) A (g t) ℓ x:=by
  obtain ⟨N,hN,hNe⟩:=moving_phase_normal_score_borel hn pair hg
  let F:=fun z:(ℝ×Amb n)×ℝ=>N (z.1.1,z.2,z.1.2)
  have hF:Measurable F:=hN.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  let a:=fun z:ℝ×Amb n=>b*z.1/2
  let l:=fun z:ℝ×Amb n=>b*z.1
  have ha:Measurable a:=(measurable_const.mul measurable_fst).div_const _
  have hl:Measurable l:=measurable_const.mul measurable_fst
  refine ⟨fun z=>∫v in Ioc (a z) (l z),F (z,v),short_variable_interval_measurable F hF a l ha hl,?_⟩
  intro t ht x
  change (∫v in Ioc (b*t/2) (b*t),N (t,v,x))=_
  rw [intervalIntegral.integral_of_le (by linarith only [mul_pos hb ht])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact hNe t v ((half_pos (mul_pos hb ht)).trans hv.1) x

end YauGap.Recovery
