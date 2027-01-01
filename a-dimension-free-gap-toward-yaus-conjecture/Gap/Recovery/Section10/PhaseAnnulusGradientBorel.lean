module
public import Gap.Recovery.Section10.ActualPhaseMovingNormalBorel
public import Gap.Recovery.Section10.PhaseTransportHeatSplit
public import Gap.Recovery.WeakPotentialHeatBand

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving
open scoped ENNReal ContDiff Topology InnerProductSpace

theorem phase_annular_gradient_borel {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A){g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g))
    (hGi:∀t,Integrable (g t) (weighted ρ))
    (hG₂:∀t,MemLp (fun y=>ρ y*g t y) 2 (round n))
    (a b:ℝ→ℝ)(ha:Measurable a)(hb:Measurable b):
    ∃ G:ℝ×Amb n→Amb n,Measurable G ∧
      ∀t,0<a t→a t≤b t→∀x,G (t,x)=gradS (fun y=>∫v in a t..b t,heatApply (kernel n) v (fun z=>ρ z*g t z) y) x:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  obtain ⟨Q,hQ,hQeq⟩:=phase_normal_kernel_gradient_borel hn
  let R: (ℝ×Amb n)×Amb n→Amb n:=fun z=>Q ((z.1.1,z.2),z.1.2)
  have hArg:Measurable (fun z:(ℝ×Amb n)×Amb n=>((z.1.1,z.2),z.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hR:Measurable R:=hQ.comp hArg
  let Z:ℝ×ℝ×Amb n→Amb n:=fun q=>∫y,g q.1 y • R (q.2,y)∂τ
  have hm:=phase_parameter_kernel_integral_measurable (μ:=τ) hg hR
  have hZ:Measurable Z:=by
    have hz:Measurable (fun q:ℝ×ℝ×Amb n=>-Z q):=hm
    have hZ':Measurable (fun q=>-(-Z q)):=hz.neg
    simpa only [neg_neg] using hZ'
  have hZe(t v:ℝ)(hv:0<v)(x:Amb n):Z (t,v,x)=gradS (heatApply (kernel n) v (fun y=>ρ y*g t y)) x:=by
    have he:stressHeatApply τ (g t) v=heatApply (kernel n) v (fun y=>ρ y*g t y):=funext
      (stressHeatApply_eq_round_heatApply_weight hn pair (g t) hv)
    rw [←he,heat_grad_under_weight hn pair hv (hGi t)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by
      change g t y • Q ((v,y),x)=g t y • roundGradKernel (kernel n v) (x,y)
      rw [hQeq v hv y x]
      have hSym:(fun z=>kernel n v z y)=kernel n v y:=funext (fun z=>kernel_symm v z y)
      unfold roundGradKernel
      rw [hSym]
  let F: (ℝ×Amb n)×ℝ→Amb n:=fun z=>Z (z.1.1,z.2,z.1.2)
  have hArg':Measurable (fun z:(ℝ×Amb n)×ℝ=>(z.1.1,z.2,z.1.2)):=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have hF:Measurable F:=hZ.comp hArg'
  let c:ℝ×Amb n→ℝ:=a∘Prod.fst
  let d:ℝ×Amb n→ℝ:=b∘Prod.fst
  refine ⟨fun z=>∫v in Ioc (c z) (d z),F (z,v),short_variable_interval_measurable F hF c d
    (ha.comp measurable_fst) (hb.comp measurable_fst),?_⟩
  intro t ht htb x
  rw [round_annular_heat_gradient_weak hn ht htb (hG₂ t),intervalIntegral.integral_of_le htb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact hZe t v (ht.trans hv.1) x
end YauGap.Recovery
