module
public import Gap.Recovery.Section10.PhaseAnnulusGradientBorel
public import Gap.Recovery.Section10.ActualCommonM21CompactScores
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Moving Metric Selection
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000 in
theorem phase_annular_gradient_uniform {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {a l:ℝ}(ha:0<a):∃ K≥0,∀ {g:Amb n→ℝ}(hgi:Integrable g (weighted ρ))
    (hg₂:MemLp (fun y=>ρ y*g y) 2 (round n))(hgB:∀ᵐy∂weighted ρ,‖g y‖≤2)
    {u v:ℝ}(hu:a≤u)(huv:u≤v)(hv:v≤l){x:Amb n}(hx:‖x‖=Real.sqrt n),
    ‖gradS (fun y=>∫z in u..v,heatApply (kernel n) z (fun w=>ρ w*g w) y) x‖≤K:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let S:=sphere (0:Amb n) (Real.sqrt n)
  let J:=Icc a l ×ˢ (S×ˢ S)
  let G(q:ℝ×(Amb n×Amb n)):=roundGradKernel (kernel n q.1) (q.2.1,q.2.2)
  have hJ:IsCompact J:=isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hG:ContinuousOn G J:=by
    let q:=fun z:ℝ×(Amb n×Amb n)=>(z.2.1,z.1,z.2.2)
    have hq:Continuous q:=continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
    change ContinuousOn ((fun r:Amb n×(ℝ×Amb n)=>roundGradKernel (kernel n r.2.1) (r.1,r.2.2)) ∘ q) J
    exact (kernel_spatial_grad_smooth hn).continuousOn.comp hq.continuousOn (fun _ hz=>⟨mem_univ _,ha.trans_le hz.1.1,mem_univ _⟩)
  obtain ⟨D,hDb⟩:=hJ.exists_bound_of_continuousOn hG
  let D₀:=max D 0
  have hD:0≤D₀:=le_max_right _ _
  refine ⟨(2*D₀)*max l 0,by positivity,?_⟩
  intro g hgi hg₂ hgB u v hu huv hv x hx
  have hxS:x∈S:=mem_sphere_zero_iff_norm.mpr hx
  have he(w:ℝ)(hw:w∈Icc a l):‖gradS (heatApply (kernel n) w (fun y=>ρ y*g y)) x‖≤2*D₀:=by
    have heq:stressHeatApply τ g w=heatApply (kernel n) w (fun y=>ρ y*g y):=funext (stressHeatApply_eq_round_heatApply_weight hn pair g (ha.trans_le hw.1))
    rw [←heq,heat_grad_under_weight hn pair (ha.trans_le hw.1) hgi]
    refine (norm_integral_le_of_norm_le_const (C:=2*D₀) ?_).trans_eq (by simp)
    filter_upwards [pair.2.2.1.2.1,hgB] with y hy hyB
    rw [norm_smul]
    have hD':‖roundGradKernel (kernel n w) (x,y)‖≤D₀:=(hDb (w,x,y) ⟨hw,hxS,mem_sphere_zero_iff_norm.mpr hy⟩).trans (le_max_left _ _)
    exact mul_le_mul hyB hD' (norm_nonneg _) (by norm_num)
  rw [round_annular_heat_gradient_weak hn (ha.trans_le hu) huv hg₂]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*D₀) (fun w hw=>he w ?_)).trans ?_
  · rw [uIoc_of_le huv] at hw
    exact ⟨hu.trans hw.1.le,hw.2.trans hv⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,hu,hv,le_max_left l 0]) (mul_nonneg (by norm_num) hD)
end YauGap.Recovery
