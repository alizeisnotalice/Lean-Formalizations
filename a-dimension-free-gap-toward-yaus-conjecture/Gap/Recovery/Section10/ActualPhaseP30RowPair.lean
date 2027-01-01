module
public import Gap.Recovery.Section10.ActualPhaseP30LocalizedBorel
public import Gap.Recovery.ActualPhaseLocalizedYoung
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

theorem phaseWeakStress_pair_integrable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {d v:Amb n→Amb n}(hd:MemLp d 2 (weighted ρ))(hv:MemLp v 2 (weighted ρ)):
    Integrable (fun x=>⟪A x (d x),v x⟫_ℝ) (weighted ρ):=by
  let τ:=weighted ρ
  have hApply:Continuous (fun z:End n×Amb n=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have hA:AEStronglyMeasurable A τ:=pair.2.1.continuous.aestronglyMeasurable
  refine (hd.norm.integrable_mul hv.norm).mono'
    ((hApply.comp_aestronglyMeasurable (hA.prodMk hd.aestronglyMeasurable)).inner hv.aestronglyMeasurable) ?_
  filter_upwards [pair.2.2.1.2.2.2.1] with x hx
  have hU:=Smoothing.admissible_norm_le hx
  change |⟪A x (d x),v x⟫_ℝ|≤‖d x‖*‖v x‖
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (norm_nonneg (d x)))) (norm_nonneg _))

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
open ActualPhaseP18Data

def phaseRowPair {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h:ℝ)(i:ℕ)(t:ℝ):ℝ:=
  ∫x,⟪(I k).A x (u i t x),roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x⟫_ℝ ∂weighted (I k).ρ

theorem phaseRowPair_aemeasurable {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h:ℝ)(hh:0≤h)(i:ℕ)
    (hu:Measurable (Function.uncurry (u i))):
    AEMeasurable (phaseRowPair (P:=P) hφ hφB u h i) (logTime T):=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  obtain ⟨G,H,hG,hH,hGe,hHe⟩:=phaseScaledGraph_borel_jets (P:=P) hφ hφB h i
  let F(z:ℝ×Amb (I k).dim):ℝ:=⟪(I k).A z.2 (u i z.1 z.2),G z.1 z.2⟫_ℝ
  have ha:Continuous (fun z:End (I k).dim×Amb (I k).dim=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have hF:Measurable F:=(ha.measurable.comp (((I k).pair.2.1.continuous.measurable.comp measurable_snd).prodMk hu)).inner hG
  have hM:Measurable (fun t=>∫x,F (t,x)∂τ):=hF.stronglyMeasurable.integral_prod_right'.measurable
  refine hM.aemeasurable.congr ?_
  filter_upwards [logTime_ae_pos T] with t ht
  apply integral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (hGe t (mul_nonneg hh ht.le))] with x hx
  change ⟪(I k).A x (u i t x),G t x⟫_ℝ=_
  rw [hx]

theorem phaseRowPair_annulus {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(h h':ℝ)(i:ℕ)(t:ℝ)
    (hu:MemLp (u i t) 2 (round (I k).dim)):
    phaseRowPair (P:=P) hφ hφB u h i t-phaseRowPair (P:=P) hφ hφB u h' i t=
      ∫x,⟪(I k).A x (u i t x),roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t-
        phaseScaledGraph (P:=P) hφ hφB h' i t) x⟫_ℝ∂weighted (I k).ρ:=by
  let τ:=weighted (I k).ρ
  have hU:MemLp (u i t) 2 τ:=(hu.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  let v:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)
  let w:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h' i t)
  have hv:MemLp (v:Amb (I k).dim→Amb (I k).dim) 2 τ:=((Lp.memLp v).smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hw:MemLp (w:Amb (I k).dim→Amb (I k).dim) 2 τ:=((Lp.memLp w).smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  unfold phaseRowPair
  change (∫x,⟪(I k).A x (u i t x),v x⟫_ℝ∂τ)-(∫x,⟪(I k).A x (u i t x),w x⟫_ℝ∂τ)=_
  rw [←integral_sub (phaseWeakStress_pair_integrable (I k).pair hU hv) (phaseWeakStress_pair_integrable (I k).pair hU hw),map_sub]
  apply integral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (Lp.coeFn_sub v w)] with x hx
  change _=⟪(I k).A x (u i t x),(v-w) x⟫_ℝ
  rw [hx,Pi.sub_apply,inner_sub_right]
end YauGap.Recovery
