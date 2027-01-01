module
public import Gap.Recovery.Section10.ActualCommonM21GradientLimit
public import Gap.Recovery.Section10.PhaseAnnulusGradientBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 1500000 in
theorem actual_common_M21_finite_cost_measurable {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A){g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g))
    (hGi:∀t,Integrable (g t) (weighted ρ))
    (hG₂:∀t,MemLp (fun y=>ρ y*g t y) 2 (round n))
    {W:Amb n→ℝ}(hW:Measurable W){h:ℝ}(hh:0<h)(m:ℕ):
    ∃ G:ℝ→ℝ≥0∞,Measurable G∧∀ t>0,G t=∫⁻x,ENNReal.ofReal
      (W x*⟪A x (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
        heatApply (kernel n) v (fun z=>ρ z*g t z) y) x),
        gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
        heatApply (kernel n) v (fun z=>ρ z*g t z) y) x⟫_ℝ)∂weighted ρ:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let a:=fun t:ℝ=>shortDyadicFraction h m*t
  let b:=fun t:ℝ=>h*t
  obtain ⟨D,hD,hDe⟩:=phase_annular_gradient_borel hn pair hg hGi hG₂ a b
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  let E:=fun z:ℝ×Amb n=>A z.2 (D z)
  have hArg:Measurable (fun z:ℝ×Amb n=>(A z.2,D z)):=
    (pair.2.1.continuous.measurable.comp measurable_snd).prodMk hD
  have hE:Measurable E:=(show Continuous (fun z:End n×Amb n=>z.1 z.2) from continuous_fst.clm_apply continuous_snd).measurable.comp hArg
  let H:=fun z:ℝ×Amb n=>ENNReal.ofReal (W z.2*⟪E z,D z⟫_ℝ)
  have hH:Measurable H:=((hW.comp measurable_snd).mul (hE.inner hD)).ennreal_ofReal
  refine ⟨fun t=>∫⁻x,H (t,x)∂τ,hH.lintegral_prod_right',?_⟩
  intro t ht
  apply lintegral_congr
  intro x
  have he:=hDe t (mul_pos (shortDyadicFraction_pos hh m) ht)
    (mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh m) ht.le) x
  change ENNReal.ofReal (W x*⟪A x (D (t,x)),D (t,x)⟫_ℝ)=_
  rw [he]
end YauGap.Recovery
