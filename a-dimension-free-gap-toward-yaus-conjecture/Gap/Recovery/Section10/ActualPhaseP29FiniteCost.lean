module
public import Gap.Recovery.Section10.PhaseDyadicAnnulus
public import Gap.Recovery.Section10.ActualPhaseP29NormalFinite
public import Gap.Recovery.Section10.ActualPhaseP29TransportTail
public import Gap.Recovery.Section10.PhaseAnnulusGradientBorel

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

theorem selected_phase_oscillating_source_memLp {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (i:ℕ)(t:ℝ):
    MemLp (fun x=>(I k).ρ x*phaseOscillating (P:=P) φ i t x) 2 (round (I k).dim):=by
  let n:=(I k).dim
  let F:=phaseOscillating (P:=P) φ i t
  apply MemLp.of_bound ((I k).pair.1.continuous.measurable.mul (phaseOscillating_measurable (P:=P) hφ i t)).aestronglyMeasurable (p k).upper
  filter_upwards [round_support n] with x hx
  change ‖(I k).ρ x*F x‖≤_
  rw [norm_mul,Real.norm_of_nonneg ((I k).pair.2.2.2 x hx).1.le,Real.norm_eq_abs]
  exact (mul_le_mul ((p k).le_upper x hx) (phaseOscillating_bound (P:=P) hφB i t x)
    (abs_nonneg _) (((I k).pair.2.2.2 x hx).1.le.trans ((p k).le_upper x hx))).trans_eq (mul_one _)

namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem phaseEnlarged_bounds (i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb (I k).dim):
    S.second.enlargedValue i t x∈Icc (0:ℝ) 2:=by
  have hψ:=activationEnlargement_between K (P.ctx i t x)
  have hF:=(S.second.fields i hi).2.2.2.2.1 (t,x)
  change 0≤activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2∧activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2≤2
  exact ⟨add_nonneg hψ.1 (sq_nonneg _),by linarith only [hψ.2,(pow_le_one₀ hF.1 hF.2 : (S.second.F i (t,x))^2≤1)]⟩

set_option maxHeartbeats 1200000 in
theorem phase_finite_cost_measurable {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (h:ℝ)(hh:0<h)(m:ℕ)(i:ℕ)(hi:i∈P.indices):
    ∃ G:ℝ→ℝ≥0∞,Measurable G∧
      ∀ t>0,G t=∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*
        ⟪(I k).A x (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
          heatApply (kernel (I k).dim) v (fun z=>(I k).ρ z*phaseOscillating (P:=P) φ i t z) y) x),
        gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
          heatApply (kernel (I k).dim) v (fun z=>(I k).ρ z*phaseOscillating (P:=P) φ i t z) y) x⟫_ℝ)∂weighted (I k).ρ:=by
  let n:=(I k).dim
  let pair:=(I k).pair
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let g:=phaseOscillating (P:=P) φ i
  have hg:Measurable (Function.uncurry g):=phaseOscillating_joint_measurable (P:=P) hφ i
  have hGi(t:ℝ):Integrable (g t) τ:=
    Integrable.of_bound (phaseOscillating_measurable (P:=P) hφ i t).aestronglyMeasurable 1
      (Eventually.of_forall fun x=>phaseOscillating_bound (P:=P) hφB i t x)
  have hG₂(t:ℝ):MemLp (fun y=>(I k).ρ y*g t y) 2 (round n):=
    selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t
  let a:=fun t:ℝ=>shortDyadicFraction h m*t
  let b:=fun t:ℝ=>h*t
  obtain ⟨D,hD,hDe⟩:=phase_annular_gradient_borel hn pair hg hGi hG₂ a b
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  let V:=Function.uncurry (S.second.enlargedValue i)
  have hV:Measurable V:=S.second.enlarged_value_measurable i hi
  let E:=fun z:ℝ×Amb n=>(I k).A z.2 (D z)
  have hArg:Measurable (fun z:ℝ×Amb n=>((I k).A z.2,D z)):=
    (pair.2.1.continuous.measurable.comp measurable_snd).prodMk hD
  have hE:Measurable E:=(show Continuous (fun z:End n×Amb n=>z.1 z.2) from continuous_fst.clm_apply continuous_snd).measurable.comp hArg
  let H:=fun z:ℝ×Amb n=>ENNReal.ofReal (V z*⟪E z,D z⟫_ℝ)
  have hH:Measurable H:=(hV.mul (hE.inner hD)).ennreal_ofReal
  refine ⟨fun t=>∫⁻x,H (t,x)∂τ,hH.lintegral_prod_right',?_⟩
  intro t ht
  apply lintegral_congr
  intro x
  have he:=hDe t (mul_pos (shortDyadicFraction_pos hh m) ht)
    (mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh m) ht.le) x
  change ENNReal.ofReal (V (t,x)*⟪(I k).A x (D (t,x)),D (t,x)⟫_ℝ)=_
  rw [he]
  rfl
end ActualPhaseP18Data
end YauGap.Recovery
