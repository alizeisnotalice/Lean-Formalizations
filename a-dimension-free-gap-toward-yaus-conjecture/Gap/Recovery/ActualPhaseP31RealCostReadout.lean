module
public import Gap.Recovery.ActualPhaseP31MassBudget
public import Gap.Recovery.ActualPhaseP31CommonTensor

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

theorem actual_P31_mass_ofReal (W:ActualP31CommonJet B f)(t:ℝ)(ht:t∈Ioc 0 T):
    ENNReal.ofReal (∫x,W.val t x∂weighted ρ)=∫⁻x,ENNReal.ofReal (W.val t x)∂weighted ρ :=by
  let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
  exact ofReal_integral_eq_lintegral_ofReal
    (((W.weak t ht).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable (by norm_num))
    (ae_of_all _ fun x=>(W.bounded t x).1)

theorem actual_P31_fisher_ofReal (W:ActualP31CommonJet B f)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hsupp:∀x∉Icc c C,f x=0){t:ℝ}(ht:t∈Ioc 0 T):
    ENNReal.ofReal (∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ)=
      ∫⁻x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)∂weighted ρ :=by
  exact ofReal_integral_eq_lintegral_ofReal (actual_P31_common_jet_fisher B hf hfC hF hsupp W ht).1
    (pair.2.2.1.2.2.2.1.mono fun x hx=>div_nonneg (hx.2.2.1 _) (W.bounded t x).1)

theorem actual_P31_defect_ofReal (W:ActualP31CommonJet B f){t:ℝ}(ht:t∈Ioc 0 T):
    ENNReal.ofReal (∫x,chargeDefectDensity ρ (W.val t) A x∂round n)=
      ∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n :=by
  have hρ := norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  have hF:MemLp (fun x=>ρ x*W.val t x) 2 (round n):=actualP31CommonSourceLp W t ht
  have hF':Integrable (fun x=>(ρ x*W.val t x)^2) (round n):=
    memLp_two_iff_integrable_sq hF.aestronglyMeasurable |>.mp hF
  let q x:=1-hsSq (complement A x)
  have hq:Continuous q:=continuous_const.sub (continuous_hsSq.comp (continuous_complement pair.2.1.continuous))
  have hqb:∀ᵐx∂round n,‖q x‖≤1:=by
    filter_upwards [round_support n] with x hx
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1))]
    exact sub_le_self _ (by unfold hsSq;positivity)
  have hI' := hF'.mul_bdd hq.aestronglyMeasurable hqb
  have hI:Integrable (chargeDefectDensity ρ (W.val t) A) (round n):=hI'.congr (ae_of_all _ fun x=>by
    change (ρ x*W.val t x)^2*(1-hsSq (complement A x))=ρ x^2*(W.val t x)^2*(1-hsSq (complement A x))
    rw [mul_pow])
  exact ofReal_integral_eq_lintegral_ofReal hI (chargeDefectDensity_nonneg hn pair _)

theorem actual_P31_weighted_trace_ofReal (W₀:Amb n→ℝ)(hW₀:Charge W₀)
    (hW:W₀=ᵐ[weighted ρ]X.weight) {d:Amb n→Amb n}(hd:MemLp d 2 (round n)):
    ENNReal.ofReal (∫x,X.weight x*⟪A x (d x),d x⟫_ℝ∂weighted ρ)=
      ∫⁻x,ENNReal.ofReal (W₀ x*⟪A x (d x),d x⟫_ℝ)∂weighted ρ :=by
  let τ:=weighted ρ
  have hE:=weak_stress_energy_integrable pair (hd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le)
  obtain ⟨M,hM⟩:=hW₀.bdd
  have hI:Integrable (fun x=>W₀ x*⟪A x (d x),d x⟫_ℝ) τ:=
    hE.bdd_mul hW₀.meas.aestronglyMeasurable
      (pair.2.2.1.2.1.mono fun x hx=>by rw [Real.norm_eq_abs];exact hM x hx)
  have hPos:0≤ᵐ[τ] fun x=>W₀ x*⟪A x (d x),d x⟫_ℝ:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact mul_nonneg (hW₀.pos x hx) ((pair.2.2.2 x hx).2.1.2.2.1 _)
  rw [←ofReal_integral_eq_lintegral_ofReal hI hPos]
  congr 1
  apply integral_congr_ae
  filter_upwards [hW] with x hx
  rw [hx]
end YauGap.Recovery
