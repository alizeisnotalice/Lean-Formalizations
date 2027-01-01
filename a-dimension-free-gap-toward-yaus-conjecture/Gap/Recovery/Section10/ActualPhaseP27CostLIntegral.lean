module
public import Gap.Recovery.Section10.ActualPhaseP27FisherBound
public import Gap.Recovery.Section10.ActualPhaseResidualEnergySum

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def p27ZL (i:ℕ)(t:ℝ):ℝ≥0∞:=∫⁻x in P.phaseSupportBand i t,ENNReal.ofReal (‖roundGraphCorrectedTensor (I k).A
  (I k).pair.2.1.continuous (r.s k) (P.phasePredecessor i) x‖^2)∂round (I k).dim
def p27YL (i:ℕ)(t:ℝ):ℝ≥0∞:=∫⁻x in P.phaseSupportBand i t,ENNReal.ofReal (‖roundH2Gradient (P.phasePredecessor i) x‖^2)∂round (I k).dim
def p27NL (i:ℕ)(t:ℝ):ℝ≥0∞:=∫⁻x in P.phaseSupportBand i t,
  ENNReal.ofReal (((I k).ρ x*P.list.f i x)^2*(1-hsSq (complement (I k).A x)))∂round (I k).dim
def p27FL (i:ℕ)(t:ℝ):ℝ≥0∞:=∫⁻x,ENNReal.ofReal (currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x)∂weighted (I k).ρ
def p27ML (i:ℕ)(t:ℝ):ℝ≥0∞:=
  (∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x)∂weighted (I k).ρ)+
    ∫⁻x,ENNReal.ofReal (weakFisherDensity (I k).A (S.second.enlargedValue i t) (S.second.enlargedGradient S.ψJets i t) x)∂weighted (I k).ρ

theorem p27_cost_ofReal (hK:0<K)(hj:j∈Finset.Icc 2 J)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    ENNReal.ofReal (p27Z (P:=P) i t)=p27ZL (P:=P) i t ∧
    ENNReal.ofReal (p27Y (P:=P) i t)=p27YL (P:=P) i t ∧
    ENNReal.ofReal (p27Normal (P:=P) i t)=p27NL (P:=P) i t ∧
    ENNReal.ofReal (S.p27Fisher i t)=S.p27FL i t∧
    ENNReal.ofReal ((∫x,S.second.enlargedValue i t x∂weighted (I k).ρ)+
      (∫x,weakFisherDensity (I k).A (S.second.enlargedValue i t) (S.second.enlargedGradient S.ψJets i t) x∂weighted (I k).ρ))=S.p27ML i t:=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let E:=P.phaseSupportBand i t
  let τ:=weighted (I k).ρ
  have hN:∀ᵐx∂round n,0≤((I k).ρ x*P.list.f i x)^2*(1-hsSq (complement (I k).A x)):=
    (round_support n).mono fun x hx=>mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      (complement_hsSq_le_one hn hx ((I k).pair.2.2.2 x hx).2.1))
  have hD:Continuous (fun x:Amb n=>1-hsSq (complement (I k).A x)):=
    continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp
      (continuous_proj.sub (I k).pair.2.1.continuous)).norm.pow 2)
  have hNI:Integrable (fun x=>((I k).ρ x*P.list.f i x)^2*(1-hsSq (complement (I k).A x))) (round n):=
    (isotropic_round_stress hn).integrable ((((I k).pair.1.continuous.mul (P.list.f_smooth i).continuous).pow 2).mul hD)
  have hξ (x:Amb n):=nonoscRatio_literal (P:=P) hK i t x
  have hFi:Integrable (currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight) τ:=
    (S.nonoscFisher_row hj hK i hi ht (N:=4) (by norm_num)
      (Eventually.of_forall fun x=>(hξ x).1) (Eventually.of_forall fun x=>(hξ x).2)).1
  have hF₀:∀ᵐx∂τ,0≤currentFisher (I k).A (S.nonoscD₀ i t) (P.Q i).weight x:=
    (I k).pair.2.2.1.2.2.2.1.mono fun x hx=>div_nonneg (hx.2.2.1 _) (((P.Q i).weight_bounded (r.scale_pos k).le).1 x)
  have hV:= (S.second.enlarged_weak_fisher_slice S.ψJets i hi t ht)
  have hVM:MemLp (S.second.enlargedValue i t) 2 τ:=(hV.1.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hV₀:∀ᵐx∂τ,0≤S.second.enlargedValue i t x:=Eventually.of_forall fun x=>add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _)
  have hVf:∀ᵐx∂τ,0≤weakFisherDensity (I k).A (S.second.enlargedValue i t) (S.second.enlargedGradient S.ψJets i t) x:=
    (I k).pair.2.2.1.2.2.2.1.mono fun x hx=>div_nonneg (hx.2.2.1 _) (add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ofReal_integral_eq_lintegral_ofReal (((Lp.memLp (roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous
      (r.s k) (P.phasePredecessor i))).integrable_norm_pow (p:=2) (by norm_num)).restrict)
      (Eventually.of_forall fun _=>sq_nonneg _)
  · exact ofReal_integral_eq_lintegral_ofReal (((Lp.memLp (roundH2Gradient (P.phasePredecessor i))).integrable_norm_pow
      (p:=2) (by norm_num)).restrict) (Eventually.of_forall fun _=>sq_nonneg _)
  · exact ofReal_integral_eq_lintegral_ofReal hNI.restrict (ae_restrict_of_ae hN)
  · exact ofReal_integral_eq_lintegral_ofReal hFi hF₀
  · rw [ENNReal.ofReal_add (integral_nonneg_of_ae hV₀) (integral_nonneg_of_ae hVf),
      ofReal_integral_eq_lintegral_ofReal (hVM.integrable (by norm_num)) hV₀,
      ofReal_integral_eq_lintegral_ofReal hV.2.1 hVf]
    rfl

end ActualPhaseP18Data
end YauGap.Recovery
