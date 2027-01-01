module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryJet
public import Gap.Recovery.PhysicalRecoveryBoundedChain
public import Gap.Recovery.ActualPhaseP25First

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def phaseActivation (i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=activatedFactor K (P.ctx i t x)
def phaseActivationD (i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  deriv (risingCutoff (1/3) (2/3)) (P.phaseWeight i t x) • S.wJets.d i t x

def phaseOscillating (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=
  phaseActivation (P:=P) i t x*φ (P.list.f i x)
def phaseOscillatingD (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  φ (P.list.f i x) • S.phaseActivationD i t x+
  phaseOscillating (P:=P) (deriv φ) i t x • gradS (P.list.f i) x

theorem phaseActivation_measurable (i:ℕ)(t:ℝ):Measurable (phaseActivation (P:=P) i t):=
  (risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp
    ((activationWeight_smooth K).continuous.measurable.comp (Measurable.of_uncurry_left (P.ctx_measurable i)))

theorem phaseActivation_jet (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    VolumeHOne (phaseActivation (P:=P) i t) (S.phaseActivationD i t):=by
  have hw:VolumeHOne (P.phaseWeight i t) (S.wJets.d i t):=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  exact recovery_rising_jet (by norm_num : (1/3:ℝ)<2/3) hw

theorem phaseOscillating_jet {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    VolumeHOne (phaseOscillating (P:=P) φ i t) (S.phaseOscillatingD φ i t):=by
  let f:=P.list.f i
  have hf:ContDiff ℝ ∞ f:=P.list.f_smooth i
  have hC:VolumeHOne ((phaseActivation (P:=P) i t)*(φ∘f))
      (fun x=>φ (f x) • S.phaseActivationD i t x+phaseActivation (P:=P) i t x • gradS (φ∘f) x):=
    volumeHOne_mul_smooth (S.phaseActivation_jet i hi ht) (hφ.comp hf)
  have he:=round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))
  apply volumeHOne_congr_ae hC (Eventually.of_forall fun x=>rfl)
  apply Eventually.of_forall
  intro x
  change _ = φ (f x) • S.phaseActivationD i t x+(phaseActivation (P:=P) i t x*deriv φ (f x)) • gradS f x
  rw [he]; simp only [smul_smul]

theorem phaseOscillating_measurable {φ:ℝ→ℝ}(hφ:Measurable φ)(i:ℕ)(t:ℝ):
    Measurable (phaseOscillating (P:=P) φ i t):=
  (phaseActivation_measurable (P:=P) i t).mul (hφ.comp (P.list.f_smooth i).continuous.measurable)

theorem phaseOscillating_bound {φ:ℝ→ℝ}{M:ℝ}(hφ:∀v,|φ v|≤M)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    |phaseOscillating (P:=P) φ i t x|≤M:=by
  unfold phaseOscillating phaseActivation activatedFactor
  rw [abs_mul,abs_of_nonneg (risingCutoff_nonneg _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (risingCutoff_le_one _ _ _)).trans (hφ _)

theorem phaseOscillating_support {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    ∀ᵐx∂round (I k).dim,P.phaseWeight i t x≤(1/4:ℝ)→
      phaseOscillating (P:=P) φ i t x=0∧S.phaseOscillatingD φ i t x=0:=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hGrad:=volumeHOne_gradient_zero_on_value_zero hn (S.phaseOscillating_jet hφ i hi ht)
    (phaseOscillating_measurable (P:=P) hφ.continuous.measurable i t)
  filter_upwards [hGrad] with x hx hw
  have hZ:phaseOscillating (P:=P) φ i t x=0:=by
    unfold phaseOscillating phaseActivation activatedFactor
    change risingCutoff (1/3) (2/3) (P.phaseWeight i t x)*φ (P.list.f i x)=0
    rw [risingCutoff_zero (by norm_num) (hw.trans (by norm_num)),zero_mul]
  exact ⟨hZ,hx hZ⟩

end ActualPhaseP18Data
end YauGap.Recovery
