module
public import Gap.Recovery.ActualPhaseLocalizedFactor
public import Gap.Recovery.ActualPhaseMajorantCutoff
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def localizedMajorValue (i:ℕ):Amb (I k).dim→ℝ:=
  (amplitudeLevel i)⁻¹ • (roundH2Value (recoverySelectedMajorant I r p k):Amb (I k).dim→ℝ)

def localizedMajorGradient (i:ℕ):Amb (I k).dim→Amb (I k).dim:=
  (amplitudeLevel i)⁻¹ • (roundH2Gradient (recoverySelectedMajorant I r p k):Amb (I k).dim→Amb (I k).dim)

theorem localizedMajor_jet (i:ℕ):
    VolumeHOne (localizedMajorValue (r:=r) (p:=p) (k:=k) i) (localizedMajorGradient (r:=r) (p:=p) (k:=k) i):=
  volumeHOne_smul (amplitudeLevel i)⁻¹ (roundDomain_volumeHOne (recoverySelectedMajorant I r p k))

theorem localizedMajor_ctx (i:ℕ)(t:ℝ):
    localizedMajorValue (r:=r) (p:=p) (k:=k) i=ᵐ[round (I k).dim] fun x=>P.ctx i t x 3:=by
  have hAC:=Measure.absolutelyContinuous_of_le_smul (p k).le_weighted
  have h:=hAC.ae_le ((p k).volumeToWeighted_ae (roundH2Value (recoverySelectedMajorant I r p k)))
  filter_upwards [h] with x hx
  change weightedH2Value (p k) (recoverySelectedMajorant I r p k) x=roundH2Value (recoverySelectedMajorant I r p k) x at hx
  change (amplitudeLevel i)⁻¹*roundH2Value (recoverySelectedMajorant I r p k) x=
    weightedH2Value (p k) (recoverySelectedMajorant I r p k) x/amplitudeLevel i
  rw [hx,div_eq_mul_inv,mul_comm]

/-- Borel row representatives of the actual localized source and its
residual factor. The original F,W and majorant are not reselected. -/
def localizedXi (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ):Amb (I k).dim→ℝ:=
  phaseLocalizedXi φ ℓ (P.sec10w i t) (fun x=>S.second.F i (t,x)) (P.list.f i)
    (localizedMajorValue (r:=r) (p:=p) (k:=k) i)

def localizedXiD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ):Amb (I k).dim→Amb (I k).dim:=
  phaseLocalizedXiD φ ℓ (P.sec10w i t) (fun x=>S.second.F i (t,x)) (P.list.f i)
    (localizedMajorValue (r:=r) (p:=p) (k:=k) i) (S.wJets.d i t)
    (fun x=>S.second.G i (t,x)) (localizedMajorGradient (r:=r) (p:=p) (k:=k) i)

def localizedH (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=
  risingCutoff (1/3) (2/3) (S.second.F i (t,x))*phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)*φ (P.list.f i x)

def localizedHD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  (φ (P.list.f i x)*phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)*
    deriv (risingCutoff (1/3) (2/3)) (S.second.F i (t,x))) • S.second.G i (t,x)+
  (φ (P.list.f i x)*risingCutoff (1/3) (2/3) (S.second.F i (t,x))*
    deriv (phaseUpperCutoff ℓ) (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)) •
      localizedMajorGradient (r:=r) (p:=p) (k:=k) i x+
  (risingCutoff (1/3) (2/3) (S.second.F i (t,x))*phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)*
    deriv φ (P.list.f i x)) • gradS (P.list.f i) x

theorem localizedXi_jet {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){ℓ:ℝ}(hℓ:0<ℓ)
    (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    VolumeHOne (S.localizedXi φ ℓ i t) (S.localizedXiD φ ℓ i t):=by
  have hw:VolumeHOne (P.sec10w i t) (S.wJets.d i t):=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  obtain ⟨hF,hG,_,_⟩:=(S.second.fields i hi).2.2.2.2.2.2.2 t
  have hU:=volumeHOne_congr_ae (roundDomain_volumeHOne (S.second.domain i t)) hF hG
  exact volumeHOne_phase_localized_Xi hφ hℓ hw hU (localizedMajor_jet (r:=r) (p:=p) (k:=k) i)
    (P.list.f_smooth i) ((activationWeight_smooth K).continuous.measurable.comp (Measurable.of_uncurry_left (P.ctx_measurable i)))
    ((S.second.fields i hi).1.comp (measurable_const.prodMk measurable_id))
    (Measurable.of_uncurry_left (S.wJets.hdm i hi))
    ((S.second.fields i hi).2.1.comp (measurable_const.prodMk measurable_id))

theorem localizedH_jet {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){ℓ:ℝ}(hℓ:0<ℓ)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    VolumeHOne (S.localizedH φ ℓ i t) (S.localizedHD φ ℓ i t):=by
  obtain ⟨hF,hG,_,_⟩:=(S.second.fields i hi).2.2.2.2.2.2.2 t
  let u:=fun x=>risingCutoff (1/3) (2/3) (S.second.F i (t,x))
  let du:=fun x=>deriv (risingCutoff (1/3) (2/3)) (S.second.F i (t,x)) • S.second.G i (t,x)
  let m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i
  let dm:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i
  let v:=fun x=>phaseUpperCutoff ℓ (m x)
  let dv:=fun x=>deriv (phaseUpperCutoff ℓ) (m x) • dm x
  have hU:=volumeHOne_congr_ae (roundDomain_volumeHOne (S.second.domain i t)) hF hG
  have hu:VolumeHOne u du:=recovery_rising_jet (by norm_num:(1/3:ℝ)<2/3) hU
  have hv:VolumeHOne v dv:=recovery_descending_jet (by linarith only [hℓ]) (localizedMajor_jet (r:=r) (p:=p) (k:=k) i)
  have h1:∀ᵐx∂round (I k).dim,|u x|≤1:=Eventually.of_forall fun x=>
    (abs_of_nonneg (risingCutoff_nonneg _ _ _)).symm ▸ risingCutoff_le_one _ _ _
  have h2:∀ᵐx∂round (I k).dim,|v x|≤1:=Eventually.of_forall fun x=>
    (abs_of_nonneg (phaseUpperCutoff_bound ℓ (m x)).1).symm ▸ (phaseUpperCutoff_bound ℓ (m x)).2
  have hP:=volumeHOne_mul_bounded hu hv (show 0≤(1:ℝ) by norm_num) (show 0≤(1:ℝ) by norm_num) h1 h2
  have hQ:=volumeHOne_mul_smooth hP (hφ.comp (P.list.f_smooth i))
  apply volumeHOne_congr_ae hQ (Eventually.of_forall fun x=>rfl)
  apply Eventually.of_forall
  intro x
  change φ (P.list.f i x) • (v x • du x+u x • dv x)+(u x*v x) • gradS (φ∘P.list.f i) x=_
  rw [round_gradient_chain ((P.list.f_smooth i).differentiable (by simp)) (hφ.differentiable (by simp))]
  simp only [smul_add,smul_smul,du,dv,v,u,localizedHD,m,dm]
  simp only [←mul_assoc]

theorem localized_source_factor {φ ψ:ℝ→ℝ}
    (hψ:∀v∈Icc (1/2:ℝ) 3,ψ v=1)
    (hK:0<K){ℓ:ℝ}(hℓ:2*K≤ℓ)(i:ℕ)(t:ℝ):
    S.localizedH (ψ*φ) ℓ i t-phaseOscillating (P:=P) φ i t=ᵐ[round (I k).dim]
      (fun x=> (S.second.F i (t,x)-P.sec10w i t x)*S.localizedXi (ψ*φ) ℓ i t x):=by
  filter_upwards [localizedMajor_ctx (P:=P) i t] with x hx
  have hSupp : risingCutoff (1/3) (2/3) (P.sec10w i t x)≠0→
      ψ (P.list.f i x)*phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)=1 :=by
    intro hu
    have hw:P.sec10w i t x≠0:=by
      intro hz
      apply hu
      rw [hz,risingCutoff_zero (by norm_num) (by norm_num)]
    have hS:=activationWeight_support hK hw
    have hf:P.list.f i x=(P.ctx i t x) 0:=by
      change (amplitudeLevel i)⁻¹*r.a k x=r.a k x/amplitudeLevel i
      rw [div_eq_mul_inv,mul_comm]
    have hψ1:=hψ (P.list.f i x) ⟨by rw [hf];linarith only [hS.1.1],by rw [hf];linarith only [hS.1.2]⟩
    rw [hψ1,one_mul,hx,phaseUpperCutoff,risingCutoff_zero (by linarith only [hK,hℓ])
      (hS.2.2.2.1.le.trans hℓ),sub_zero]
  have h:=phase_localized_Xi_factor (φ:=φ) (ψ:=ψ) (w:=P.sec10w i t x) (F:=S.second.F i (t,x))
    (f:=P.list.f i x) (m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i x) hSupp
  change risingCutoff (1/3) (2/3) (S.second.F i (t,x))*phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)*
      (ψ (P.list.f i x)*φ (P.list.f i x))-risingCutoff (1/3) (2/3) (P.sec10w i t x)*φ (P.list.f i x)=_
  unfold localizedXi phaseLocalizedXi
  simp only [Pi.mul_apply]
  linear_combination h
end ActualPhaseP18Data
end YauGap.Recovery
