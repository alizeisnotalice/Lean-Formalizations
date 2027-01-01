module
public import Gap.Recovery.ActualPhaseLocalizedResidualDual
public import Gap.Recovery.ActualPhaseLocalizedHBounds
public import Gap.Recovery.Section10.ActualPhaseChargeCongruence
public import Gap.Recovery.VolumeHOneZeroSet
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
theorem phase_volumeHOne_sub {n:ℕ}{u v:Amb n→ℝ}{du dv:Amb n→Amb n}
    (hu:VolumeHOne u du)(hv:VolumeHOne v dv):VolumeHOne (u-v) (du-dv):=by
  simpa only [sub_eq_add_neg,neg_one_smul] using volumeHOne_add hu (volumeHOne_smul (-1) hv)
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def localizedError (i:ℕ)(t:ℝ):Amb (I k).dim→ℝ:=roundH2Value (S.second.domain i t)-P.sec10w i t
def localizedErrorD (i:ℕ)(t:ℝ):Amb (I k).dim→Amb (I k).dim:=roundH2Gradient (S.second.domain i t)-S.wJets.d i t
def localizedResidual (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ):Amb (I k).dim→ℝ:=S.localizedXi φ ℓ i t*S.localizedError i t
def localizedResidualD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  S.localizedError i t x • S.localizedXiD φ ℓ i t x+S.localizedXi φ ℓ i t x • S.localizedErrorD i t x

theorem localizedError_jet (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    VolumeHOne (S.localizedError i t) (S.localizedErrorD i t):=by
  have hw:VolumeHOne (P.sec10w i t) (S.wJets.d i t):=by
    change VolumeHOne (fun x=>activationWeight K (P.ctx i t x)) _
    simpa only [recoveryWWindow_eq] using S.wJets.hJet i hi t ht
  exact phase_volumeHOne_sub (roundDomain_volumeHOne (S.second.domain i t)) hw

theorem localizedError_bound (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    ∀ᵐx∂round (I k).dim,|S.localizedError i t x|≤1:=by
  have hV:roundH2Value (S.second.domain i t)=ᵐ[round (I k).dim] fun x=>S.second.F i (t,x):=
    ((S.second.fields i hi).2.2.2.2.2.2.2 t).1
  filter_upwards [hV] with x hx
  have hF: S.second.F i (t,x)∈Icc 0 1:=(S.second.fields i hi).2.2.2.2.1 _
  have hw:P.sec10w i t x∈Icc 0 1:=activationWeight_le_one K _
  change |roundH2Value (S.second.domain i t) x-P.sec10w i t x|≤1
  rw [hx,abs_le]
  exact ⟨by linarith only [hF.1,hw.2],by linarith only [hF.2,hw.1]⟩

theorem localized_residual_jet {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
    {ℓ:ℝ}(hℓ:0<ℓ)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    VolumeHOne (S.localizedResidual φ ℓ i t) (S.localizedResidualD φ ℓ i t):=by
  obtain ⟨D,E,hD,_,hDb,_,_⟩:=phase_ramp_divided_bounds
  have hXi:∀ x,|S.localizedXi φ ℓ i t x|≤D:=by
    intro x
    let u:=phaseDividedDifference (risingCutoff (1/3) (2/3)) (P.sec10w i t x) (S.second.F i (t,x))
    let v:=phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)
    have hu:|u|≤D:=phase_divided_difference_bound (risingCutoff_smooth _ _) hD hDb _ _
    have hv:v∈Icc (0:ℝ) 1:=phaseUpperCutoff_bound _ _
    change |u*v*φ (P.list.f i x)|≤D
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hv.1) (hφB _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hu)
  exact volumeHOne_mul_bounded (S.localizedXi_jet hφ hℓ i hi ht) (S.localizedError_jet i hi ht)
    hD (by norm_num) (Eventually.of_forall hXi) (S.localizedError_bound i hi t)

/-- Actual residual source in M40 is exactly the difference of the
localized and original physical source; both weak differentials agree
by uniqueness on the actual round graph. -/
theorem localized_residual_difference {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hψ:ContDiff ℝ ∞ ψ)
    (hφB:∀v,|φ v|≤1)(hψB:∀v,|ψ v|≤1)(hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1)
    (hK:0<K){ℓ:ℝ}(hℓ:2*K≤ℓ)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    S.localizedResidual (ψ*φ) ℓ i t=ᵐ[round (I k).dim] S.localizedH (ψ*φ) ℓ i t-phaseOscillating (P:=P) φ i t ∧
    S.localizedResidualD (ψ*φ) ℓ i t=ᵐ[round (I k).dim] S.localizedHD (ψ*φ) ℓ i t-S.phaseOscillatingD φ i t:=by
  have hℓ₀:0<ℓ:=by linarith only [hK,hℓ]
  have hφψB:∀v,|(ψ*φ) v|≤1:=fun v=>by
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul (hψB v) (hφB v) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hF:roundH2Value (S.second.domain i t)=ᵐ[round (I k).dim] fun x=>S.second.F i (t,x):=
    ((S.second.fields i hi).2.2.2.2.2.2.2 t).1
  have hEq:S.localizedResidual (ψ*φ) ℓ i t=ᵐ[round (I k).dim] S.localizedH (ψ*φ) ℓ i t-phaseOscillating (P:=P) φ i t:=by
    filter_upwards [S.localized_source_factor (φ:=φ) hψ1 hK hℓ i t,hF] with x hx hy
    change S.localizedXi (ψ*φ) ℓ i t x*(roundH2Value (S.second.domain i t) x-P.sec10w i t x)=_
    rw [hy,hx,mul_comm]
  have hQ:=S.localized_residual_jet (hψ.mul hφ) hφψB hℓ₀ i hi ht
  have hP:=phase_volumeHOne_sub (S.localizedH_jet (hψ.mul hφ) hℓ₀ i hi t) (S.phaseOscillating_jet hφ i hi ht)
  exact ⟨hEq,recovery_volumeHOne_gradient_unique (zero_lt_two.trans_le (I k).dim_ge) hQ
    (volumeHOne_congr_ae hP hEq.symm EventuallyEq.rfl)⟩

/-- Uniform actual M40 pointwise majorant ∣q∣ ≤ C∣e∣√V. This
uses both real original markers, and therefore includes the case when
an activated point is created by the regularization. -/
theorem localized_residual_sqrt_majorant (hK:0<K){φ:ℝ→ℝ}(hφB:∀v,|φ v|≤1):
    ∃ R≥0,∀ (ℓ:ℝ) (i:ℕ)(hi:i∈P.indices)(t:ℝ),
      ∀ᵐx∂round (I k).dim,|S.localizedResidual φ ℓ i t x|≤
        R*|S.localizedError i t x| *Real.sqrt (S.second.enlargedValue i t x):=by
  obtain ⟨D,_,hD,_,_,_,hS⟩:=phase_ramp_divided_bounds
  refine ⟨8*D,by positivity,?_⟩
  intro ℓ i hi t
  apply Eventually.of_forall
  intro x
  let w:=P.sec10w i t x
  let F:=S.second.F i (t,x)
  let ψ:=P.sec10Psi i t x
  let V:=S.second.enlargedValue i t x
  have hw:w∈Icc (0:ℝ) 1:=activationWeight_le_one K _
  have hF:F∈Icc (0:ℝ) 1:=(S.second.fields i hi).2.2.2.2.1 _
  have hψ:ψ∈Icc (0:ℝ) 1:=activationEnlargement_between K _
  have hV:V=ψ+F^2:=rfl
  have hW:w^2≤ψ:=by
    by_cases hz:w=0
    · rw [hz,zero_pow (by norm_num:2≠0)];exact hψ.1
    · change w^2≤activationEnlargement K (P.ctx i t x)
      rw [activationEnlargement_one_of_activation_ne_zero hK hz]
      exact pow_le_one₀ hw.1 hw.2
  have hW':w^2≤V:=hW.trans (by rw [hV];exact le_add_of_nonneg_right (sq_nonneg _))
  have hF':F^2≤V:=by rw [hV];linarith only [hψ.1]
  have hws: w≤Real.sqrt V:=by simpa only [Real.sqrt_sq hw.1] using Real.sqrt_le_sqrt hW'
  have hfs: F≤Real.sqrt V:=by simpa only [Real.sqrt_sq hF.1] using Real.sqrt_le_sqrt hF'
  let u:=phaseDividedDifference (risingCutoff (1/3) (2/3)) w F
  let v:=phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)
  have hv:v∈Icc (0:ℝ) 1:=phaseUpperCutoff_bound _ _
  have hb:|u*v*φ (P.list.f i x)|≤8*D*Real.sqrt V:=by
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hv.1) (hφB _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hv.2).trans ?_)
    exact (hS _ _ hw.1 hF.1).trans ((mul_le_mul_of_nonneg_left (add_le_add hws hfs) (by positivity:0≤4*D)).trans_eq (by ring))
  change |(u*v*φ (P.list.f i x))*S.localizedError i t x|≤_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)
end ActualPhaseP18Data
end YauGap.Recovery
