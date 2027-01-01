module
public import Gap.Recovery.ActualPhaseP28CostMeasurable
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Heat Endpoint Moving Selection
open scoped ENNReal ContDiff NNReal Topology
set_option maxHeartbeats 2700000

theorem phase_localized_scalar_sqrt_uniform:
    ∃ R≥0,∀ {w F ψ m v ℓ:ℝ},0≤w→0≤F→w^2≤ψ→|v|≤1→
    |phaseDividedDifference (risingCutoff (1/3) (2/3)) w F*phaseUpperCutoff ℓ m*v|≤
       R*Real.sqrt (ψ+F^2):=by
  obtain ⟨D,_,hD,_,_,_,hS⟩:=phase_ramp_divided_bounds
  refine ⟨8*D,by positivity,?_⟩
  intro w F ψ m v ℓ hw hF hψ hv
  have hψ₀:0≤ψ:=(sq_nonneg _).trans hψ
  have hw':w^2≤ψ+F^2:=hψ.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hF':F^2≤ψ+F^2:=le_add_of_nonneg_left hψ₀
  have hws:w≤Real.sqrt (ψ+F^2):=by simpa only [Real.sqrt_sq hw] using Real.sqrt_le_sqrt hw'
  have hfs:F≤Real.sqrt (ψ+F^2):=by simpa only [Real.sqrt_sq hF] using Real.sqrt_le_sqrt hF'
  have hb:=phaseUpperCutoff_bound ℓ m
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hb.1) hv).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hb.2).trans ?_)
  exact (hS _ _ hw hF).trans ((mul_le_mul_of_nonneg_left (add_le_add hws hfs) (by positivity:0≤4*D)).trans_eq (by ring))

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem localizedV_bound (i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb (I k).dim):
    S.second.enlargedValue i t x∈Icc (0:ℝ) 2:=by
  have hp:=activationEnlargement_between K (P.ctx i t x)
  have hF:=((S.second.fields i hi).2.2.2.2.1 (t,x))
  change P.sec10Psi i t x+(S.second.F i (t,x))^2∈Icc (0:ℝ) 2
  exact ⟨add_nonneg hp.1 (sq_nonneg _),by change activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2≤2; nlinarith only [hp.2,pow_le_one₀ hF.1 hF.2 (n:=2)]⟩

theorem localizedH_support {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){ℓ:ℝ}(hℓ:0<ℓ)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    ∀ᵐx∂weighted (I k).ρ,S.localizedHD φ ℓ i t x≠0→1/9≤S.second.enlargedValue i t x:=by
  have hn:0<(I k).dim:=zero_lt_two.trans_le (I k).dim_ge
  have hH:=S.localizedH_jet hφ hℓ i hi t
  have hHm:Measurable (S.localizedH φ ℓ i t):=Measurable.of_uncurry_left (S.localizedH_measurable hφ.continuous.measurable ℓ i hi)
  apply (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le
  filter_upwards [volumeHOne_gradient_zero_on_value_zero hn hH hHm] with x hx hd
  have hvalue:S.localizedH φ ℓ i t x≠0:=fun h=>hd (hx h)
  have hF:1/3<S.second.F i (t,x):=by
    by_contra h
    apply hvalue
    unfold localizedH
    rw [risingCutoff_zero (by norm_num) (le_of_not_gt h),zero_mul,zero_mul]
  change (1/9:ℝ)≤P.sec10Psi i t x+(S.second.F i (t,x))^2
  have hp:0≤P.sec10Psi i t x:=(activationEnlargement_between K _).1
  have h:=sq_nonneg (S.second.F i (t,x)-1/3)
  nlinarith only [hp,hF,h,mul_nonneg (sub_nonneg.mpr hF.le) (by norm_num:0≤(2/3:ℝ))]

/-- Actual residual size with the single, globally chosen scalar
constant. Its choice precedes all geometric inputs. -/
theorem localized_residual_sqrt_of_uniform {R:ℝ}
    (hR:∀ {w F ψ m v ℓ:ℝ},0≤w→0≤F→w^2≤ψ→|v|≤1→
      |phaseDividedDifference (risingCutoff (1/3) (2/3)) w F*phaseUpperCutoff ℓ m*v|≤R*Real.sqrt (ψ+F^2))
    (hK:0<K){φ:ℝ→ℝ}(hφB:∀v,|φ v|≤1)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices)(t:ℝ):
    ∀ᵐx∂round (I k).dim,|S.localizedResidual φ ℓ i t x|≤
      R*|S.localizedError i t x| * Real.sqrt (S.second.enlargedValue i t x):=by
  apply Eventually.of_forall
  intro x
  let w:=P.sec10w i t x
  let F:=S.second.F i (t,x)
  let ψ:=P.sec10Psi i t x
  have hw:=activationWeight_le_one K (P.ctx i t x)
  have hw':w^2≤ψ:=by
    by_cases hz:w=0
    · rw [hz,zero_pow (by norm_num:2≠0)]
      exact (activationEnlargement_between K _).1
    · change w^2≤activationEnlargement K (P.ctx i t x)
      rw [activationEnlargement_one_of_activation_ne_zero hK hz]
      exact pow_le_one₀ hw.1 hw.2
  have h:=hR (m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i x) (ℓ:=ℓ) hw.1
    ((S.second.fields i hi).2.2.2.2.1 (t,x)).1 hw' (hφB (P.list.f i x))
  change |(phaseDividedDifference (risingCutoff (1/3) (2/3)) w F*phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)*φ (P.list.f i x))*S.localizedError i t x|≤_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by change R*Real.sqrt (ψ+F^2)*|S.localizedError i t x|=R*|S.localizedError i t x| * Real.sqrt (ψ+F^2);ring)
end ActualPhaseP18Data
end YauGap.Recovery
