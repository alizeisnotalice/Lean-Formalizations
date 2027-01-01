module
public import Gap.Paper.FixedRankIntrinsicJet
public import Gap.Recovery.WeakPositiveTraceTensors
public import Gap.Paper.PositiveTraceWeak

@[expose] public noncomputable section
namespace YauGap.Paper
open Filter MeasureTheory Set InnerProductSpace Geometry Moving Selection Recovery Endpoint Heat
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {n rank:ℕ}
set_option maxHeartbeats 3500000

/-- Genuine covariant derivative coordinates, for any fixed covariant tensor rank. -/
def fixedRankCovariantJet (V:Amb n→FixedRank n rank)(x:Amb n):
    PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank):=
  WithLp.toLp 2 (fun i=>covDFixedRank V x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))

theorem fixedRankCovariantJet_continuous {V:Amb n→FixedRank n rank}(hV:ContDiff ℝ ∞ V):
    Continuous (fixedRankCovariantJet V):=by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+2)=>FixedRank n rank)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact (fixedRankPullback_smooth contDiff_proj
    ((hV.fderiv_right (by simp)).clm_apply (contDiff_proj.clm_apply contDiff_const))).continuous

/-- Weak tangent tensor data in the closure of the original actual smooth
covariant derivative (not the larger Lie derivative norm). -/
def VolumeFixedRankCovariantHOne (Y:Amb n→FixedRank n rank)
    (g:Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank)):Prop:=
  MemLp Y 2 (round n) ∧ MemLp g 2 (round n) ∧
  ∃ U:ℕ→Amb n→FixedRank n rank,
    (∀j,ContDiff ℝ ∞ (U j)) ∧ (∀j,TangentFixedRank (U j)) ∧
    Tendsto (fun j=>∫x,‖U j x-Y x‖^2∂round n) atTop (𝓝 0) ∧
    Tendsto (fun j=>∫x,‖fixedRankCovariantJet (U j) x-g x‖^2∂round n) atTop (𝓝 0)

theorem fixedRankCovD_metric (hn:0<n) {V:Amb n→FixedRank n rank}
    (hT:TangentFixedRank V) {x:Amb n}(hx:‖x‖=Real.sqrt n)(v:Amb n):
    ⟪V x,fderiv ℝ V x (proj x v)⟫_ℝ=⟪V x,covDFixedRank V x v⟫_ℝ:=by
  let P:=fixedRankPullback (k:=rank) (proj x)
  have hStar:star (proj x)=proj x:=by rw [ContinuousLinearMap.star_eq_adjoint,proj_adjoint_self]
  have hAdj:LinearMap.adjoint P.toLinearMap=P.toLinearMap:=by
    unfold P
    rw [fixedRankPullback_adjoint,hStar]
  have he:=LinearMap.adjoint_inner_right P.toLinearMap (V x) (fderiv ℝ V x (proj x v))
  rw [hAdj] at he
  change ⟪V x,P (fderiv ℝ V x (proj x v))⟫_ℝ=⟪P (V x),fderiv ℝ V x (proj x v)⟫_ℝ at he
  rw [show P (V x)=V x from hT x hx] at he
  exact he.symm

/-- Original M37 with the literal intrinsic H¹ norm for every fixed
covariant rank, with the same dimension- and rank-independent trace constant. -/
theorem round_positive_trace_weak_fixedRank_intrinsic (hn:0<n)
    {F:Amb n→ℝ}(hF:Integrable F (round n))(hF₀:0≤ᵐ[round n]F)
    {Y:Amb n→FixedRank n rank}{g:Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank)}
    (h:VolumeFixedRankCovariantHOne Y g)
    {l B:ℝ}(hl:0<l)(hB:0≤B)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l F x≤ENNReal.ofReal B):
    Integrable (fun x=>F x*‖Y x‖^2) (round n) ∧
      (∫x,F x*‖Y x‖^2∂round n)≤
        B/(1-Real.exp (-1))*(∫x,l⁻¹*‖Y x‖^2+‖g x‖^2∂round n):=by
  obtain ⟨hY,hg,U,hU,hTan,hMass,hGrad⟩:=h
  let D:=fun j=>fixedRankCovariantJet (U j)
  have hDc(j:ℕ):Continuous (D j):=fixedRankCovariantJet_continuous (hU j)
  refine round_positive_trace_closed_section hF hF₀ hY hg
    (fun j=>memLp_roundSupport (round_support n) (hU j).continuous)
    (fun j=>memLp_roundSupport (round_support n) (hDc j)) hMass hGrad hl hB ?_
  intro j
  apply round_positive_trace_integrable_field hn hF hF₀ (hU j) (fun x=>‖D j x‖^2)
    ((hDc j).norm.pow 2) _ hl hB hHeat
  intro ε hε x hx
  let A:Amb n→L[ℝ]FixedRank n rank:=(fixedRankPullback (proj x)).comp ((fderiv ℝ (U j) x).comp (proj x))
  have hG:=regularizedLength_gradS_bound hε (hU j) A (fixedRankCovD_metric hn (hTan j) hx)
  refine (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans ?_
  change ‖A‖^2≤‖fixedRankCovariantJet (U j) x‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  exact round_opNorm_sq_le_sum_basis A

theorem lemma_9_3_fixedRank_intrinsic (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s l q:ℝ}
    (hs:0<s)(hl:0<l)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {Y:Amb n→FixedRank n rank}{g:Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank)}
    (hY:VolumeFixedRankCovariantHOne Y g):
    Integrable (fun x=>V x*‖Y x‖^2) (weighted ρ) ∧
      (∫x,V x*‖Y x‖^2∂weighted ρ)≤s*q/(1-Real.exp (-1))*
        (∫x,l⁻¹*‖Y x‖^2+‖g x‖^2∂round n):=by
  have hF:Integrable (ρ*V) (round n):=integrable_densityTimes pair hV
  have hF0:0≤ᵐ[round n] (ρ*V):=by
    filter_upwards [round_support n,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hV0] with x hx h
    exact mul_nonneg (pair.2.2.2 x hx).1.le h
  obtain ⟨hi,hB⟩:=round_positive_trace_weak_fixedRank_intrinsic hn hF hF0 hY hl (mul_nonneg hs.le hq) hHeat
  rw [weighted_integral_eq_mul pair]
  have he:(fun x=>ρ x*(V x*‖Y x‖^2))=fun x=>(ρ*V) x*‖Y x‖^2:=by funext x;change ρ x*(V x*‖Y x‖^2)=ρ x*V x*‖Y x‖^2;ring
  rw [he]
  refine ⟨(integrable_densityTimes_iff pair).mp ?_,hB⟩
  change Integrable (fun x=>ρ x*(V x*‖Y x‖^2)) (round n)
  rwa [he]
end YauGap.Paper
