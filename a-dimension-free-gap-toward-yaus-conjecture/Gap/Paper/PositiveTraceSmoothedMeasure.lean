module
public import Gap.Paper.PositiveTraceWeak
public import Gap.Selection.WeightedHeatSemigroup
public import Gap.Core.Transfer.Measurable
public import Gap.Recovery.WeakSourceHeat

@[expose] public noncomputable section
namespace YauGap.Paper
open Filter MeasureTheory Set Geometry Selection Endpoint Heat Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n:ℕ}

theorem positive_density_heat_eq (F:Amb n→ℝ)(hF:Integrable F (round n))(hPos:0≤ᵐ[round n]F)
    {t:ℝ}(ht:0<t)(x:Amb n):
    heatApply (kernel n) t F x=
      weightedHeatDensity (kernel n) ((round n).withDensity (fun y=>ENNReal.ofReal (F y))) (fun _=>1) t x:=by
  unfold heatApply weightedHeatDensity
  rw [ite_eq_right ht.ne',integral_withDensity_eq_integral_toReal_smul₀ hF.1.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hPos] with y hy
  rw [ENNReal.toReal_ofReal hy,mul_one,smul_eq_mul,mul_comm]

theorem round_heatApply_positive_semigroup_L1 (hn:0<n){r u:ℝ}(hr:0<r)(hu:0<u)
    {F:Amb n→ℝ}(hF:Integrable F (round n))(hPos:0≤ᵐ[round n]F)
    {x:Amb n}(hx:‖x‖=Real.sqrt n):
    heatApply (kernel n) r (heatApply (kernel n) u F) x=heatApply (kernel n) (r+u) F x:=by
  let σ:=(round n).withDensity (fun y=>ENNReal.ofReal (F y))
  letI:IsFiniteMeasure σ:=isFiniteMeasure_withDensity_ofReal hF.2
  have hσ:∀ᵐy∂σ,‖y‖=Real.sqrt n:=(withDensity_absolutelyContinuous _ _).ae_le (round_support n)
  have hE:heatApply (kernel n) u F=weightedHeatDensity (kernel n) σ (fun _=>1) u:=
    funext (positive_density_heat_eq F hF hPos hu)
  rw [hE,weightedHeatDensity_semigroup hn hσ hu hr continuous_const hx,←positive_density_heat_eq F hF hPos (add_pos hr hu)]

theorem positive_density_heat_joint_measurable {F:Amb n→ℝ}:
    Measurable (fun q:ℝ×Amb n=>weightedHeatDensity (kernel n)
      ((round n).withDensity (fun y=>ENNReal.ofReal (F y))) (fun _=>1) q.1 q.2):=by
  have hk:Measurable (fun q:(ℝ×Amb n)×Amb n=>kernel n q.1.1 q.1.2 q.2):=
    Transfer.kernel_measurable (measurable_fst.fst) (measurable_snd.comp measurable_fst) measurable_snd
  unfold weightedHeatDensity
  simp_rw [mul_one]
  exact hk.stronglyMeasurable.integral_prod_right'.measurable

/-- The exact M37 positive heat norm does not increase when the source
measure is heated. Works for arbitrary nonnegative L1 density, no
pointwise boundedness or L2 requirement. -/
theorem positiveHeatPrimitive_smoothed_le (hn:0<n){l u:ℝ}(hl:0<l)(hu:0<u)
    {F:Amb n→ℝ}(hF:Integrable F (round n))(hPos:0≤ᵐ[round n]F)
    {B:ℝ≥0∞}(hB:∀ᵐx∂round n,positiveHeatPrimitive n l F x≤B)
    {x:Amb n}(hx:‖x‖=Real.sqrt n):
    positiveHeatPrimitive n l (heatApply (kernel n) u F) x≤B:=by
  let σ:=(round n).withDensity (fun y=>ENNReal.ofReal (F y))
  let D(r:ℝ)(y:Amb n):=weightedHeatDensity (kernel n) σ (fun _=>1) r y
  let K y:=ENNReal.ofReal (kernel n u x y)
  let η:=volume.restrict (Ioc (0:ℝ) l)
  have hK:Measurable K:=(kernel_slice hn hu x).continuous.measurable.ennreal_ofReal
  have hD:Measurable (fun q:ℝ×Amb n=>ENNReal.ofReal (D q.1 q.2)):=
    positive_density_heat_joint_measurable.ennreal_ofReal
  have hJoint:Measurable (fun q:ℝ×Amb n=>K q.2*ENNReal.ofReal (D q.1 q.2)):=
    (hK.comp measurable_snd).mul hD
  have hEq(r:ℝ)(hr:0<r):
      ENNReal.ofReal (heatApply (kernel n) r (heatApply (kernel n) u F) x)=
        ∫⁻y,K y*ENNReal.ofReal (D r y)∂round n:=by
    rw [round_heatApply_positive_semigroup_L1 hn hr hu hF hPos hx,add_comm r u,
      ←round_heatApply_positive_semigroup_L1 hn hu hr hF hPos hx]
    have hI:Integrable (heatApply (kernel n) r F) (round n):=
      round_integrable_of_continuous (round_heatApply_smooth_integrable hn hr hF).continuous
    unfold heatApply
    rw [ite_eq_right hu.ne']
    -- Keep the inner positive heat expression folded.
    change ENNReal.ofReal (∫y,kernel n u x y*heatApply (kernel n) r F y∂round n)=_
    have hN:∀ᵐy∂round n,0≤kernel n u x y*heatApply (kernel n) r F y:=by
      filter_upwards [round_support n] with y hy
      exact mul_nonneg (kernel_positive hn hu hx hy).le (round_heat_apply_nonnegative_ae hn hr hy hPos)
    rw [ofReal_integral_eq_lintegral_ofReal (round_heat_kernel_mul_integrable hn hu x hI) hN]
    apply lintegral_congr_ae
    filter_upwards [round_support n] with y hy
    rw [ENNReal.ofReal_mul (kernel_positive hn hu hx hy).le,positive_density_heat_eq F hF hPos hr y]
  have hMass:(∫⁻y,K y∂round n)=1:=by
    unfold K
    have hi:=round_integrable_of_continuous (kernel_slice hn hu x).continuous
    rw [←ofReal_integral_eq_lintegral_ofReal hi ((round_support n).mono fun y hy=>(kernel_positive hn hu hx hy).le),
      kernel_mass hn hu hx,ENNReal.ofReal_one]
  unfold positiveHeatPrimitive
  change (∫⁻r,ENNReal.ofReal (heatApply (kernel n) r (heatApply (kernel n) u F) x)∂η)≤B
  have he:(∫⁻r,ENNReal.ofReal (heatApply (kernel n) r (heatApply (kernel n) u F) x)∂η)=
      ∫⁻r,∫⁻y,K y*ENNReal.ofReal (D r y)∂round n∂η:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hEq r hr.1
  rw [he,lintegral_lintegral_swap (μ:=η) (ν:=round n) (f:=fun r y=>K y*ENNReal.ofReal (D r y)) hJoint.aemeasurable]
  calc
    _=∫⁻y,K y*positiveHeatPrimitive n l F y∂round n:=by
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      unfold positiveHeatPrimitive
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [positive_density_heat_eq F hF hPos hr.1 y]
    _≤∫⁻y,K y*B∂round n:=lintegral_mono_ae (hB.mono fun y hy=>mul_le_mul' le_rfl hy)
    _=B:=by rw [lintegral_mul_const'' _ hK.aemeasurable,hMass,one_mul]

/-- Doubling time costs at most twice the same positive heat-norm bound,
without an L∞ assumption on the source. -/
theorem positiveHeatPrimitive_double_le (hn:0<n){l:ℝ}(hl:0<l)
    {F:Amb n→ℝ}(hF:Integrable F (round n))(hPos:0≤ᵐ[round n]F)
    {B:ℝ≥0∞}(hB:∀ᵐx∂round n,positiveHeatPrimitive n l F x≤B):
    ∀ᵐx∂round n,positiveHeatPrimitive n (2*l) F x≤2*B:=by
  filter_upwards [round_support n,hB] with x hx hBx
  let σ:=(round n).withDensity (fun y=>ENNReal.ofReal (F y))
  let f(r:ℝ):ℝ≥0∞:=ENNReal.ofReal (weightedHeatDensity (kernel n) σ (fun _=>1) r x)
  have hf:Measurable f:=positive_density_heat_joint_measurable.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
  have heq(r:ℝ)(hr:0<r):f r=ENNReal.ofReal (heatApply (kernel n) r F x):=by
    unfold f σ
    rw [positive_density_heat_eq F hF hPos hr x]
  have hSplit:(∫⁻r in Ioc (0:ℝ) (2*l),f r)=
      (∫⁻r in Ioc (0:ℝ) l,f r)+∫⁻r in Ioc l (2*l),f r:=by
    have hSet:Ioc (0:ℝ) (2*l)=Ioc (0:ℝ) l∪Ioc l (2*l):=
      (Ioc_union_Ioc_eq_Ioc hl.le (by linarith)).symm
    have hDis:Disjoint (Ioc (0:ℝ) l) (Ioc l (2*l)):=by
      rw [Set.disjoint_left]
      intro r hr₁ hr₂;exact (not_lt_of_ge hr₁.2) hr₂.1
    rw [hSet,lintegral_union measurableSet_Ioc hDis]
  have hTime : (fun r:ℝ=>r+l) ⁻¹' Ioc l (2*l)=Ioc 0 l:=by
    ext r
    simp only [mem_preimage,mem_Ioc]
    constructor
    · intro hr;exact ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    · intro hr;exact ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hShift:(∫⁻r in Ioc l (2*l),f r)=∫⁻r in Ioc (0:ℝ) l,f (r+l):=by
    have hMap:=setLIntegral_map (μ:=volume) (g:=fun r:ℝ=>r+l) (s:=Ioc l (2*l))
      measurableSet_Ioc hf (measurable_id.add_const l)
    rw [map_add_right_eq_self,hTime] at hMap
    exact hMap
  have hEquiv(a:ℝ): (∫⁻r in Ioc 0 a,f r)=positiveHeatPrimitive n a F x:=by
    unfold positiveHeatPrimitive
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact heq r hr.1
  have hHeated:(∫⁻r in Ioc 0 l,f (r+l))=positiveHeatPrimitive n l (heatApply (kernel n) l F) x:=by
    unfold positiveHeatPrimitive
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [heq (r+l) (add_pos hr.1 hl),←round_heatApply_positive_semigroup_L1 hn hr.1 hl hF hPos hx]
  rw [←hEquiv (2*l),hSplit,hEquiv l,hShift,hHeated,two_mul]
  exact add_le_add hBx (positiveHeatPrimitive_smoothed_le hn hl hl hF hPos hB hx)
end YauGap.Paper
