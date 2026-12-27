module

public import R17.ActualSmoothVariation
public import R17.ActualEndpointBVLimit
public import R136.BVAbsoluteValueBudget
public import R17.ActualGridMeshReverse
public import R17.GridPacketWitness
public import R17.MarkovGradient
public import R17.AffineNormalize

/-! ## R17.ActualEndpoint -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual fully unconditioned nonnegative BV endpoint inequality:
all Euclidean dimensions ≥2, all apertures in a compact positive
range, all positive radii, actual Lebesgue measure, actual distributional
polar derivative, and one uniform bound. -/
theorem actual_positive_aperture_BV (d:ℕ) (hd:2≤ d) (a A:ℝ) (ha:0<a) (hA:a≤ A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤ A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,(∀x,0≤ u x)→
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal (u y)) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ ENNReal.ofReal C*Gu.mass univ:=by
  cases d with
  | zero=>omega
  | succ n=>
    letI:Nonempty (Fin (n+1)):=⟨⟨0,by omega⟩⟩
    apply actual_positive_aperture_BV_after_smooth hd a A ha hA
    obtain ⟨C,hC,H⟩:=actual_smooth_symmetric_variation n hd ha hA
    exact ⟨C,hC,fun α hα hαA=>by simpa only [SmoothDyadicBandVariation,actualExhaustBand] using H α hα hαA⟩

/-- Actual signed-input BV endpoint for the conventional positive
Hardy–Littlewood operator of |u|, using the true absolute-value polar
derivative receiver. This supplies the exact external BV dependency
requested by R136 without any assumed geometric argument. -/
theorem actual_aperture_BV (d:ℕ) (hd:2≤ d) (a A:ℝ) (ha:0<a) (hA:a≤ A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤ A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal |u y|) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ ENNReal.ofReal C*Gu.mass univ:=by
  obtain ⟨C,hC,H⟩:=actual_positive_aperture_BV d hd a A ha hA
  refine ⟨C*(6*(d:ℝ)),by positivity,?_⟩
  intro α hα hαA u hu Gu
  obtain ⟨G,hG⟩:=R136.actualBV_absolute_polar_budget hu.locallyIntegrable Gu
  obtain ⟨hU,K,hK⟩:=H α hα hαA (fun x=>|u x|) hu.abs G (fun _=>abs_nonneg _)
  refine ⟨hU,K,hK.trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le,mul_assoc]
  exact mul_le_mul_right hG _

end
end R17

end

/-! ## R17.GeneralAverages -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The exact source's inward-normal segment threshold. Unlike the
smaller cutoff sufficient in the ball case, the general-body segment
hypothesis is retained at the original sqrt(d) value. -/
def generalEta (d:ℕ):ℝ:=1/(256*(d:ℝ)*Real.sqrt d)

/-- Literal averaging density; measurable everywhere bounded
representatives will later be obtained from a.e. bounded source data. -/
structure GeneralDensity (d:ℕ) (B:ℝ) where
  density:X d→ℝ
  measurable_density:Measurable density
  nonnegative:∀x,0≤ density x
  bounded:∀x,density x≤ B
  integrable_density:Integrable density volume
  mass:(∫x,density x ∂volume)=1
  supported:Function.support density⊆closedBall 0 1

/-- Genuine source convex bodies: a compact convex nonempty L, literal
interior ball of the fixed radius, unique supporting inward normal on
the frontier and the actual uniform backward segment condition. -/
structure GeneralBody (d:ℕ) (ρ δ:ℝ) where
  body:Set (X d)
  compact_body:IsCompact body
  convex_body:Convex ℝ body
  bounded_body:body⊆closedBall 0 1
  anchor:X d
  inner_ball:closedBall anchor ρ⊆body
  normal:X d→X d
  normal_unique:∀b∈frontier body,∀v:X d,‖v‖=1→
      (∀z∈body,0 ≤ @inner ℝ _ _ v (z-b))→v=normal b
  segment:∀b∈frontier body,∀w:X d,‖w‖=1→
      @inner ℝ _ _ (normal b) w≤ -generalEta d→∀t∈Set.Icc 0 δ,b-t • w∈body

structure GeneralPair (d:ℕ) (B ρ δ:ℝ) where
  L:GeneralBody d ρ δ
  κ:GeneralDensity d B

def densityLaw {B:ℝ} (κ:GeneralDensity d B):Measure (X d):=
  volume.withDensity (fun z=>ENNReal.ofReal (κ.density z))

lemma densityLaw_probability {B:ℝ} (κ:GeneralDensity d B):IsProbabilityMeasure (densityLaw κ):=by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal κ.integrable_density (Eventually.of_forall κ.nonnegative),κ.mass]
  norm_num

lemma densityLaw_ae_support {B:ℝ} (κ:GeneralDensity d B):
    ∀ᵐ z∂densityLaw κ,z∈closedBall (0:X d) 1:=by
  rw [ae_iff]
  change densityLaw κ (closedBall (0:X d) 1)ᶜ=0
  rw [densityLaw,withDensity_apply _ measurableSet_closedBall.compl]
  apply (lintegral_eq_zero_iff κ.measurable_density.ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
  have h:κ.density z=0:=by by_contra hn;exact hz (κ.supported hn)
  simp [h]

lemma densityLaw_integral {B:ℝ} (κ:GeneralDensity d B) (f:X d→ℝ):
    (∫z,f z ∂densityLaw κ)=∫z,κ.density z*f z ∂volume:=by
  let h:X d→ℝ≥0:=fun z=>(κ.density z).toNNReal
  have hm:Measurable h:=κ.measurable_density.real_toNNReal
  have he:(fun z:X d=>ENNReal.ofReal (κ.density z))=(fun z=>(h z:ℝ≥0∞)):=rfl
  rw [densityLaw,he,integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change (h z:ℝ)*f z=_
  simp [h,Real.coe_toNNReal,κ.nonnegative z]

def kernelAvg {B:ℝ} (κ:GeneralDensity d B) (g:X d→ℝ) (c:X d) (r:ℝ):ℝ:=
  ∫u,g (c+r • u) ∂densityLaw κ

lemma kernelAvg_continuous {B:ℝ} (κ:GeneralDensity d B) (g:X d→ℝ) (hg:Continuous g):
    Continuous (fun p:X d×ℝ=>kernelAvg κ g p.1 p.2):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  unfold kernelAvg
  change Continuous (fun p:X d×ℝ=>∫u,g (p.1+p.2 • u) ∂μ)
  rw [←he]
  apply continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun p:X d×ℝ=>fun u:X d=>g (p.1+p.2 • u)) _ (isCompact_closedBall _ _)
  fun_prop

lemma kernelAvg_lipschitz {B:ℝ} (κ:GeneralDensity d B) {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (r:ℝ):
    LipschitzWith K (fun c=>kernelAvg κ g c r):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  have hI:∀c:X d,Integrable (fun u=>g (c+r • u)) μ:=by
    intro c
    rw [←he]
    have hgc:=hg.continuous
    exact (show Continuous (fun u:X d=>g (c+r • u)) by fun_prop).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫u,g (x+r • u) ∂μ)-(∫u,g (y+r • u) ∂μ)|≤_
  rw [←integral_sub (hI x) (hI y),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:=integral_mono ((hI x).sub (hI y)).norm (integrable_const ((K:ℝ)*dist x y))
    (fun z=>by simpa [Real.dist_eq,Real.norm_eq_abs,dist_add_right] using hg.dist_le_mul (x+r • z) (y+r • z))
  simpa using H

def pairParam {ρ δ:ℝ} (L:GeneralBody d ρ δ) (J:Set ℝ):Set (ℝ×X d):=J×ˢL.body

def pairValue {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (g:X d→ℝ) (x:X d) (p:ℝ×X d):ℝ:=
  kernelAvg F.κ g (x-p.1 • p.2) p.1

def pairBand {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (g:X d→ℝ) (J:Set ℝ) (x:X d):ℝ:=
  sSup (pairValue F g x '' pairParam F.L J)

lemma generalBody_nonempty {ρ δ:ℝ} (L:GeneralBody d ρ δ) (hρ:0≤ρ):L.body.Nonempty:=
  ⟨L.anchor,L.inner_ball (by simpa using hρ)⟩

lemma pairValue_continuous {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) {g:X d→ℝ} (hg:Continuous g) (x:X d):
    Continuous (pairValue F g x):=(kernelAvg_continuous F.κ g hg).comp
      (show Continuous (fun p:ℝ×X d=>(x-p.1 • p.2,p.1)) by fun_prop)

lemma pairBand_ge_value {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) {g:X d→ℝ} (hg:Continuous g)
    {J:Set ℝ} (hJ:IsCompact J) (x:X d) {p:ℝ×X d} (hp:p∈pairParam F.L J):
    pairValue F g x p ≤ pairBand F g J x:=by
  apply le_csSup
  · exact (hJ.prod F.L.compact_body).bddAbove_image (pairValue_continuous F hg x).continuousOn
  · exact ⟨p,hp,rfl⟩

lemma pairBand_exists_maximizer {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (x:X d):
    ∃p∈pairParam F.L J,pairBand F g J x=pairValue F g x p:=by
  have hP:(pairParam F.L J).Nonempty:=hJn.prod (generalBody_nonempty F.L hρ)
  obtain ⟨p,hp,hmax⟩:=(hJ.prod F.L.compact_body).exists_isMaxOn hP (pairValue_continuous F hg x).continuousOn
  refine ⟨p,hp,le_antisymm ?_ (pairBand_ge_value F hg hJ x hp)⟩
  apply csSup_le (hP.image _)
  rintro t ⟨q,hq,rfl⟩
  exact hmax hq

lemma pairBand_lipschitz {B ρ δ:ℝ} (F:GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty):
    LipschitzWith K (pairBand F g J):=by
  have H:∀x y:X d,pairBand F g J x-pairBand F g J y≤(K:ℝ)*dist x y:=by
    intro x y
    obtain ⟨p,hp,he⟩:=pairBand_exists_maximizer F hρ hg.continuous hJ hJn x
    have hY:=pairBand_ge_value F hg.continuous hJ y hp
    have hL:|pairValue F g x p-pairValue F g y p|≤(K:ℝ)*dist x y:=by
      simpa [pairValue,Real.dist_eq,dist_sub_right] using
        (kernelAvg_lipschitz F.κ hg p.1).dist_le_mul (x-p.1 • p.2) (y-p.1 • p.2)
    linarith [he,(le_abs_self _).trans hL]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_le.mpr
  have H':=H y x
  rw [dist_comm y x] at H'
  exact ⟨by linarith [H'],H x y⟩

variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

def generalFiniteBand {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ) (g:X d→ℝ) (J:Set ℝ):X d→ℝ:=
  finiteMaximum univ (fun i=>pairBand (F i) g J)

lemma generalFiniteBand_ge_value {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (i:I) (x:X d)
    {p:ℝ×X d} (hp:p∈pairParam (F i).L J):
    pairValue (F i) g x p ≤ generalFiniteBand F g J x:=
  (pairBand_ge_value _ hg hJ x hp).trans (finiteMaximum_ge (fun j=>pairBand (F j) g J) x (mem_univ i))

lemma generalFiniteBand_exists_maximizer {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (x:X d):
    ∃i:I,∃p∈pairParam (F i).L J,generalFiniteBand F g J x=pairValue (F i) g x p:=by
  obtain ⟨i,_,he⟩:=finiteMaximum_exists_active Finset.univ_nonempty (fun i=>pairBand (F i) g J) x
  obtain ⟨p,hp,he'⟩:=pairBand_exists_maximizer (F i) hρ hg hJ hJn x
  exact ⟨i,p,hp,he.trans he'⟩

lemma generalFiniteBand_lipschitz {B ρ δ:ℝ} (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty):
    LipschitzWith K (generalFiniteBand F g J):=
  finiteMaximum_lipschitz Finset.univ_nonempty (fun i _=>pairBand_lipschitz (F i) hρ hg hJ hJn)

end
end R17

end

/-! ## R17.GeneralAverageDerivative -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B:ℝ}

def kernelAvgDerivative (κ:GeneralDensity d B) (g:X d→ℝ) (c:X d) (r:ℝ):X d→L[ℝ]ℝ:=
  ∫u,fderiv ℝ g (c+r • u) ∂densityLaw κ

lemma kernelDerivative_integrable (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ):
    Integrable (fun u=>fderiv ℝ g (c+r • u)) (densityLaw κ):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  change Integrable _ μ
  rw [←he]
  exact ((hg.continuous_fderiv (by norm_num)).comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma kernelAvgDerivative_apply (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ) (v:X d):
    kernelAvgDerivative κ g c r v=∫u,fderiv ℝ g (c+r • u) v ∂densityLaw κ:=by
  rw [kernelAvgDerivative,ContinuousLinearMap.integral_apply (kernelDerivative_integrable κ hg c r)]

/-- Actual Bochner center differentiation for arbitrary measurable
bounded probability densities. No derivative of the density is used. -/
theorem kernelAvg_hasFDerivAt (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (c:X d) (r:ℝ):
    HasFDerivAt (fun x=>kernelAvg κ g x r) (kernelAvgDerivative κ g c r) c:=by
  obtain ⟨C,hC,hbound⟩:=contDiff_derivative_bounded hg hS
  obtain ⟨T,hT⟩:=hS.exists_bound_of_continuous hg.continuous
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  let F:=fun x u:X d=>g (x+r • u)
  let F':=fun x u:X d=>fderiv ℝ g (x+r • u)
  have hder:∀x u,HasFDerivAt (fun z=>F z u) (F' x u) x:=by
    intro x u
    simpa [F,F',ContinuousLinearMap.comp_id,Function.comp_def] using (hg.differentiable (by norm_num) (x+r • u)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (r • u))
  change HasFDerivAt (fun x=>∫u,F x u ∂μ) (∫u,F' c u ∂μ) c
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F':=F') (s:=ball c 1) (bound:=fun _=>C) (ball_mem_nhds c one_pos)
  · exact Eventually.of_forall fun x=>(hg.continuous.comp (show Continuous (fun u:X d=>x+r • u) by fun_prop)).aestronglyMeasurable
  · exact (integrable_const T).mono' (hg.continuous.comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u=>hT _)
  · exact ((hg.continuous_fderiv (by norm_num)).comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun u x _=>hbound _
  · exact integrable_const C
  · exact Eventually.of_forall fun u x _=>hder x u

lemma continuous_kernelAvgDerivative (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (r:ℝ):
    Continuous (fun c=>kernelAvgDerivative κ g c r):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  unfold kernelAvgDerivative
  change Continuous (fun c:X d=>∫u,fderiv ℝ g (c+r • u) ∂μ)
  rw [←he]
  apply continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun c:X d=>fun u:X d=>fderiv ℝ g (c+r • u)) _ (isCompact_closedBall _ _)
  exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)

lemma kernelAvgDerivative_bound (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    {C:ℝ} (hC:0≤ C) (hb:∀y,‖fderiv ℝ g y‖≤ C)
    (c v:X d) (r:ℝ):
    ‖kernelAvgDerivative κ g c r v‖≤ C*‖v‖:=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  rw [kernelAvgDerivative_apply κ hg]
  change ‖∫u,fderiv ℝ g (c+r • u) v ∂μ‖≤_
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun u=>fderiv ℝ g (c+r • u) v) μ:=(kernelDerivative_integrable κ hg c r).apply_continuousLinearMap v
  have H:=integral_mono hI.norm (integrable_const (C*‖v‖))
    (fun u=>((fderiv ℝ g (c+r • u)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  simpa using H

theorem kernelAvg_move_FTC (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (c v:X d) (r t:ℝ):
    kernelAvg κ g (c+t • v) r-kernelAvg κ g c r=
      intervalIntegral (fun l:ℝ=>kernelAvgDerivative κ g (c+l • v) r v) 0 t volume:=by
  let F:=fun l:ℝ=>kernelAvg κ g (c+l • v) r
  let F':=fun l:ℝ=>kernelAvgDerivative κ g (c+l • v) r v
  have hd:∀l,HasDerivAt F (F' l) l:=by
    intro l
    have hp:HasDerivAt (fun z:ℝ=>c+z • v) v l:=by simpa using ((hasDerivAt_id l).smul_const v).const_add c
    exact (kernelAvg_hasFDerivAt κ hg hS (c+l • v) r).comp_hasDerivAt l hp
  have hc:Continuous F':=((continuous_kernelAvgDerivative κ hg r).comp (by fun_prop)).clm_apply continuous_const
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hc.intervalIntegrable 0 t)
  simpa [F,F'] using H.symm

def scaledDensity (κ:GeneralDensity d B) (r:ℝ) (z:X d):ℝ:=(r^d)⁻¹*κ.density (r⁻¹ • z)

lemma scaledDensity_measurable (κ:GeneralDensity d B) (r:ℝ):Measurable (scaledDensity κ r):=
  measurable_const.mul (κ.measurable_density.comp (show Measurable (fun z:X d=>r⁻¹ • z) by fun_prop))

lemma scaledDensity_nonneg (κ:GeneralDensity d B) {r:ℝ} (hr:0<r) (z:X d):
    0 ≤ scaledDensity κ r z:=mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (κ.nonnegative _)

lemma scaledDensity_bound_one (κ:GeneralDensity d B) {r:ℝ} (hr:1≤ r) (z:X d):
    ‖scaledDensity κ r z‖ ≤ B:=by
  have hp:0<r:=one_pos.trans_le hr
  have hB:0≤ B:=(κ.nonnegative z).trans (κ.bounded z)
  rw [Real.norm_of_nonneg (scaledDensity_nonneg κ hp z)]
  unfold scaledDensity
  have H:(r^d)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  exact (mul_le_mul H (κ.bounded _) (κ.nonnegative _) zero_le_one).trans_eq (one_mul _)

lemma scaledDensity_support (κ:GeneralDensity d B) {r:ℝ} (hr:0<r):
    Function.support (scaledDensity κ r)⊆closedBall 0 r:=by
  intro z hz
  have H:κ.density (r⁻¹ • z)≠0:=fun hn=>hz (by simp [scaledDensity,hn])
  have H':‖r⁻¹ • z‖≤1:=by simpa using κ.supported H
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←div_eq_inv_mul,div_le_iff₀ hr,one_mul] at H'
  simpa using H'

/-- Exact physical density pairing for any real input. -/
theorem kernelAvg_density (κ:GeneralDensity d B) (f:X d→ℝ) (c:X d) {r:ℝ} (hr:0<r):
    kernelAvg κ f c r=∫y,f y*scaledDensity κ r (y-c) ∂volume:=by
  unfold kernelAvg
  rw [densityLaw_integral]
  let F:=fun z:X d=>κ.density z*f (c+r • z)
  have H:=scaled_translate_integral F hr c
  have he:∀y:X d,(r^d)⁻¹*F (r⁻¹ • (y-c))=f y*scaledDensity κ r (y-c):=by
    intro y
    unfold F scaledDensity
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,show c+(y-c)=y by abel]
    ring
  simp_rw [he] at H
  exact H.symm

lemma kernelAvgDerivative_density (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c v:X d) {r:ℝ} (hr:0<r):
    kernelAvgDerivative κ g c r v=∫y,fderiv ℝ g y v*scaledDensity κ r (y-c) ∂volume:=by
  rw [kernelAvgDerivative_apply κ hg]
  exact kernelAvg_density κ (fun y=>fderiv ℝ g y v) c hr

end
end R17

end

/-! ## R17.GeneralMovingTerm -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)] {B:ℝ}

/-- Kernel of one literal directional term in the moving-centre average. -/
def generalMovingTerm (k:GeneralDensity d B) (f:X d→ℝ) (c w b:X d) (r ε t:ℝ) (y:X d):ℝ :=
  sweptKernel f (fun s=>scaledDensity k r (s-c)) ε (-w-ε • b) y t

/-- This theorem exactly rewrites a true directional swept kernel paired
with a spatial gradient into the actual weighted moving-center derivative
integral, including both orders of integration and the ball normalization.
It is the Fubini bridge necessary for source §3. -/
theorem generalMovingTerm_pair (k:GeneralDensity d B) {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) {r t ε:ℝ} (hr1:1≤ r) (ht:0≤ t) :
    (∫ y, fderiv ℝ g y u*generalMovingTerm k f c w b r ε t y ∂volume) =
      ∫ z,f z*intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g
        (c+l • velocity w b ε z) r u) 0 t volume ∂volume := by
  have hr:0<r:=one_pos.trans_le hr1
  let H:X d→ℝ:=fun y=>fderiv ℝ g y u
  have hHc:Continuous H := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hH:Integrable H volume:=hHc.integrable_of_hasCompactSupport (hS.fderiv_apply (𝕜:=ℝ) u)
  have hHm:=hHc.measurable
  let κ:X d→ℝ:=fun s=>scaledDensity k r (s-c)
  have hκ:Measurable κ := (scaledDensity_measurable k r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hB:0≤ B:=(k.nonnegative 0).trans (k.bounded 0)
  have hKb:∀y,‖κ y‖≤ B := fun y=>scaledDensity_bound_one k hr1 (y-c)
  change (∫ y,H y*sweptKernel f κ ε (-w-ε • b) y t ∂volume)=_
  rw [sweptKernel_pair_swap hf hfm hH hHm hκ hB hKb]
  have heq (l:ℝ) (z:X d):
      (∫ y,H y*κ (y+l • (-w-ε • b)+(ε*l) • z) ∂volume) =
      kernelAvgDerivative k g (c+l • velocity w b ε z) r u := by
    rw [kernelAvgDerivative_density k hg (c+l • velocity w b ε z) u hr]
    apply integral_congr_ae (Eventually.of_forall _)
    intro y
    change H y*scaledDensity k r (y+l • (-w-ε • b)+(ε*l) • z-c)=_
    have htEq:y+l • (-w-ε • b)+(ε*l) • z-c=
        y-(c+l • velocity w b ε z):=by
      unfold velocity
      simp only [smul_sub,smul_neg,smul_add,smul_smul]
      rw [mul_comm ε l]
      abel
    rw [htEq]
  simp_rw [heq]
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:ℝ×X d→ℝ:=fun p=>kernelAvgDerivative k g (c+p.1 • velocity w b ε p.2) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_kernelAvgDerivative k hg r).comp
      (show Continuous (fun p:ℝ×X d=>c+p.1 • velocity w b ε p.2) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤ C*‖u‖:=fun p=>kernelAvgDerivative_bound k hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=μ) (ν:=volume)
    h1 hf measurable_const hfm hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:ℝ×X d=>f p.2*D p) (μ.prod volume) := by
    simpa only [one_mul] using hi
  change (∫ l,∫ z,f z*D (l,z) ∂volume ∂μ)=_
  rw [integral_integral_swap hi']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (∫ l in Ioc 0 t, f z*kernelAvgDerivative k g (c+l • velocity w b ε z) r u ∂volume)=
      f z*intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g (c+l • velocity w b ε z) r u) 0 t volume
  rw [intervalIntegral.integral_of_le ht,←integral_const_mul]

end
end R17

end

/-! ## R17.GeneralMovingTermBounds -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ} [Nonempty (Fin d)] {B:ℝ}

theorem generalMovingTerm_nonneg (k:GeneralDensity d B) {f:X d→ℝ} (hf:∀z,0≤ f z)
    (c w b y:X d) {r:ℝ} (hr:0<r) (ε t:ℝ):
    0≤ generalMovingTerm k f c w b r ε t y := by
  unfold generalMovingTerm sweptKernel
  apply integral_nonneg
  intro l
  unfold centerKernel
  exact integral_nonneg (fun z=>mul_nonneg (hf z) (scaledDensity_nonneg k hr _))

/-- A single genuine spatial term has bounded size and a square-root
Hölder modulus with explicit, uniformly controllable constants. -/
theorem generalMovingTerm_uniform (k:GeneralDensity d B) {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R)
    (c w b:X d) {r ε t:ℝ} (hr:1≤ r) (he:0<ε) (ht:0≤ t) (ht1:t≤1)
    (hfn:∀z,0≤ f z) {M:ℝ} (hM:0≤ M) (hMass:(∫z,f z ∂volume)≤ M) :
    (∀y:X d,0≤ generalMovingTerm k f c w b r ε t y ∧
      generalMovingTerm k f c w b r ε t y≤ B*M) ∧
    (∀y y':X d,|generalMovingTerm k f c w b r ε t y-generalMovingTerm k f c w b r ε t y'|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt (dist y y')) := by
  let κ:X d→ℝ:=fun s=>scaledDensity k r (s-c)
  have hB:0≤ B:=(k.nonnegative 0).trans (k.bounded 0)
  have hκ:Measurable κ:=(scaledDensity_measurable k r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hk:∀s,‖κ s‖≤ B:=fun s=>scaledDensity_bound_one k hr (s-c)
  have hi:Integrable f volume:=hf.continuous.integrable_of_hasCompactSupport hS
  have hnorm : (∫z,‖f z‖ ∂volume)≤ M:=by
    simpa only [Real.norm_of_nonneg,hfn] using hMass
  change (∀y:X d,0≤ generalMovingTerm k f c w b r ε t y ∧
      generalMovingTerm k f c w b r ε t y≤ B*M) ∧ _
  constructor
  · intro y
    refine ⟨generalMovingTerm_nonneg k hfn c w b y (one_pos.trans_le hr) ε t,?_⟩
    unfold generalMovingTerm sweptKernel
    have hI:=sweptKernel_integrable hi hf.continuous.measurable hκ hB hk ε (-w-ε • b) y t
    have hm := setIntegral_mono_on hI (integrableOn_const (C:=B*M) measure_Ioc_lt_top.ne)
      measurableSet_Ioc (fun l _ => (le_abs_self _).trans (
        (centerKernel_abs_le hi hκ hB hk (ε*l) _).trans (mul_le_mul_of_nonneg_left hnorm hB)))
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith:0≤ t-0),
      sub_zero,smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg hB hM) ht1)
  · intro y y'
    have H:=sweptKernel_half_holder_explicit hf hS hκ hB hk he R hR
      (-w-ε • b) y' (y-y') ht ht1
    rw [show y'+(y-y')=y by abel,←dist_eq_norm] at H
    exact H

/-- The literal swept term lives in the bounded neighborhood of the
initial center. This is the support gate needed to use the local density
decompositions rather than a global signed input. -/
theorem generalMovingTerm_support (k:GeneralDensity d B) {f:X d→ℝ}
    (c w b:X d) {ρ r t ε:ℝ} (hρ:0≤ρ) (hr:0<r) (ht:0≤ t) (he:0≤ε)
    (hS:Function.support f⊆closedBall (0:X d) ρ):
    Function.support (generalMovingTerm k f c w b r ε t) ⊆
      closedBall c (r+t*(‖w‖+ε*(‖b‖+ρ))) := by
  intro y hy
  by_contra hy'
  have hfar : r+t*(‖w‖+ε*(‖b‖+ρ))<‖y-c‖ := by
    apply lt_of_not_ge
    intro H
    exact hy' (by simpa [mem_closedBall,dist_eq_norm] using H)
  have hz : (generalMovingTerm k f c w b r ε t y)=0 := by
    unfold generalMovingTerm sweptKernel
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro l hl
    unfold centerKernel
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases h:f z=0
    · simp [h]
    · have hnorm:‖z‖≤ρ:=by simpa using hS h
      have hl0:0≤ l:=hl.1.le
      have hv:‖velocity w b ε z‖≤‖w‖+ε*(‖b‖+ρ) := by
        unfold velocity
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_of_nonneg he]
        have H:‖b-z‖≤‖b‖+ρ:=(norm_sub_le _ _).trans (add_le_add_right hnorm _)
        linarith [mul_le_mul_of_nonneg_left H he]
      have hEq:y+l • (-w-ε • b)+(ε*l) • z-c=y-(c+l • velocity w b ε z):=by
        unfold velocity
        simp only [smul_sub,smul_neg,smul_add,smul_smul]
        rw [mul_comm ε l]
        abel
      have hnot : (y+l • (-w-ε • b)+(ε*l) • z-c)∉closedBall (0:X d) r:=by
        rw [hEq,mem_closedBall,dist_zero_right]
        intro hh
        have htri : ‖y-c‖≤‖y-(c+l • velocity w b ε z)‖+‖l • velocity w b ε z‖ := by
          have H:=norm_add_le (y-(c+l • velocity w b ε z)) (l • velocity w b ε z)
          rw [show y-(c+l • velocity w b ε z)+l • velocity w b ε z=y-c by abel] at H
          exact H
        rw [norm_smul,Real.norm_of_nonneg hl0] at htri
        have hb1 := mul_le_mul_of_nonneg_left hv hl0
        have hb2 := mul_le_mul_of_nonneg_right hl.2
          (add_nonneg (norm_nonneg w) (mul_nonneg he (add_nonneg (norm_nonneg b) hρ)))
        linarith
      change f z*scaledDensity k r (y+l • (-w-ε • b)+(ε*l) • z-c)=0
      have hz0:scaledDensity k r (y+l • (-w-ε • b)+(ε*l) • z-c)=0:=by
        by_contra hn;exact hnot (scaledDensity_support k hr hn)
      rw [hz0,mul_zero]
  exact hy hz

end
end R17

end

/-! ## R17.GeneralCenterAveraging -/

@[expose] public section
namespace R17
open MeasureTheory Metric Set Real Filter
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

/-- Convexity itself, not a ball surrogate, gives the moving endpoint. -/
lemma general_center_endpoint (L:GeneralBody d ρ δ)
    {b z:X d} (hb:b∈L.body) (hz:z∈L.body)
    {r t ε:ℝ} (hr:0<r) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r):
    (1-t*ε/r) • b+(t*ε/r) • z ∈ L.body:=by
  have ha:0≤ t*ε/r:=div_nonneg (mul_nonneg ht he) hr.le
  have hab:t*ε/r≤1:=(div_le_iff₀ hr).mpr (by simpa using hle)
  exact L.convex_body hb hz (by linarith) ha (by ring)

theorem general_band_move_one_velocity (F:I→GeneralPair d B ρ δ)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {r t ε:ℝ}
    (hr:0<r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    (i:I) {x b w z:X d} (hb:b∈(F i).L.body) (hz:(F i).L.anchor+z∈(F i).L.body)
    (hm:generalFiniteBand F g J x=kernelAvg (F i).κ g (x-r • b) r):
    (intervalIntegral (fun l : ℝ=>kernelAvgDerivative (F i).κ g
        ((x-r • b)+l • velocity w (b-(F i).L.anchor) ε z) r (velocity w (b-(F i).L.anchor) ε z)) 0 t volume)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
  rw [←kernelAvg_move_FTC (F i).κ hg hS,←hm]
  apply sub_le_sub_right
  let z':=(1-t*ε/r) • b+(t*ε/r) • ((F i).L.anchor+z)
  have hz':z'∈(F i).L.body:=general_center_endpoint (F i).L hb hz hr ht he hle
  have H := generalFiniteBand_ge_value F hg.continuous hJ i (x+t • w) (p:=(r,z')) ⟨hrJ,hz'⟩
  have hCalc:r*(t*ε/r)=t*ε:=by field_simp [hr.ne']
  have hh : x+t • w-r • z'=(x-r • b)+t • velocity w (b-(F i).L.anchor) ε z:=by
    unfold z' velocity
    simp only [smul_add,smul_smul,hCalc]
    have heq:r*(1-t*ε/r)=r-t*ε:=by linarith [hCalc, mul_sub r 1 (t*ε/r)]
    rw [heq]
    module
  simpa only [pairValue,hh] using H

lemma kernelAvg_abs_le (k:GeneralDensity d B) {g:X d→ℝ} (hg:Continuous g)
    {T:ℝ} (hT:∀y,‖g y‖≤ T) (c:X d) (r:ℝ):
    |kernelAvg k g c r|≤ T:=by
  let μ:=densityLaw k
  letI:IsProbabilityMeasure μ:=densityLaw_probability k
  unfold kernelAvg
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hf:Integrable (fun u=>g (c+r • u)) μ:=
    (integrable_const T).mono' (hg.comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u=>hT _)
  simpa using integral_mono hf.norm (integrable_const T) (fun u=>hT (c+r • u))

/-- True bump probability over the actual interior anchor's ball. -/
theorem general_band_move_bump (F:I→GeneralPair d B ρ δ) {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J)
    {r t ε:ℝ} (hr:0<r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    (i:I) {x b w:X d} (hb:b∈(F i).L.body) (hρ:0<ρ)
    (hm:generalFiniteBand F g J x=kernelAvg (F i).κ g (x-r • b) r):
    (∫ z,normalizedBump ρ z*
      intervalIntegral (fun l:ℝ=>kernelAvgDerivative (F i).κ g
        ((x-r • b)+l • velocity w (b-(F i).L.anchor) ε z) r
        (velocity w (b-(F i).L.anchor) ε z)) 0 t volume ∂volume)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
  let k:=(F i).κ
  let b0:=b-(F i).L.anchor
  let c:=x-r • b
  let ν:=bumpLaw d ρ
  letI:IsProbabilityMeasure ν:=bumpLaw_probability hρ
  have H : (fun z:X d=>intervalIntegral (fun l : ℝ=>kernelAvgDerivative k g
      (c+l • velocity w b0 ε z) r (velocity w b0 ε z)) 0 t volume) =
    fun z=>kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r:=by
    funext z
    exact (kernelAvg_move_FTC k hg hS c (velocity w b0 ε z) r t).symm
  obtain ⟨T,hT⟩:=hS.exists_bound_of_continuous hg.continuous
  have hAvg (y:X d):|kernelAvg k g y r|≤ T:=kernelAvg_abs_le k hg.continuous hT y r
  have hC : Continuous (fun z:X d=>kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r):=by
    apply Continuous.sub _ continuous_const
    exact (kernelAvg_continuous k g hg.continuous).comp
      (show Continuous (fun z:X d=>(c+t • velocity w b0 ε z,r)) by unfold velocity;fun_prop)
  have hI : Integrable (fun z:X d=>kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r) ν:=by
    apply (integrable_const (2*T)).mono' hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hAvg (c+t • velocity w b0 ε z),hAvg c])
  have hmon:∀ᵐ z ∂ν,kernelAvg k g (c+t • velocity w b0 ε z) r-kernelAvg k g c r≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) hρ] with z hz
    have hmem:(F i).L.anchor+z∈(F i).L.body:=(F i).L.inner_ball (by
      rw [mem_closedBall,dist_eq_norm,add_comm,add_sub_cancel_right]
      exact (show ‖z‖<ρ by simpa using hz).le)
    rw [kernelAvg_move_FTC k hg hS]
    exact general_band_move_one_velocity F hg hS hJ hr hrJ ht he hle i hb hmem hm
  have hprob := integral_mono_ae hI (integrable_const _) hmon
  have H' : (∫z,intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g
      (c+l • velocity w b0 ε z) r (velocity w b0 ε z)) 0 t volume ∂ν)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x:=by
    rw [H]
    simpa [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one] using hprob
  unfold ν at H'
  rw [bumpLaw_integral hρ] at H'
  exact H'
end
end R17

end

/-! ## R17.GeneralBandSweep -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}

lemma general_weighted_direction_interval_integrable (k:GeneralDensity d B) {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) (r ε:ℝ) {t:ℝ} (ht:0≤ t):
    Integrable (fun z=>f z*intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g
      (c+l • velocity w b ε z) r u) 0 t volume) volume := by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d×ℝ→ℝ:=fun p=>kernelAvgDerivative k g
    (c+p.2 • velocity w b ε p.1) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_kernelAvgDerivative k hg r).comp
      (show Continuous (fun p:X d×ℝ=>c+p.2 • velocity w b ε p.1) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤ C*‖u‖:=fun p=>kernelAvgDerivative_bound k hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=volume) (ν:=μ)
    hf h1 hfm measurable_const hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:X d×ℝ=>f p.1*D p) (volume.prod μ) := by
    simpa only [mul_one] using hi
  have H:=hi'.integral_prod_left
  have he : (fun z=>∫ l,f z*D (z,l) ∂μ) =
      fun z=>f z*intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g (c+l • velocity w b ε z) r u) 0 t volume := by
    funext z
    rw [integral_const_mul,intervalIntegral.integral_of_le ht]
  rw [he] at H
  exact H

/-- Actual moving-center derivative expanded over a finite family of
directional terms, paired with their true swept kernels. The geometric
direction representation on the support is the only input, and no
estimate on the original maximal gradient is assumed. -/
theorem general_band_move_swept_decomposition {ι I:Type*} [Fintype ι]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (F:I→GeneralPair d B ρ δ) (idx:I)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) {r ε t:ℝ}
    (hr1:1≤ r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w:X d} (hb:b∈(F idx).L.body) (hρ:0<ρ)
    (hm:generalFiniteBand F g J x=kernelAvg (F idx).κ g (x-r • b) r)
    (u:ι→X d) (A f:ι→X d→ℝ)
    (hrep:∀ z∈ball (0:X d) ρ, velocity w (b-(F idx).L.anchor) ε z=∑ i,A i z • u i)
    (hf:∀i,Integrable (f i) volume) (hfm:∀i,Measurable (f i))
    (hf_eq:∀i z,f i z=normalizedBump ρ z*A i z) :
    (∑ i,∫ y, fderiv ℝ g y (u i)*generalMovingTerm (F idx).κ (f i) (x-r • b) w (b-(F idx).L.anchor) r ε t y ∂volume)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x := by
  let c:=x-r • b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d→ℝ→(X d→L[ℝ]ℝ):=fun z l=>kernelAvgDerivative (F idx).κ g (c+l • velocity w (b-(F idx).L.anchor) ε z) r
  have hband:=general_band_move_bump F hg hS hJ (one_pos.trans_le hr1) hrJ ht he hle idx hb hρ (w:=w) hm
  have hψ:=normalizedBump_properties (d:=d) hρ
  have hFi (i:ι) : Integrable (fun z=>f i z*
      intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) volume :=
    general_weighted_direction_interval_integrable (F idx).κ hg hS (hf i) (hfm i) c w (b-(F idx).L.anchor) (u i) r ε ht
  have hEq : (fun z=>normalizedBump ρ z*intervalIntegral (fun l:ℝ=>D z l (velocity w (b-(F idx).L.anchor) ε z)) 0 t volume)=
      (fun z=>∑ i,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) := by
    funext z
    by_cases hz:normalizedBump ρ z=0
    · simp [hf_eq,hz]
    · have hz' := hψ.2.2.2.2.1 hz
      have hrp := hrep z hz'
      have hI (i:ι):Integrable (fun l:ℝ=>D z l (u i)) μ := by
        have hc : Continuous (fun l:ℝ=>D z l (u i)) :=
          ((continuous_kernelAvgDerivative (F idx).κ hg r).comp (show Continuous
            (fun l:ℝ=>c+l • velocity w (b-(F idx).L.anchor) ε z) by fun_prop)).clm_apply continuous_const
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Set.Ioc_subset_Icc_self
      have hDrep : (fun l:ℝ=>D z l (velocity w (b-(F idx).L.anchor) ε z)) =
          (fun l:ℝ=>∑ i,A i z*D z l (u i)) := by
        funext l
        rw [hrp,map_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_smul,smul_eq_mul]
      rw [hDrep,intervalIntegral.integral_of_le ht,integral_finsetSum _ (fun i _=>(hI i).const_mul (A i z)),
        mul_sum]
      simp_rw [integral_const_mul,hf_eq,intervalIntegral.integral_of_le ht,mul_assoc]
      rfl
  have hPair : (∑ i,∫ y, fderiv ℝ g y (u i)*generalMovingTerm (F idx).κ (f i) (x-r • b) w (b-(F idx).L.anchor) r ε t y ∂volume) =
      ∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume := by
    apply sum_congr rfl
    intro i hi
    exact generalMovingTerm_pair (F idx).κ hg hS (hf i) (hfm i) c w (b-(F idx).L.anchor) (u i) hr1 ht
  rw [hPair]
  have hsumSwap := integral_finsetSum (s:=(univ:Finset ι)) (fun i _=>hFi i)
  change (∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume)≤_
  rw [←hsumSwap,←hEq]
  exact hband

end
end R17

end

/-! ## R17.GeneralUniformDrop -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {d:ℕ} [Nonempty (Fin d)]
/-- Uniform version of the actual moving-center pointwise drop, across
all apertures in a fixed compact positive interval [a,A]. The explicit
kernel support and normalization constant depend only on a,A,ρ,ε,D,d. -/
theorem general_band_drop (hd:2≤ d) {B ρ δ ε D:ℝ}
    (hB:0≤ B) (hρ:0<ρ)
    (he:0<ε) (he1:ε≤1) (hbudget:ε*(2+ρ)≤1/(32*(d:ℝ)))
    (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι I:Type} [Fintype ι] [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair d B ρ δ) (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤ t) (ht1:t≤1)
      (σ:ConeIndex d→X d→ℝ) (β:ConeIndex d→ι→X d→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (hσn:∀j y,0≤σ j y) (hσI:∀j,Integrable (σ j) volume)
      (hdecomp:∀j,∀y∈closedBall x 6,
        fderiv ℝ g y (coneVec e i0 j)=σ j y+∑i,β j i y),
      generalFiniteBand F g J x-generalFiniteBand F g J (x+t • w)≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤ Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L:ℝ:= B*C0*(1+ε⁻¹)
  let C:ℝ:=max (B*2) (L*Real.sqrt D)
  have hC0:0≤ C0:=(show (0:ℝ)≤4 by norm_num).trans (le_max_right _ _)
  have hL:0≤ L:=mul_nonneg (mul_nonneg hB hC0) (by positivity)
  have hC:0≤ C:=(mul_nonneg hB (by norm_num)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι I _ _ _ _ F g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 σ β E hσn hσI hdecomp
  obtain ⟨idx,par,hpar,hm⟩:=generalFiniteBand_exists_maximizer F hρ.le hg.continuous hJ hJn x
  let r:=par.1
  let b:=par.2
  let b0:=b-(F idx).L.anchor
  let c:=x-r • b
  have hr1:1≤ r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0<r:=one_pos.trans_le hr1
  have hb:‖b‖≤1:=by simpa using (F idx).L.bounded_body hpar.2
  have ha':‖(F idx).L.anchor‖≤1:=by
    have hmem:(F idx).L.anchor∈(F idx).L.body:=(F idx).L.inner_ball (by simpa using hρ.le)
    simpa using (F idx).L.bounded_body hmem
  have hb0:‖b0‖≤2:=(norm_sub_le _ _).trans (by linarith)
  have hle:t*ε≤ r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b0 ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b0 eN)
    have heN : (eN:ℝ)=ε := rfl
    simpa only [co,heN,one_mul,Function.comp_def] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤ co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose hb0
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b0 ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b0 ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤ f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤ C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>generalMovingTerm (F idx).κ (f j) c w b0 r ε t
  have hTprops (j:ConeIndex d) :=
    generalMovingTerm_uniform (F idx).κ (hfl j) (hS j) ρ (hts j) c w b0 hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤ T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤ B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤ L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    dsimp [L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x 6:=by
    have H:=generalMovingTerm_support (F idx).κ c w b0 hρ.le hr ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤ r+t*(‖w‖+ε*(‖b0‖+ρ)):=h1
    have hc:dist c x≤2:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_mul hr2 hb (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hbudget':ε*(‖b0‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_left hb0 _) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b0‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤6
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d):
      -(C*∑ i,errorCost (E j i))≤∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    local_density_error_lower (β j) (E j) hD hL (mul_nonneg hB (by norm_num))
      (sweptKernel_measurable (hfm j) ((scaledDensity_measurable (F idx).κ r).comp (by fun_prop : Measurable (fun y:X d=>y-c))) ε (-w-ε • b0) t)
      (hTb j) (hTh j) (hTn j) (hσn j) (hσI j) (hTs j) (hdecomp j)
  have hSum:=sum_le_sum (s:=(univ:Finset (ConeIndex d))) (fun j _=>hpair j)
  rw [sum_neg_distrib,←mul_sum] at hSum
  have hm' : generalFiniteBand F g J x=kernelAvg (F idx).κ g c r:=hm
  have hMove:=general_band_move_swept_decomposition F idx hg hgS hJ hr1 hpar.1 ht he.le hle hpar.2 hρ
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

end
end R17

end

/-! ## R17.GeneralBodyOrder -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

lemma generalBody_support_boundary (L:GeneralBody d ρ δ) {p b:X d}
    (hp:p≠0) (hb:b∈L.body) (hs:∀z∈L.body,0 ≤ @inner ℝ _ _ p (z-b)):
    b∈frontier L.body:=by
  rw [frontier, L.compact_body.isClosed.closure_eq]
  refine ⟨hb,?_⟩
  intro hi
  have hN:L.body∈𝓝 b:=mem_interior_iff_mem_nhds.mp hi
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hN
  have hn:0<‖p‖:=norm_pos_iff.mpr hp
  let z:=b-(ε/(2*‖p‖)) • p
  have hzdist:dist z b=ε/2:=by
    rw [dist_eq_norm,show z-b= -(ε/(2*‖p‖)) • p by dsimp [z];module,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0≤ε/(2*‖p‖))]
    field_simp [hn.ne'] <;> ring
  have hz:z ∈ L.body:=hball (by rw [mem_ball,hzdist];linarith)
  have h:=hs z hz
  rw [show z-b= -(ε/(2*‖p‖)) • p by dsimp [z];module,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  have hneg:0<ε/(2*‖p‖)*‖p‖^2:=by positivity
  linarith

/-- Exact inward normal is obtained from the maximizing receiver body;
the source segment condition is subsequently applied at its original eta. -/
theorem generalFiniteBand_back_order (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {r0:ℝ} (hr0:0<r0) (hJr:∀r∈J,r0≤ r) (hδ:0≤δ)
    {x p w:X d} (hd:HasGradientAt (generalFiniteBand F g J) p x)
    (hp:p≠0) (hw:‖w‖=1)
    (hdir:@inner ℝ _ _ p w≤ -generalEta d*‖p‖)
    {t:ℝ} (ht:0≤ t) (ht':t≤ r0*δ):
    generalFiniteBand F g J x≤ generalFiniteBand F g J (x-t • w):=by
  obtain ⟨i,⟨r,b⟩,hparam,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hrJ:r∈J:=hparam.1
  have hb:b∈(F i).L.body:=hparam.2
  have hr:0<r:=hr0.trans_le (hJr r hrJ)
  let L:=(F i).L
  let c:=x-r • b
  let T:Set (X d):=(fun z:X d=>c+r • z) '' L.body
  have hconv:Convex ℝ T:=by
    intro y hy z hz a q ha hq heq
    obtain ⟨Y,hY,rfl⟩:=hy
    obtain ⟨Z,hZ,rfl⟩:=hz
    refine ⟨a • Y+q • Z,L.convex_body hY hZ ha hq heq,?_⟩
    change c+r • (a • Y+q • Z)=a • (c+r • Y)+q • (c+r • Z)
    have hq':q=1-a:=by linarith
    rw [hq']
    module
  have hx:x∈T:=⟨b,hb,by dsimp [c];abel⟩
  have hmin:∀y∈T,generalFiniteBand F g J x≤ generalFiniteBand F g J y:=by
    rintro y ⟨z,hz,rfl⟩
    rw [he]
    have H:=generalFiniteBand_ge_value F hg hJ i (c+r • z) (p:=(r,z)) ⟨hrJ,hz⟩
    simpa [pairValue,c] using H
  have hsup:∀z∈L.body,0 ≤ @inner ℝ _ _ p (z-b):=by
    intro z hz
    have H:=gradient_body_support hx (show c+r • z∈T from ⟨z,hz,rfl⟩) hconv hmin hd
    rw [show c+r • z-x=r • (z-b) by dsimp [c];module,real_inner_smul_right] at H
    exact nonneg_of_mul_nonneg_right H hr
  have hfront:=generalBody_support_boundary L hp hb hsup
  have hpN:0<‖p‖:=norm_pos_iff.mpr hp
  have hunit:‖‖p‖⁻¹ • p‖=1:=by simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpN.le),hpN.ne']
  have hnormal:=L.normal_unique b hfront (‖p‖⁻¹ • p) hunit (fun z hz=>by
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hpN.le) (hsup z hz))
  have hneg:@inner ℝ _ _ (L.normal b) w≤ -generalEta d:=by
    rw [←hnormal,real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_iff₀ hpN).mpr hdir
  have htdiv:t/r∈Set.Icc 0 δ:=⟨div_nonneg ht hr.le,(div_le_iff₀ hr).mpr (ht'.trans (by
    rw [mul_comm δ r]
    exact mul_le_mul_of_nonneg_right (hJr r hrJ) hδ))⟩
  have hz:=L.segment b hfront w hw hneg (t/r) htdiv
  rw [he]
  have H:=generalFiniteBand_ge_value F hg hJ i (x-t • w) (p:=(r,b-(t/r) • w)) ⟨hrJ,hz⟩
  have H':(x-t • w)-r • (b-(t/r) • w)=x-r • b:=by
    rw [smul_sub,smul_smul,show r*(t/r)=t by field_simp [hr.ne'] <;> ring]
    abel
  simpa only [pairValue,H'] using H

end
end R17

end

/-! ## R17.GeneralConeDetection -/

@[expose] public section
namespace R17
open Real Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)] (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)

theorem general_cone_detect (hd:2≤ d) {p:X d} (hp:p≠0)
    (hback:@inner ℝ _ _ (e i0) p≤ generalEta d*‖p‖) :
    ∃ w : X d, (w=e i0 ∨ ∃i≠i0,∃b:Bool,w=tiltedDirection e i0 i b) ∧
      ‖w‖=1 ∧ ‖w-e i0‖≤2*apertureConeEps d ∧
      @inner ℝ _ _ w p≤ -generalEta d*‖p‖ := by
  let eps:=apertureConeEps d
  let gam:=generalEta d
  let D:=Real.sqrt (d:ℝ)
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hdp:0<(d:ℝ):=by linarith
  have heps:0<eps:=by unfold eps apertureConeEps; positivity
  have heps1:eps<1:=by
    apply (div_lt_iff₀ (by positivity :0<32*(d:ℝ))).mpr
    linarith
  have hD:0<D:=Real.sqrt_pos.2 hdp
  have hDsq:D^2=(d:ℝ):=Real.sq_sqrt hdp.le
  have hgam:gam=eps/(8*D):=by
    unfold gam generalEta eps apertureConeEps D
    field_simp <;> ring
  have hgampos :0<gam:=by rw [hgam];positivity
  have hnorm:0<‖p‖:=norm_pos_iff.mpr hp
  by_cases hh : @inner ℝ _ _ (e i0) p≤ -gam*‖p‖
  · refine ⟨e i0,Or.inl rfl,e.orthonormal.norm_eq_one _,?_ ,hh⟩
    simp only [sub_self,norm_zero]
    exact mul_nonneg (by norm_num) heps.le
  · have h0 : |@inner ℝ _ _ (e i0) p|≤ gam*‖p‖ :=
      abs_le.mpr ⟨by linarith,hback⟩
    have hsmall : gam*‖p‖ < ‖p‖/(2*D) := by
      rw [hgam,div_mul_eq_mul_div]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_pos hnorm hD,mul_lt_mul_of_pos_right heps1 (norm_pos_iff.mpr hp)]
    have hex : ∃i:Fin d, i≠i0 ∧ ‖p‖/(2*D)≤
        |@inner ℝ _ _ (e i) p| := by
      by_contra! h
      have hcoord (i:Fin d):|@inner ℝ _ _ (e i) p|≤‖p‖/(2*D) := by
        by_cases hi:i=i0
        · subst i;exact h0.trans hsmall.le
        · exact (h i hi).le
      have hs := e.sum_sq_norm_inner_right p
      simp only [Real.norm_eq_abs] at hs
      have hcoord' (i:Fin d):|@inner ℝ _ _ (e i) p|^2≤(‖p‖/(2*D))^2:=by
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      have hsum := sum_le_sum (s:=(univ:Finset (Fin d))) (fun i _=>hcoord' i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
      have hh : (d:ℝ)*(‖p‖/(2*D))^2=‖p‖^2/4:=by
        rw [←hDsq]
        field_simp <;> ring
      rw [hs,hh] at hsum
      nlinarith
    obtain ⟨i,hi,hlarge⟩:=hex
    let b:Bool:=if @inner ℝ _ _ (e i) p≤0 then true else false
    let A:ℝ:=if b then eps else -eps
    have hA:|A|=eps:=by dsimp [A];split_ifs <;> simp [abs_of_pos heps,abs_neg]
    have hsgn : A*(@inner ℝ _ _ (e i) p) = -eps*|@inner ℝ _ _ (e i) p| := by
      by_cases h:(@inner ℝ _ _ (e i) p)≤0
      · simp only [A,b,if_pos h,if_pos rfl,ite_true,abs_of_nonpos h];ring
      · simp only [A,b,if_neg h,Bool.false_eq_true,ite_false,abs_of_pos (lt_of_not_ge h)]
    let v:=e i0+A • e i
    let w:=‖v‖⁻¹ • v
    have hnrm:=theta_normalization (e.orthonormal.norm_eq_one i0)
      (e.orthonormal.norm_eq_one i) (a:=A) (by rw [hA];exact heps1)
    change ‖w‖=1 ∧ ‖w-e i0‖≤2*|A| ∧ ‖v‖≤1+|A| ∧ 0<‖v‖ at hnrm
    have hV : (@inner ℝ _ _ v p)≤-gam*‖p‖*‖v‖ := by
      change (@inner ℝ _ _ (e i0 + A • e i) p)≤_
      rw [inner_add_left,real_inner_smul_left,hsgn]
      have hu:=mul_le_mul_of_nonneg_left hlarge heps.le
      have hbound0 : eps*(‖p‖/(2*D))=4*gam*‖p‖ := by
        rw [hgam];ring
      rw [hbound0] at hu
      have hV2 : ‖v‖≤2:=by linarith [hnrm.2.2.1,hA]
      have hmul := mul_le_mul_of_nonneg_left hV2 (mul_nonneg hgampos.le (norm_nonneg p))
      linarith
    refine ⟨w,Or.inr ⟨i,hi,b,rfl⟩,hnrm.1,by simpa [hA] using hnrm.2.1,?_⟩
    change (@inner ℝ _ _ (‖v‖⁻¹ • v) p)≤_
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_iff₀ hnrm.2.2.2).mpr hV

end
end R17

end

/-! ## R17.GenericReverseLine -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Geometric ordered-subset transfer independent of the averaging
body. The actual Lipschitz function and its genuine gradient appear
throughout; antitonicity is supplied by the maximizing-body geometry. -/
theorem generic_reverse_line {G:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K G)
    {η a b D:ℝ} (hη:0<η) (hab:a≤ b) (hD:0≤ D)
    (c w:X d) (hw:‖w‖=1)
    {E:Set ℝ} (hE:MeasurableSet E) (hsub:E⊆Ioc a b)
    (hgrad:∀t∈E,DifferentiableAt ℝ G (c+t • w))
    (hneg:∀t∈E,gradient G (c+t • w)≠0 ∧
      @inner ℝ _ _ (gradient G (c+t • w)) w≤ -η*‖gradient G (c+t • w)‖)
    (hord:AntitoneOn (fun t:ℝ=>G (c+t • w)) E)
    (hdrop:∀t∈E,∀s∈E,t≤ s→G (c+t • w)-G (c+s • w)≤ D):
    η*(∫t in E,‖gradient G (c+t • w)‖ ∂volume)≤ D:=by
  let F:ℝ→ℝ:=fun t=>G (c+t • w)
  have hF:=line_lipschitz hG c w hw
  by_cases he:E.Nonempty
  · let L:=sInf (F '' E)
    let U:=sSup (F '' E)
    have hbb : BddBelow (F '' E) := (isCompact_Icc.image hF.continuous).bddBelow.mono
      (image_mono (hsub.trans Ioc_subset_Icc_self))
    have hba : BddAbove (F '' E) := (isCompact_Icc.image hF.continuous).bddAbove.mono
      (image_mono (hsub.trans Ioc_subset_Icc_self))
    have hL : ∀x∈E,L≤ F x:=fun x hx=>csInf_le hbb ⟨x,hx,rfl⟩
    have hU : ∀x∈E,F x≤ U:=fun x hx=>le_csSup hba ⟨x,hx,rfl⟩
    have hLU : L≤ U:=by obtain ⟨x,hx⟩:=he;exact (hL x hx).trans (hU x hx)
    have hD' : U-L≤ D:=by
      have H : U-D≤ L := by
        apply le_csInf (he.image _)
        rintro f ⟨s,hs,rfl⟩
        have Hs : U≤ F s+D := by
          apply csSup_le (he.image _)
          rintro f ⟨t,ht,rfl⟩
          by_cases hts:t≤ s
          · have hd := hdrop t ht s hs hts
            change F t-F s≤ D at hd;linarith
          · linarith [hord hs ht (le_of_not_ge hts)]
        linarith
      linarith
    have henergy:=ordered_subset_line_energy hF hE hord hL hU hLU hab hsub
    have hGradMeas : Measurable (fun t:ℝ=>gradient G (c+t • w)) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp
        ((measurable_fderiv ℝ G).comp (by fun_prop))
    have hGradI : IntegrableOn (fun t:ℝ=>‖gradient G (c+t • w)‖) E volume := by
      apply (integrableOn_const (C:=(K:ℝ)) ((lt_of_le_of_lt (measure_mono hsub) (measure_Ioc_lt_top (μ:=(volume:Measure ℝ)))).ne)).mono'
        hGradMeas.norm.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (norm_nonneg _),gradient_norm_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hG
    have hDerI : IntegrableOn (fun t=>|deriv F t|) E volume := by
      apply (integrableOn_const (C:=(K:ℝ)) ((lt_of_le_of_lt (measure_mono hsub) (measure_Ioc_lt_top (μ:=(volume:Measure ℝ)))).ne)).mono'
        ((measurable_deriv F).abs.aestronglyMeasurable)
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (abs_nonneg _),←Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz hF
    have hmono : ∀ t∈E,η*‖gradient G (c+t • w)‖≤|deriv F t| := by
      intro t ht
      have hx:HasDerivAt F (@inner ℝ _ _ (gradient G (c+t • w)) w) t :=
        line_hasDerivAt_gradient (hgrad t ht)
      have hn := (hneg t ht).2
      change @inner ℝ _ _ (gradient G (c+t • w)) w≤-η*‖gradient G (c+t • w)‖ at hn
      have hnp : @inner ℝ _ _ (gradient G (c+t • w)) w≤0 := hn.trans (by nlinarith [mul_nonneg hη.le (norm_nonneg (gradient G (c+t • w)))])
      rw [hx.deriv,abs_of_nonpos hnp]
      linarith only [hn]
    have H := setIntegral_mono_on (hGradI.const_mul η) hDerI hE hmono
    rw [integral_const_mul] at H
    exact H.trans (henergy.trans hD')
  · have hx:E=∅:=not_nonempty_iff_eq_empty.mp he
    rw [hx,setIntegral_empty,mul_zero]
    exact hD

end
end R17

end

/-! ## R17.GenericDirectionEnergy -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {n:ℕ}

/-- Actual all-section transfer for a generic maximizing-body order
law valid up to physical distance δ₀. No specific spherical body
assumption enters the Fubini, locality or interval partition. -/
theorem generic_reverse_direction_energy {η R δ₀:ℝ} (hη:0<η) (hR:0≤ R) (hδ₀:0<δ₀):
    ∃ C:ℝ,0≤ C ∧ ∀ (G:X (n+1)→ℝ) {K:ℝ≥0} (_:LipschitzWith K G)
      (a:X (n+1)) (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i:Fin (n+1))
      (D:ℝ) (_:0≤ D)
      (_:∀x∈closedBall a R,∀t:ℝ,0≤ t→t≤1→x+t • e i∈closedBall a R→G x-G (x+t • e i)≤ D)
      (_:∀x,gradient G x≠0→@inner ℝ _ _ (gradient G x) (e i)≤ -η*‖gradient G x‖→
        ∀t:ℝ,0≤ t→t≤δ₀→G x≤ G (x-t • e i)),
      (∫x in bandReverseSet G a (e i) R η,‖gradient G x‖ ∂volume)≤ C*D:=by
  let δ:=min 1 δ₀
  have hδ:0<δ:=lt_min one_pos hδ₀
  have hδ1:δ≤1:=min_le_left _ _
  have hδ2:δ≤δ₀:=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_gt ((2*R+2)/δ)
  have hN':2*R+2<(N:ℝ)*δ:=(div_lt_iff₀ hδ).mp hN
  let a0:= -R-1
  let C:ℝ:=(volume (closedBall (0:Fin n→ℝ) R)).toReal*((N:ℝ)/η)
  have hC:0≤ C:=mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le)
  refine ⟨C,hC,?_⟩
  intro G K hG a e i D hD hdrop hback
  let w:=e i
  let S:=bandReverseSet G a w R η
  let H:X (n+1)→ℝ:=S.indicator (fun x=>‖gradient G x‖)
  have hw:‖w‖=1:=e.orthonormal.norm_eq_one i
  have hS:MeasurableSet S:=bandReverseSet_measurable G a w R η
  have hHm:Measurable H:=(actual_gradient_measurable G).norm.indicator hS
  have hHn:∀x,0≤ H x:=fun x=>indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hHs:Function.support H⊆closedBall a R:=by
    intro x hx
    have hs:x∈S:=by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact hs.1
  have hGnorm (x:X (n+1)): ‖gradient G x‖≤ K:=by
    rw [gradient_norm_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hG
  have hHnorm (x:X (n+1)):‖H x‖≤ K:=by
    change ‖S.indicator (fun x=>‖gradient G x‖) x‖≤_
    by_cases hs:x∈S
    · rw [indicator_of_mem hs,Real.norm_of_nonneg (norm_nonneg _)]
      exact hGnorm x
    · rw [indicator_of_notMem hs,norm_zero]
      exact K.coe_nonneg
  have hHc:HasCompactSupport H:=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hHs
  have hHI:Integrable H volume:=integrable_of_compact_support_bounded hHm.aestronglyMeasurable
    hHc K.coe_nonneg hHnorm
  have hline : ∀z∈closedBall (0:Fin n→ℝ) R,
      (∫ t:ℝ,H (a+lineChart e i (0,z)+t • w) ∂volume)≤(N:ℝ)*(D/η) := by
    intro z hz
    let c:=a+lineChart e i (0,z)
    let Y:ℝ→X (n+1):=fun t=>c+t • w
    let F:ℝ→ℝ:=fun t=>H (Y t)
    let E0:=Y ⁻¹' S
    have hYm:Measurable Y:=by dsimp [Y];fun_prop
    have hE0:MeasurableSet E0:=hS.preimage hYm
    have hFms:Measurable F:=hHm.comp hYm
    have hFs:Function.support F⊆Set.Ioc a0 (a0+(N:ℝ)*δ):=by
      intro t ht
      have hphys:=hHs ht
      have hphys' : affineLineChart e i a (t,z)∈closedBall a R:=by
        suffices heq : affineLineChart e i a (t,z)=Y t by rwa [heq]
        unfold affineLineChart Y c w
        rw [lineChart_affine e i t z]
        abel
      have hh := (abs_le.mp (affineLineChart_ball_coords e i a hphys').1)
      exact ⟨by dsimp [a0];linarith [hh.1],by dsimp [a0];linarith [hh.2]⟩
    have hFInt:Integrable F volume:=by
      have hI : Integrable ((Set.Ioc a0 (a0+(N:ℝ)*δ)).indicator (fun _=>(K:ℝ))) volume:=by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const measure_Ioc_lt_top.ne
      apply hI.mono' hFms.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      by_cases hx:t∈Set.Ioc a0 (a0+(N:ℝ)*δ)
      · rw [indicator_of_mem hx]
        exact hHnorm (Y t)
      · rw [indicator_of_notMem hx]
        have hm:F t=0:=not_not.mp (fun hn=>hx (hFs hn))
        simp [hm]
    have hbound (k:ℕ) (hk:k<N):
        (∫ t in Set.Ioc (a0+(k:ℝ)*δ) (a0+((k+1:ℕ):ℝ)*δ),F t ∂volume)≤ D/η := by
      let l:=a0+(k:ℝ)*δ
      let r:=a0+((k+1:ℕ):ℝ)*δ
      let E:=Set.Ioc l r ∩ E0
      have hE:MeasurableSet E:=measurableSet_Ioc.inter hE0
      have hEsub:E⊆Set.Ioc l r:=inter_subset_left
      have hlr:r-l=δ:=by dsimp [r,l];push_cast;ring
      have hlr' : l≤ r:=by linarith
      have hEgrad:∀t∈E,DifferentiableAt ℝ G (Y t):=by
        intro t ht
        exact not_not.mp (fun hn=>ht.2.2.1 (gradient_eq_zero_of_not_differentiableAt hn))
      have hEneg:∀t∈E,gradient G (Y t)≠0 ∧
        @inner ℝ _ _ (gradient G (Y t)) w≤ -η*‖gradient G (Y t)‖:=fun t ht=>ht.2.2
      have hEpre:∀t∈E,t∈E0:=fun t ht=>ht.2
      have hDline:∀t∈E,∀s∈E,t≤ s→G (Y t)-G (Y s)≤ D:=by
        intro t ht s hs hts
        have hst:0≤ s-t:=sub_nonneg.mpr hts
        have hst1:s-t≤1:=by linarith [ht.1.1,hs.1.2]
        have hy:Y t+(s-t) • w=Y s:=by unfold Y;rw [sub_smul];abel
        have hy' : Y t+(s-t) • e i=Y s:=hy
        have hd := hdrop (Y t) ht.2.1 (s-t) hst hst1 (by rw [hy'];exact hs.2.1)
        change G (Y t)-G (Y t+(s-t) • w)≤ D at hd
        rw [hy] at hd
        exact hd
      have hord:AntitoneOn (fun t:ℝ=>G (c+t • w)) E:=by
        intro t ht s hs hts
        have hst:0≤ s-t:=sub_nonneg.mpr hts
        have hst':s-t≤δ₀:=by linarith [ht.1.1,hs.1.2,hlr,hδ2]
        have H:=hback (Y s) (hEneg s hs).1 (hEneg s hs).2 (s-t) hst hst'
        have he:Y s-(s-t) • w=Y t:=by unfold Y;rw [sub_smul];abel
        change G (Y s)≤ G (Y s-(s-t) • w) at H
        rwa [he] at H
      have HB:=generic_reverse_line hG hη hlr' hD c w hw hE hEsub hEgrad hEneg hord hDline
      have HBD : (∫ t in E,‖gradient G (Y t)‖ ∂volume)≤ D/η :=
        (le_div_iff₀ hη).mpr (by rw [mul_comm];exact HB)
      have heq : F=E0.indicator (fun t=>‖gradient G (Y t)‖) := by
        funext t
        change S.indicator _ (Y t)=_
        by_cases hx:Y t∈S
        · rw [indicator_of_mem hx,indicator_of_mem (show t∈E0 from hx)]
        · rw [indicator_of_notMem hx,indicator_of_notMem (show t∉E0 from hx)]
      change (∫ t in Set.Ioc l r,F t ∂volume)≤ D/η
      rw [heq,setIntegral_indicator hE0]
      exact HBD
    change (∫t,F t ∂volume)≤_
    exact finite_interval_energy hFInt a0 δ hδ.le N hFs hbound
  have HMain:=oriented_section_energy e i a hHI hHm hHn hR
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD hη.le)) hHs hline
  unfold H at HMain
  rw [integral_indicator hS] at HMain
  change (∫ x in S,‖gradient G x‖ ∂volume)≤ C*D
  refine HMain.trans_eq ?_
  unfold C
  ring

end
end R17

end

/-! ## R17.GeneralSingleScale -/

@[expose] public section

namespace R17
open MeasureTheory Metric Set Real Finset Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4300000
variable {n:ℕ}
/-- The full normalized-scale Euclidean single-scale reverse lemma,
uniform in all apertures in the fixed compact positive interval [amin,A].
This is the actual source uniformity required in the endpoint theorem. -/
theorem general_singleScale_reverse (hd:2≤ n+1) {B ρ δ R D:ℝ}
    (hB:0≤ B) (hρ:0<ρ) (hδ:0<δ) (hR:0≤ R) (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι I:Type} [Fintype ι] [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair (n+1) B ρ δ) (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (R+6),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) R (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let d:=n+1
  let η:=generalEta d
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hη:0<η:=by dsimp [η,generalEta,d];positivity
  let ε:=min 1 (1/(32*(d:ℝ)*(2+ρ)))
  have he:0<ε:=lt_min one_pos (by positivity)
  have he1:ε≤1:=min_le_left _ _
  have hbud:ε*(2+ρ)≤1/(32*(d:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (1/(32*(d:ℝ)*(2+ρ))))
      (add_nonneg (by norm_num : (0:ℝ)≤2) hρ.le)
    refine H.trans_eq ?_
    have h1:0<32*(d:ℝ)*(2+ρ):=by positivity
    field_simp [show (d:ℝ)≠0 by linarith,show 2+ρ≠0 by linarith] <;> ring
  obtain ⟨Cd,hCd,hDrop⟩:=general_band_drop (d:=d) (δ:=δ) hd hB hρ he he1 hbud hD
  obtain ⟨Cl,hCl,hLine⟩:=generic_reverse_direction_energy (n:=n) hη hR hδ
  let C:ℝ:=(Fintype.card (ConeIndex d):ℝ)*(Cl*Cd)
  have hC:0≤ C:=mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCl hCd)
  refine ⟨C,hC,?_⟩
  intro ι I _ _ _ _ F g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  let G:=generalFiniteBand F g J
  let W:=testConeDirection e i0
  let M:ℝ:=∑ j,∑ i,errorCost (E j i)
  have hM:0≤ M:=by
    exact sum_nonneg fun j _=>sum_nonneg fun i _=>mul_nonneg
      (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hWdrop (j:ConeIndex d):∀x∈closedBall a R,∀t:ℝ,0≤ t→t≤1→
      x+t • W j∈closedBall a R→G x-G (x+t • W j)≤ Cd*M := by
    intro x hx t ht ht1 _
    have hsub:closedBall x (6)⊆closedBall a (R+6):=by
      intro y hy
      have h1:dist y x≤6:=hy
      have h2:dist x a≤ R:=hx
      exact (dist_triangle y x a).trans (by linarith)
    exact hDrop F g hg hgS J hJ hJn hJsub e i0 x (W j)
      (testConeDirection_properties e i0 hd j).1
      (testConeDirection_properties e i0 hd j).2 t ht ht1 σ β E hσn hσI
      (fun k y hy=>hdecomp k y (hsub hy))
  have hL (j:ConeIndex d):
      (∫ x in bandReverseSet G a (W j) R η,‖gradient G x‖ ∂volume)≤ Cl*(Cd*M) := by
    obtain ⟨b,hb⟩:=orthonormalBasis_first i0 (W j) (testConeDirection_properties e i0 hd j).1
    have hG:=generalFiniteBand_lipschitz F hρ.le hLip hJ hJn
    have H := hLine G hG a b i0 (Cd*M) (mul_nonneg hCd hM)
      (by rw [hb];exact hWdrop j)
    have hback:∀x,gradient G x≠0→@inner ℝ _ _ (gradient G x) (b i0)≤ -η*‖gradient G x‖→
        ∀t:ℝ,0≤ t→t≤δ→G x≤ G (x-t • b i0):=by
      intro x hp hdir t ht ht'
      have hdiff:DifferentiableAt ℝ G x:=not_not.mp (fun hn=>hp (gradient_eq_zero_of_not_differentiableAt hn))
      exact generalFiniteBand_back_order F hρ.le hg.continuous hJ hJn one_pos
        (fun r hr=>(hJsub hr).1) hδ.le hdiff.hasGradientAt hp
        (b.orthonormal.norm_eq_one i0) hdir ht (by simpa using ht')
    have H':=H hback
    rwa [hb] at H'
  let S:=reverseConeSet G a (e i0) R η
  let T:ConeIndex d→Set (X (n+1)):=fun j=>bandReverseSet G a (W j) R η
  let f:X (n+1)→ℝ:=fun x=>‖gradient G x‖
  have hSm:MeasurableSet S:=reverseConeSet_measurable G a (e i0) R η
  have hTm:∀j,MeasurableSet (T j):=fun j=>bandReverseSet_measurable G a (W j) R η
  have hfm:Measurable f:=(actual_gradient_measurable G).norm
  have hfn:∀x,0≤ f x:=fun _=>norm_nonneg _
  have hfb:∀x,f x≤ K:=fun x=>by
    dsimp [f]
    rw [gradient_norm_eq];exact norm_fderiv_le_of_lipschitz ℝ (generalFiniteBand_lipschitz F hρ.le hLip hJ hJn)
  have hSI:Integrable (S.indicator f) volume:=by
    have hSsub:Function.support (S.indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈S:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator hSm).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hSsub) K.coe_nonneg
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hTI (j:ConeIndex d):Integrable ((T j).indicator f) volume:=by
    have hTsub:Function.support ((T j).indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈T j:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator (hTm j)).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hTsub) K.coe_nonneg
    intro x
    by_cases hx:x∈T j
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hmon (x:X (n+1)):S.indicator f x≤∑ j,(T j).indicator f x:=by
    have hnon:∀j:ConeIndex d,0≤(T j).indicator f x:=fun j=>
      indicator_nonneg (fun y _=>hfn y) x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      by_cases hp:gradient G x=0
      · rw [show f x=0 by simp [f,hp]]
        exact sum_nonneg (fun j _=>hnon j)
      · obtain ⟨w,hW,_,_,hθ⟩:=general_cone_detect e i0 hd hp hx.2
        have hex:∃j:ConeIndex d,W j=w:=by
          rcases hW with hbase|⟨i,hi,b,hb⟩
          · exact ⟨none,hbase.symm⟩
          · exact ⟨some (i,b),by simp [W,testConeDirection,hi,hb]⟩
        obtain ⟨j,hj⟩:=hex
        have hxT:x∈T j:=⟨hx.1,hp,by rw [hj,real_inner_comm];exact hθ⟩
        have H:=single_le_sum (fun k _=>hnon k) (mem_univ j)
        rwa [indicator_of_mem hxT] at H
    · rw [indicator_of_notMem hx]
      exact sum_nonneg (fun j _=>hnon j)
  have hSumTI : Integrable (fun x=>∑ j,(T j).indicator f x) volume:=
    integrable_finsetSum _ (fun j _=>hTI j)
  have H:=integral_mono hSI hSumTI hmon
  rw [integral_indicator hSm,integral_finsetSum _ (fun j _=>hTI j)] at H
  simp_rw [integral_indicator (hTm _)] at H
  have H' := H.trans (sum_le_sum (fun j _=>hL j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at H'
  have hEq : (Fintype.card (ConeIndex d):ℝ)*(Cl*(Cd*M))=C*M:=by unfold C;ring
  exact H'.trans_eq hEq

end
end R17

end

/-! ## R17.GeneralBandScaling -/

@[expose] public section
namespace R17
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]
lemma kernelAvg_dilate (k:GeneralDensity d B) (g:X d→ℝ) (s r:ℝ) (c:X d):
    kernelAvg k (dilateInput s g) c r=kernelAvg k g (s • c) (s*r):=by
  unfold kernelAvg dilateInput
  apply integral_congr_ae (Eventually.of_forall _)
  intro u
  rw [smul_add,smul_smul]
lemma generalFiniteBand_dilate (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {s:ℝ} (hs:0<s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (x:X d):
    generalFiniteBand F (dilateInput s g) ((fun q=>q/s) '' J) x=
      generalFiniteBand F g J (s • x):=by
  let J':=(fun q:ℝ=>q/s) '' J
  have hJ':IsCompact J':=hJ.image (continuous_id.div_const s)
  have hJn':J'.Nonempty:=hJn.image _
  have hgc:Continuous (dilateInput s g):=hg.comp (show Continuous (fun x:X d=>s • x) by fun_prop)
  apply le_antisymm
  · obtain ⟨i,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hgc hJ' hJn' x
    obtain ⟨q,hq,hqr⟩:=hp.1
    have H:=generalFiniteBand_ge_value F hg hJ i (s • x) (p:=(q,b)) ⟨hq,hp.2⟩
    rw [he]
    simp only [pairValue,Prod.fst,Prod.snd,kernelAvg_dilate,smul_sub,smul_smul]
    have hh:s*r=q:=by
      change q/s=r at hqr
      rw [←hqr];field_simp [hs.ne']
    rwa [hh]
  · obtain ⟨i,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn (s • x)
    have H:=generalFiniteBand_ge_value F hgc hJ' i x (p:=(r/s,b)) ⟨⟨r,hp.1,rfl⟩,hp.2⟩
    rw [he]
    simp only [pairValue,Prod.fst,Prod.snd,kernelAvg_dilate,smul_sub,smul_smul] at H
    have hh:s*(r/s)=r:=by field_simp [hs.ne']
    rw [hh] at H
    exact H
end
end R17

end

/-! ## R17.GeneralSingleScaleAllRadii -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {n:ℕ}

/-- Full physical-scale version of the genuine Euclidean single-scale
reverse-gradient estimate, uniform over any compact positive aperture
interval and every mesh scale s>0. Both sides are actual physical
derivative integrals; the Jacobian factor cancels exactly. This is
the scope needed to invoke the source's one-sided lemma at each scale. -/
theorem general_singleScale_all_scales (hd:2≤ n+1) {B ρ δ R D:ℝ}
    (hB:0≤ B) (hρ:0<ρ) (hδ:0<δ) (hR:0≤ R) (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι I:Type} [Fintype ι] [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair (n+1) B ρ δ) (s:ℝ) (_:0<s)
      (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc s (2*s))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) (s*D))
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (s*(R+6)),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) (s*R) (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  obtain ⟨C,hC,hscale⟩:=general_singleScale_reverse hd hB hρ hδ hR hD
  refine ⟨C,hC,?_⟩
  intro ι I _ _ _ _ F s hs g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  let J' : Set ℝ:=(fun r=>r/s) '' J
  let g':X (n+1)→ℝ:=dilateInput s g
  let a':X (n+1):=s⁻¹ • a
  let σ':ConeIndex (n+1)→X (n+1)→ℝ:=fun j=>dilateDensity s (σ j)
  let β':ConeIndex (n+1)→ι→X (n+1)→ℝ:=fun j i=>dilateDensity s (β j i)
  let E':∀j i,DensityError (β' j i) D:=fun j i=>normalizeDensityError hs (E j i)
  have hg':ContDiff ℝ 1 g':=dilateInput_contDiff hg s
  have hgS':HasCompactSupport g':=dilateInput_compact hgS hs.ne'
  have hLip':LipschitzWith (K*⟨s,hs.le⟩) g':=dilateInput_lipschitz hLip hs
  have hJ':IsCompact J':=hJ.image (continuous_id.div_const s)
  have hJn':J'.Nonempty:=hJn.image _
  have hJsub':J'⊆Set.Icc 1 2:=by
    rintro r ⟨q,hq,rfl⟩
    exact ⟨(le_div_iff₀ hs).mpr (by simpa using (hJsub hq).1),
      (div_le_iff₀ hs).mpr (hJsub hq).2⟩
  have hσn':∀j x,0≤σ' j x:=fun j x=>mul_nonneg hs.le (hσn j (s • x))
  have hσI':∀j,Integrable (σ' j) volume:=fun j=>dilateDensity_integrable (hσI j) hs.ne'
  have hdecomp':∀j,∀x∈closedBall a' (R+6),
        fderiv ℝ g' x (coneVec e i0 j)=σ' j x+∑ i,β' j i x := by
    intro j x hx
    have hx':s • x∈closedBall a (s*(R+6)):=by
      have hdist:‖x-a'‖≤ R+6:=by simpa [dist_eq_norm] using hx
      have he:s • (x-a')=s • x-a:=by dsimp [a'];simp [smul_sub,smul_smul,hs.ne']
      rw [mem_closedBall,dist_eq_norm,←he,norm_smul,Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left hdist hs.le
    change fderiv ℝ (dilateInput s g) x (coneVec e i0 j)=_
    rw [fderiv_dilate hs.ne',_root_.smul_apply,smul_eq_mul,hdecomp j (s • x) hx',
      mul_add,mul_sum]
    rfl
  have H := hscale F g' hg' hgS' hLip' J' hJ' hJn' hJsub' e i0 a'
      σ' β' E' hσn' hσI' hdecomp'
  have hG' : generalFiniteBand F g' J'=dilateInput s (generalFiniteBand F g J):=by
    funext x
    exact generalFiniteBand_dilate F hρ.le hg.continuous hs hJ hJn x
  rw [hG',reverseGradient_integral_dilate hs] at H
  have hEcost (j:ConeIndex (n+1)) (i:ι):errorCost (E' j i)=
      (s*(s^(n+1))⁻¹)*errorCost (E j i):=
    normalizeDensityError_cost hs (E j i)
  simp_rw [hEcost,←mul_sum] at H
  have hfactor:0<s*(s^(n+1))⁻¹:=mul_pos hs (inv_pos.mpr (pow_pos hs _))
  apply (mul_le_mul_iff_of_pos_left hfactor).mp
  nlinarith only [H]

end
end R17

end
