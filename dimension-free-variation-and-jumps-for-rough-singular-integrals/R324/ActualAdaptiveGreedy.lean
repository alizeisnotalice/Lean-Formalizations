module

public import R324.ActualCircularEnergyClass
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import R324.ActualJumpPerturbation
public import R324.ActualAngularSymbolLinearity
public import R324.ActualOffsetGeometry

/-! ## R324.ActualPlanarClassAllRadiiJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000
theorem actual_planar_unit_jump_all_radii_class_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤ R)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤ B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤ b:=show k i+1≤ k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (long x) (lam/2):ℝ≥0∞)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=jumpCount_ennreal_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hNeg:∀x,finiteJumpCount (fun i=>-short x i) (lam/2)=finiteJumpCount (short x) (lam/2):=by
    intro x
    unfold finiteJumpCount
    congr 1
    apply Finset.filter_congr
    intro T hT
    unfold FiniteJumpFamily
    simp_rw [show ∀a b:ℂ,-a- -b=-(a-b) by intro a b;ring,norm_neg]
  let c:=ENNReal.ofReal ((lam/2)^2)
  have hPt:∀x,c*(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)≤ c*U x+5*V x:=by
    intro x
    rw [actual_radial_tail_jump_invariance hmK hK hf.continuous.measurable hM x r hr hr0 R B hR hB lam]
    simp_rw [he]
    have h:=finiteJumpCount_add (long x) (fun i=>-short x i) (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring,hNeg x] at h
    have h':(finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
      U x+(finiteJumpCount (short x) (lam/2):ℝ≥0∞):=by
      change (finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (long x) (lam/2):ℝ≥0∞)+(finiteJumpCount (short x) (lam/2):ℝ≥0∞)
      exact_mod_cast (by simpa only [sub_eq_add_neg] using h)
    refine (mul_le_mul_right h' c).trans ?_
    rw [mul_add]
    exact add_le_add_right (actual_shortError_jump_pointwise hmK hK hf.continuous.measurable hM r hr hr0 S hS x (show 0<lam/2 by positivity)) _
  have hMe:Measurable (fun x:Plane=>(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)):=by
    apply jumpCount_ennreal_measurable
    intro i
    simp_rw [actual_euclideanPlaneAnnulus_eq hmK hK hf.continuous.measurable hM (hr0 i) (hR i)]
    exact (planeAnnulus_measurable hmK (hf.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable) (r i) R).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).continuous.measurable
  have hJoin:c*(∫⁻x,(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      c*(∫⁻x,U x)+5*(∫⁻x,V x):=by
    rw [←lintegral_const_mul _ hMe,←lintegral_const_mul _ hU,←lintegral_const_mul _ hV,
      ←lintegral_add_left (f:=fun x=>c*U x) (measurable_const.mul hU) (fun x=>5*V x)]
    exact lintegral_mono hPt
  have hLong:c*(∫⁻x,U x)≤ ENNReal.ofReal (48*(longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_jump_L2_monotone hmK hK hZero hFin S k hk hf hJ (by positivity) hInput).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2) (by norm_num)))
  have hShort:(∫⁻x,V x)≤ shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy_class hmK hZero hMod S hf).trans (mul_le_mul_right hInput _)
  have hLambda:ENNReal.ofReal (lam^2)=4*c:=by
    unfold c
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hLambda,mul_assoc]
  refine (mul_le_mul_right hJoin 4).trans ((mul_le_mul_right (add_le_add hLong (mul_le_mul_right hShort 5)) 4).trans_eq ?_)
  have hE:ENNReal.ofReal (48*(longUnitJumpBudget*J)^2)=ENNReal.ofReal (48*longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitJumpBudget
  ring
end
end R324

end

/-! ## R324.ActualMollifiedCompactApprox -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators Convolution ContDiff
noncomputable section
set_option maxHeartbeats 2300000

def compactSmoothSchwartz (g:Plane→ℂ)(hc:ContDiff ℝ ∞ g)(hs:HasCompactSupport g):SchwartzMap Plane ℂ where
  toFun:=g
  smooth':=hc
  decay':=by
    intro k n
    let w:Plane→ℝ:=fun x=>‖x‖^k*‖iteratedFDeriv ℝ n g x‖
    have hW:Continuous w:=(continuous_norm.pow _).mul (hc.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast (le_top:(n:ℕ∞)≤⊤))).norm
    have hC:HasCompactSupport w:=(hs.iteratedFDeriv (𝕜:=ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩:=hC.exists_bound_of_continuous hW
    exact ⟨C,fun x=>by simpa only [w,Real.norm_of_nonneg (by positivity:0≤‖x‖^k*‖iteratedFDeriv ℝ n g x‖)] using hC x⟩

def inputBump (n:ℕ):ContDiffBump (0:Plane) where
  rIn:=(1/((n:ℝ)+1))/2
  rOut:=1/((n:ℝ)+1)
  rIn_pos:=by positivity
  rIn_lt_rOut:=half_lt_self (by positivity)
def inputCutoff (f:Plane→ℂ)(n:ℕ):Plane→ℂ:=
  (Metric.closedBall (0:Plane) ((n:ℝ)+1)).indicator f
def inputMollified (f:Plane→ℂ)(n:ℕ):Plane→ℂ:=
  (inputBump n).normed volume ⋆[lsmul ℝ ℝ,volume] inputCutoff f n

lemma inputCutoff_measurable {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ):Measurable (inputCutoff f n):=
  hmf.indicator Metric.isClosed_closedBall.measurableSet
lemma inputCutoff_bound {f:Plane→ℂ}{M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ)(x:Plane):
    ‖inputCutoff f n x‖≤ M:=by
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1)
  · simpa [hx] using hM x
  · simpa [hx] using (norm_nonneg (f x)).trans (hM x)
lemma inputCutoff_compact (f:Plane→ℂ)(n:ℕ):HasCompactSupport (inputCutoff f n):=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (Set.support_indicator_subset)
lemma inputCutoff_integrable {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ):
    Integrable (inputCutoff f n):=by
  rw [inputCutoff,integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact (integrableOn_const (C:=M) (isCompact_closedBall (0:Plane) ((n:ℝ)+1)).measure_lt_top.ne).mono'
    hmf.aestronglyMeasurable.restrict (Eventually.of_forall hM)
lemma inputMollified_smooth {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ):
    ContDiff ℝ ∞ (inputMollified f n):=
  (inputBump n).hasCompactSupport_normed.contDiff_convolution_left _ (inputBump n).contDiff_normed
    (inputCutoff_integrable hmf hM n).locallyIntegrable
lemma inputMollified_compact (f:Plane→ℂ)(n:ℕ):HasCompactSupport (inputMollified f n):=
  (inputBump n).hasCompactSupport_normed.convolution _ (inputCutoff_compact f n)

def inputMollifiedSchwartz {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ):SchwartzMap Plane ℂ:=
  compactSmoothSchwartz (inputMollified f n) (inputMollified_smooth hmf hM n) (inputMollified_compact f n)
lemma inputMollifiedSchwartz_eq {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ)(x:Plane):
    inputMollifiedSchwartz hmf hM n x=inputMollified f n x:=rfl

def inputBumpMeasure (n:ℕ):Measure Plane:=
  volume.withDensity (fun x=>ENNReal.ofReal ((inputBump n).normed volume x))
instance inputBumpMeasure_probability (n:ℕ):IsProbabilityMeasure (inputBumpMeasure n):=by
  constructor
  unfold inputBumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((inputBump n).integrable_normed (μ:=volume))
      (Eventually.of_forall ((inputBump n).nonneg_normed (μ:=volume))),(inputBump n).integral_normed (μ:=volume),ENNReal.ofReal_one]

lemma inputMollified_eq_prob (f:Plane→ℂ)(n:ℕ)(x:Plane):
    inputMollified f n x=∫z,inputCutoff f n (x-z) ∂inputBumpMeasure n:=by
  unfold inputMollified inputBumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((inputBump n).continuous_normed.measurable.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal ((inputBump n).nonneg_normed (μ:=volume) _)]
  rfl
lemma inputMollified_bound {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ)(x:Plane):
    ‖inputMollified f n x‖≤ M:=by
  rw [inputMollified_eq_prob]
  have hm:Measurable (fun z=>inputCutoff f n (x-z)):=
    (inputCutoff_measurable hmf n).comp (measurable_const.sub measurable_id)
  have hi:Integrable (fun z=>inputCutoff f n (x-z)) (inputBumpMeasure n):=(integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z=>inputCutoff_bound hM n (x-z))
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (integrable_const M) (fun z=>inputCutoff_bound hM n (x-z))).trans_eq (by simp))

/-- Genuine a.e. convergence of uniformly bounded smooth compact
mollifications of arbitrary bounded measurable input; cutoff does not
affect any fixed shrinking mollification neighborhood eventually. -/
theorem actual_inputMollified_ae_tendsto {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>inputMollified f n x) atTop (𝓝 (f x)):=by
  have hLoc:LocallyIntegrable f volume:=by
    rw [locallyIntegrable_iff]
    intro S hS
    exact (integrableOn_const (C:=M) hS.measure_lt_top.ne).mono' hmf.aestronglyMeasurable.restrict (Eventually.of_forall hM)
  have hr:Tendsto (fun n=>(inputBump n).rOut) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hr2:∀ᶠn in (atTop:Filter ℕ),(inputBump n).rOut≤2*(inputBump n).rIn:=by
    exact Eventually.of_forall (fun n=>by unfold inputBump;dsimp;ring_nf;exact le_rfl)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hr hr2 hLoc] with x hx
  apply hx.congr'
  have hN:∀ᶠn:ℕ in atTop,‖x‖≤(n:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop ‖x‖)
  filter_upwards [hN] with n hn
  unfold inputMollified
  change (∫z,(inputBump n).normed volume z • f (x-z))=
    ∫z,(inputBump n).normed volume z • inputCutoff f n (x-z)
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  by_cases hz:z∈Metric.ball (0:Plane) (inputBump n).rOut
  · have hz':‖z‖<1:=by
      have hh:‖z‖<(inputBump n).rOut:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
      exact hh.trans_le (by unfold inputBump;exact (div_le_one₀ (by positivity)).2 (by linarith [(show 0≤(n:ℝ) by positivity)]))
    have hq:x-z∈Metric.closedBall (0:Plane) ((n:ℝ)+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact (norm_sub_le x z).trans (add_le_add hn hz'.le)
    simp [inputCutoff,hq]
  · have he:(inputBump n).normed volume z=0:=by
      apply Function.notMem_support.mp
      rw [(inputBump n).support_normed_eq]
      exact hz
    simp [he]
end
end R324

end

/-! ## R324.ActualProbabilityShiftL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual norm square Jensen bound on a probability, using ordinary
Bochner norm inequality and ENNReal Hölder. No finiteness on the
spatial L² input is needed in the resulting nonnegative inequality. -/
lemma actual_probability_integral_square {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (g:Y→ℂ)(hg:Measurable g):
    ENNReal.ofReal (‖∫y,g y ∂ν‖^2)≤∫⁻y,ENNReal.ofReal (‖g y‖^2) ∂ν:=by
  let F:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖g y‖
  have hF:Measurable F:=hg.norm.ennreal_ofReal
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hF.aemeasurable
    (measurable_const.aemeasurable:AEMeasurable (fun _:Y=>(1:ℝ≥0∞)) ν)
  simp only [mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.rpow_one] at hH
  change (∫⁻y,F y*1 ∂ν)≤_ at hH
  simp only [mul_one] at hH
  have hN:ENNReal.ofReal ‖∫y,g y ∂ν‖≤∫⁻y,F y ∂ν:=by
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm g).trans_eq (lintegral_congr fun y=>(ofReal_norm _).symm)
  have hS:=ENNReal.rpow_le_rpow (hN.trans hH) (show 0≤(2:ℝ) by norm_num)
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hS
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at hS
  simpa only [F,ENNReal.rpow_natCast] using hS

theorem actual_probability_translation_L2 {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (z:Y→Plane)(hz:Measurable z){f:Plane→ℂ}(hmf:Measurable f):
    (∫⁻x,ENNReal.ofReal (‖∫y,f (x-z y) ∂ν‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  refine (lintegral_mono (fun x=>actual_probability_integral_square ν (fun y=>f (x-z y))
    (hmf.comp (measurable_const.sub hz)))).trans ?_
  have hM:Measurable (fun p:Plane×Y=>ENNReal.ofReal (‖f (p.1-z p.2)‖^2)):=
    ((hmf.comp (measurable_fst.sub (hz.comp measurable_snd))).norm.pow_const 2).ennreal_ofReal
  rw [←lintegral_prod _ hM.aemeasurable,lintegral_prod_symm _ hM.aemeasurable]
  have he:∀y:Y,(∫⁻x:Plane,ENNReal.ofReal (‖f (x-z y)‖^2))=∫⁻x:Plane,ENNReal.ofReal (‖f x‖^2):=by
    intro y
    have hMap:Measure.map (fun x:Plane=>x-z y) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z y)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const 2).ennreal_ofReal (show Measurable (fun x:Plane=>x-z y) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  simp_rw [he]
  simp
theorem actual_inputMollified_L2_contraction {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ):
    (∫⁻x,ENNReal.ofReal (‖inputMollified f n x‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  simp_rw [inputMollified_eq_prob]
  refine (actual_probability_translation_L2 (inputBumpMeasure n) id measurable_id (inputCutoff_measurable hmf n)).trans ?_
  apply lintegral_mono
  intro x
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1) <;> simp [hx]
end
end R324

end

/-! ## R324.ActualHeatMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def finiteMaxSq (a:Time N→E):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^2))
lemma finiteMaxSq_ge (a:Time N→E)(i:Time N):ENNReal.ofReal (‖a i‖^2)≤ finiteMaxSq a:=Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (Finset.mem_univ _)
lemma finiteMaxSq_le (a:Time N→E){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^2)≤ B):finiteMaxSq a≤ B:=
  Finset.sup_le (fun i _=>h i)
lemma finiteMaxSq_add (a b:Time N→E):finiteMaxSq (fun i=>a i+b i)≤2*(finiteMaxSq a+finiteMaxSq b):=by
  apply finiteMaxSq_le
  intro i
  have h:‖a i+b i‖^2≤2*(‖a i‖^2+‖b i‖^2):=(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖a i‖-‖b i‖)])
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact mul_le_mul_right (add_le_add (finiteMaxSq_ge a i) (finiteMaxSq_ge b i)) _
lemma finiteMaxSq_le_square_sum (a:Time N→E):finiteMaxSq a≤∑i,ENNReal.ofReal (‖a i‖^2):=
  finiteMaxSq_le a (fun i=>Finset.single_le_sum (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (fun _ _=>bot_le) (Finset.mem_univ i))

lemma finiteMaxSq_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>finiteMaxSq (a x)):=by
  unfold finiteMaxSq
  have h:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _
theorem actual_heatPath_max_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤ M):
    (∫⁻p,ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k p) (n+1))^2) ∂gaussianPathMeasure n s)≤
      4*(∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s):=by
  apply actual_predictable_max_L2 (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    (heatPath_bound s hmf hM) (n+1)
  intro k j hkj
  let B:=fun p:Plane×(Fin (n+1)→Plane)=>maxPayCoeff (fun i=>heatPath s f i p) k
  apply actual_heatPath_cross_zero s hs hmf hf hM j B
    (maxPayCoeff_measurable (fun i=>heatPath_measurable s hmf i) k)
    (fun p=>by unfold B;rw [maxPayCoeff_abs];exact (runningAbsIncrement_le _ _).trans (runningAbsMax_le _ (fun i=>heatPath_bound s hmf hM i p) _))
  intro i hi x z t
  apply maxPayCoeff_prefix_congr
  intro l hl
  exact heatPath_update_before s f x z i t (hl.trans (hkj.trans_eq hi.symm))

theorem actual_heatReal_long_max_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤ M):
    (∫⁻x,finiteMaxSq (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x))≤4*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun p k=>rootedHeatPath s f k p
  let G:(Fin (n+1)→Plane)×Plane→ℝ:=fun p=>runningAbsMax (a p) (n+1)
  have hG:Measurable G:=runningAbsMax_measurable (fun k=>rootedHeatPath_measurable s hmf k) _
  have hGb:∀p,0≤ G p∧G p≤ M:=fun p=>⟨runningAbsMax_nonneg _ _,runningAbsMax_le _ (fun k=>
    heatPath_bound s hmf hM k (p.2+(∑i:Fin (n+1),p.1 i),p.1)) _⟩
  have hI:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((rootedHeatPath_measurable (n:=n) s hmf k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM k (x+(∑i:Fin (n+1),z i),z))
  have hGI:∀x,Integrable (fun z=>G (z,x)) ν:=fun x=>(integrable_const M).mono'
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hGb _).1];exact (hGb _).2)
  have hPt:∀x,finiteMaxSq (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x)≤
      ∫⁻z,ENNReal.ofReal ((G (z,x))^2) ∂ν:=by
    intro x
    apply finiteMaxSq_le
    intro i
    have hi:=actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
    rw [←hi]
    have hB:‖∫z,a (z,x) i.val ∂ν‖≤∫z,G (z,x) ∂ν:=by
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hI x i.val).norm (hGI x)
        (fun z=>by rw [Real.norm_eq_abs];exact runningAbsMax_ge _ (Nat.le_of_lt_succ i.isLt)))
    have hPos:0≤∫z,G (z,x) ∂ν:=integral_nonneg (fun z=>(hGb _).1)
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hB 2)).trans ?_
    have hh:=actual_probability_integral_square ν (fun z=>(G (z,x):ℂ))
      (Complex.continuous_ofReal.measurable.comp (hG.comp (measurable_id.prodMk measurable_const)))
    change ENNReal.ofReal (‖∫z,(G (z,x):ℂ) ∂ν‖^2)≤∫⁻z,ENNReal.ofReal (‖(G (z,x):ℂ)‖^2) ∂ν at hh
    have he:(∫z,(G (z,x):ℂ) ∂ν)=((∫z,G (z,x) ∂ν : ℝ):ℂ):=integral_ofReal
    rw [he] at hh
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos,
      abs_of_nonneg (hGb _).1,sq_abs] using hh
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal ((G p)^2)):=hG.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k p) (n+1))^2)
  have hF:Measurable F:=(runningAbsMax_measurable (fun k=>heatPath_measurable s hmf k) _).pow_const 2 |>.ennreal_ofReal
  change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy s hEnd f hmf]
  exact actual_heatPath_max_L2 s hs hmf hf hM

theorem actual_heatReal_monotone_max_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤ M):
    (∫⁻x,finiteMaxSq (fun i:Time N=>heatReal (t i) f x))≤4*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_max_L2 s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM
  refine (lintegral_mono fun x=>?_).trans h
  apply finiteMaxSq_le
  intro i
  have he:heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
    change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
    rw [reversedHalfTimes_twice]
    simp [u]
  rw [←he]
  exact finiteMaxSq_ge (fun j : Time (N+1) => heatReal (s j.val+s j.val) f x) (Fin.castSucc i.rev)

theorem actual_complex_heat_monotone_max_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    (∫⁻x,finiteMaxSq (fun i:Time N=>heatConvolution (t i) f x))≤8*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (fun i=>heatReal (t i) fr x)
  let I:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (fun i=>heatReal (t i) fi x)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤ M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤ M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_max_L2 t ht hmr hr hMr
  have hI:=actual_heatReal_monotone_max_L2 t ht hmi hi hMi
  have hmR:Measurable R:=finiteMaxSq_measurable _ (fun i=>heatReal_measurable (t i) hmr)
  have hmI:Measurable I:=finiteMaxSq_measurable _ (fun i=>heatReal_measurable (t i) hmi)
  have hPt:∀x:Plane,finiteMaxSq (fun i=>heatConvolution (t i) f x)≤ R x+I x:=by
    intro x
    apply finiteMaxSq_le
    intro i
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM,
      ←pow_two,←pow_two,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact add_le_add (by simpa only [Real.norm_eq_abs,sq_abs] using finiteMaxSq_ge (fun j=>heatReal (t j) fr x) i)
      (by simpa only [Real.norm_eq_abs,sq_abs] using finiteMaxSq_ge (fun j=>heatReal (t j) fi x) i)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))
  exact (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualWeightedFiniteMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteMaxSq_weighted_sum {ι:Type*}[Fintype ι](a:ι→Time N→E)(w:ι→ℝ)(hw:∀j,0<w j)
    {H:ℝ}(hH:0<H)(hSum:∑j,w j=H):
    finiteMaxSq (fun i=>∑j,a j i)≤ENNReal.ofReal H*∑j,(ENNReal.ofReal (w j))⁻¹*finiteMaxSq (a j):=by
  apply finiteMaxSq_le
  intro i
  have h:=Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j=>‖a j i‖) (g:=w) (fun j _=>hw j)
  rw [hSum] at h
  have h1:(∑j,‖a j i‖)^2≤H*∑j,‖a j i‖^2/w j:=(div_le_iff₀ hH).1 h |>.trans_eq (mul_comm _ _)
  refine (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h1)).trans ?_
  rw [ENNReal.ofReal_mul hH.le,ENNReal.ofReal_sum_of_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hw j).le)]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro j hj
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_inv_of_pos (hw j),mul_comm]
  exact mul_le_mul_right (finiteMaxSq_ge (a j) i) _

variable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]

/-- Minkowski-type finite maximal L² sum bound with exact positive
weights; no factor for number of summands. -/
theorem actual_finite_weighted_sum_max_L2 (μ:Measure X)
    {ι:Type*}[Fintype ι](a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H:ℝ}(hH:0<H)(hSum:∑j,w j=H)
    (hB:∀j,(∫⁻x,finiteMaxSq (a j x) ∂μ)≤ENNReal.ofReal (w j)^2):
    (∫⁻x,finiteMaxSq (fun i=>∑j,a j x i) ∂μ)≤ENNReal.ofReal H^2:=by
  have hM:∀j,Measurable (fun x=>finiteMaxSq (a j x)):=fun j=>finiteMaxSq_measurable _ (ha j)
  refine (lintegral_mono (fun x=>finiteMaxSq_weighted_sum (fun j=>a j x) w hw hH hSum)).trans ?_
  have hMS : Measurable (fun x : X => ∑ j, (ENNReal.ofReal (w j))⁻¹ * finiteMaxSq (a j x)) :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.fun_mul (hM j)
  rw [lintegral_const_mul _ hMS,lintegral_finsetSum _ (fun j _=>measurable_const.fun_mul (hM j))]
  simp_rw [lintegral_const_mul _ (hM _)]
  have hh:∑j, (ENNReal.ofReal (w j))⁻¹*(∫⁻x,finiteMaxSq (a j x) ∂μ)≤∑j,ENNReal.ofReal (w j):=by
    apply Finset.sum_le_sum
    intro j _
    refine (mul_le_mul_right (hB j) _).trans_eq ?_
    rw [pow_two,←mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hw j))) ENNReal.ofReal_ne_top,one_mul]
  refine (mul_le_mul_right hh _).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum,pow_two]

/-- Literal a.e. path convergence preserves the maximal L² estimate by
Fatou, independent of number of sample times. -/
theorem actual_finite_max_L2_ae_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    (B:ℝ≥0∞)(hB:∀n,(∫⁻x,finiteMaxSq (a n x) ∂μ)≤B):
    (∫⁻x,finiteMaxSq (b x) ∂μ)≤B:=by
  have hPoint:∀ᵐx ∂μ,finiteMaxSq (b x)≤liminf (fun n=>finiteMaxSq (a n x)) atTop:=by
    filter_upwards [h] with x hx
    apply finiteMaxSq_le
    intro i
    have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx i).norm.pow 2)
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n=>finiteMaxSq_ge (a n x) i)
  refine (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (fun n=>finiteMaxSq_measurable _ (ha n))).trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)
end
end R324

end

/-! ## R324.ActualLocalizedTailMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_localized_tail_max_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>localizedTailOperator K S h (l i) f x))≤
      ENNReal.ofReal ((6000*offsetCost m A h*J)^2):=by
  let C:=offsetCost m A h
  have hC:0<C:=offsetCost_pos m hA h
  let g:=localizedTotalOperator K S h f
  have hg:FourierFunctionClass g:=hf.localizedTotal hmK hK S h
  let t:Time N→ℝ≥0:=fun i=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) h)
  let a:Plane→Time N→ℂ:=fun x i=>heatConvolution (t i) g x
  let b:Plane→Time N→ℂ:=fun x i=>localizedBoundaryOperator K S h (l i) f x
  obtain ⟨M,hM⟩:=hg.bounded
  have hG:∫⁻x,ENNReal.ofReal (‖g x‖^2)≤ENNReal.ofReal ((64*C*J)^2):=by
    refine (actual_localized_total_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h,←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ)),
      ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hAJ:(∫⁻x,finiteMaxSq (a x))≤8*ENNReal.ofReal ((64*C*J)^2):=
    (actual_complex_heat_monotone_max_L2 t ht hg.continuous.measurable hg.integrable hM).trans (mul_le_mul_right hG _)
  have hE:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)≤ENNReal.ofReal ((320*C*J)^2):=by
    let L:=Finset.univ.image l
    have he:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)=
        ∑j∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h j f x‖^2):=by
      unfold L
      rw [Finset.sum_image (fun _ _ _ _ he=>hl.injective he)]
    rw [he]
    refine (actual_localized_boundary_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S L h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h,←ENNReal.ofReal_ofNat (n:=320),←ENNReal.ofReal_mul (by norm_num:0≤(320:ℝ)),
      ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have ha:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat (t i)).continuous.measurable
  have hb:∀i,Measurable (fun x=>ENNReal.ofReal (‖b x i‖^2)):=fun i=>((hf.localizedBoundary hmK hK S h (l i)).continuous.measurable.norm.pow_const 2).ennreal_ofReal
  have he:∀x i,a x i+b x i=localizedTailOperator K S h (l i) f x:=by intro x i;unfold a b localizedBoundaryOperator t g;ring
  have hPt:∀x,finiteMaxSq (fun i:Time N=>localizedTailOperator K S h (l i) f x)≤
      2*(finiteMaxSq (a x)+∑i,ENNReal.ofReal (‖b x i‖^2)):=by
    intro x
    simp_rw [←he]
    exact (finiteMaxSq_add (a x) (b x)).trans (mul_le_mul_right (add_le_add_right (finiteMaxSq_le_square_sum (b x)) _) _)
  refine (lintegral_mono hPt).trans ?_
  have hMS : Measurable (fun x : Plane => finiteMaxSq (a x) + ∑ i, ENNReal.ofReal (‖b x i‖^2)) :=
    (finiteMaxSq_measurable _ ha).fun_add (Finset.measurable_fun_sum _ (fun i _=>hb i))
  rw [lintegral_const_mul _ hMS,
    lintegral_add_left (finiteMaxSq_measurable _ ha),lintegral_finsetSum _ (fun i _=>hb i)]
  refine (mul_le_mul_right (add_le_add hAJ hE) 2).trans ?_
  rw [←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (C*J)])
end
end R324

end

/-! ## R324.ActualAnnularTailMaxAtom -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_summed_offset_tail_max_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S H:Finset ℤ)(hH:H.Nonempty)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>∑h∈H,localizedTailOperator K S h (l i) f x))≤
      ENNReal.ofReal ((offsetSumBudget m A J)^2):=by
  let w:H→ℝ:=fun h=>6000*offsetCost m A h*J
  have hw:∀h:H,0<w h:=fun h=>mul_pos (mul_pos (by norm_num) (offsetCost_pos m hA _)) hJ
  have hW:0<∑h:H,w h:=Finset.sum_pos (fun h _=>hw h) (by simpa using hH)
  have h:=actual_finite_weighted_sum_max_L2 volume
    (fun (h:H) x i=>localizedTailOperator K S h.1 (l i) f x)
    (fun h i=>(hf.localizedTail hmK hK S h.1 (l i)).continuous.measurable)
    w hw hW rfl
    (fun h=>by rw [←ENNReal.ofReal_pow (hw h).le];exact actual_localized_tail_max_L2 hmK hK hZero m hA hLA hAtom S h.1 l hl hf hJ hBudget)
  have he:∀x i,(∑h:H,localizedTailOperator K S h.1 (l i) f x)=∑h∈H,localizedTailOperator K S h (l i) f x:=by
    intro x i
    exact Finset.sum_attach H (fun h:ℤ=>localizedTailOperator K S h (l i) f x)
  simp_rw [he] at h
  rw [←ENNReal.ofReal_pow hW.le] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hW.le ?_ 2))
  unfold w offsetSumBudget offsetCost
  calc
    _=6000*A*J*∑h∈H,(offsetFactor m h).toReal:=by
      rw [Finset.mul_sum,←(Finset.sum_attach H (fun h:ℤ=>6000*A*J*(offsetFactor m h).toReal))]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (offsetFactor_real_sum m H) (by positivity)

theorem actual_annular_tail_max_atom_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>annularTail K S (l i) f x))≤
      ENNReal.ofReal ((offsetSumBudget m A J)^2):=by
  exact actual_finite_max_L2_ae_limit volume
    (fun n x i=>summedOffsetTail K S (l i) n f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.summedOffsetTail hmK hK S (l i) n).continuous.measurable)
    (Eventually.of_forall fun x i=>actual_summedOffset_tendsto hmK hK hZero S (l i) hf x) _
    (fun n=>actual_summed_offset_tail_max_L2 hmK hK hZero m hA hLA hAtom S
      (centeredOffsets n) (centeredOffsets_nonempty n) l hl hf hJ hBudget)
end
end R324

end

/-! ## R324.ActualLlogLAnnularTailMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

theorem actual_angular_cutoff_annularTail_max_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)(n:ℕ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x))≤
      ENNReal.ofReal ((angularTotalJumpBudget K J)^2):=by
  let w:Option (Fin n)→ℝ:=angularPieceJumpBudget K J
  have hw:∀i,0<w i:=angularPieceJumpBudget_pos K hJ
  have hW:0<∑i,w i:=Finset.sum_pos (fun i _=>hw i) ⟨none,Finset.mem_univ _⟩
  have hM:∀i:Option (Fin n),(∫⁻x,finiteMaxSq (fun k:Time N=>annularTail (angularPiece K i) S (l k) f x))≤
      ENNReal.ofReal (w i)^2:=by
    intro i
    rw [←ENNReal.ofReal_pow (hw i).le]
    cases i with
    | none=>
      have hmE:=angularLowBand_measurable hmK
      have h:=actual_annular_tail_max_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num)
        (angularJumpLow_cost_bounds hmK hK).1 (angularJumpLow_cost_bounds hmK hK).2 S l hl hf hJ hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change (offsetSumBudget 0 8 J)^2≤(7*offsetSumBudget 0 8 J)^2
      nlinarith only [sq_nonneg (offsetSumBudget 0 8 J)]
    | some m=>
      have hmE:=angularDyadicBand_measurable hmK m.1
      have h:=actual_annular_tail_max_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) (4*m.1+4) (angularJumpAtomA_pos K m.1)
        (angularJumpAtom_cost_bounds hmK hK m.1).1 (angularJumpAtom_cost_bounds hmK hK m.1).2 S l hl hf hJ hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change (offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2≤
        (7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2
      nlinarith only [sq_nonneg (offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)]
  have h:=actual_finite_weighted_sum_max_L2 volume
    (fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x)
    (fun i k=>(hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable)
    w hw hW rfl hM
  simp_rw [←actual_annularTail_cutoff_eq hmK hK S _ n hf] at h
  rw [←ENNReal.ofReal_pow hW.le] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hW.le (angularPieceJumpBudget_sum hmK hK hFin hJ n) 2))

theorem actual_LlogL_annularTail_max_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>annularTail K S (l i) f x))≤
      ENNReal.ofReal ((angularTotalJumpBudget K J)^2):=by
  exact actual_finite_max_L2_ae_limit volume
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (Eventually.of_forall fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x) _
    (fun n=>actual_angular_cutoff_annularTail_max_L2 hmK hK hFin S n l hl hf hJ hBudget)

theorem actual_LlogL_annularTail_max_L2_monotone {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:Monotone l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i:Time N=>annularTail K S (l i) f x))≤
      ENNReal.ofReal ((angularTotalJumpBudget K J)^2):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_right (by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)]
    ring
  have h:=actual_LlogL_annularTail_max_L2 hmK hK hZero hFin S L hL hf hJ hBudget
  refine (lintegral_mono (fun x=>?_)).trans h
  apply finiteMaxSq_le
  intro i
  simpa only [hEq i] using
    (finiteMaxSq_ge (fun j : Time M => annularTail K S (L j) f x) (e i))
end
end R324

end

/-! ## R324.ActualAnnulusAELimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- A.e. convergence transfers through actual finite integrable weighted
translation averages for uniformly bounded measurable inputs. The
null set is handled in the joint parameter/spatial measure. -/
theorem actual_shiftConvolution_ae_limit {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Plane}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤ M)(hLim:∀ᵐx:Plane∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>shiftConvolution ν w z (g n) x) atTop (𝓝 (shiftConvolution ν w z f x)):=by
  let E:=fun x:Plane=>Tendsto (fun n=>g n x) atTop (𝓝 (f x))
  have hE:MeasurableSet {x|E x}:=measurableSet_tendsto_fun hmg hmf
  have hP:∀p:P,∀ᵐx:Plane∂volume,E (x-z p):=by
    intro p
    have hMap:Measure.map (fun x:Plane=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z p)
    have hh:∀ᵐx:Plane ∂Measure.map (fun x:Plane=>x-z p) volume,E x:=by simpa only [hMap] using hLim
    exact (ae_map_iff (by fun_prop) hE).mp hh
  have hEM:MeasurableSet {p:Plane×P|E (p.1-z p.2)}:=
    (measurable_fst.sub (hmz.comp measurable_snd)) hE
  have hAP:∀ᵐx:Plane∂volume,∀ᵐp∂ν,E (x-z p):=
    (Measure.ae_ae_comm hEM).mpr (Eventually.of_forall hP)
  filter_upwards [hAP] with x hx
  unfold shiftConvolution
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖w p‖*M)
  · intro n
    exact (hmw.mul ((hmg n).comp (measurable_const.sub hmz))).aestronglyMeasurable
  · exact hw.norm.mul_const M
  · intro n
    exact Eventually.of_forall fun p=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM n _) (norm_nonneg _)
  · exact hx.mono fun p hp=>hp.const_mul (w p)

def physicalAnnulusMeasure (u v:ℝ):Measure (Circle×ℝ):=circleProb.prod (volume.restrict (Set.Ioc u v))
def physicalAnnulusShift (p:Circle×ℝ):Plane:=circularShift p.2 p.1
lemma physicalAnnulusShift_measurable:Measurable physicalAnnulusShift:=
  circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)
lemma physicalAnnulusWeight_integrable {K:Circle→ℂ}(hK:Integrable K circleProb){u v:ℝ}(hu:0<u):
    Integrable (annulusWeight K) (physicalAnnulusMeasure u v):=by
  have hI:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Set.Ioc u v)):=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖(r:ℂ)⁻¹‖ ≤ u⁻¹
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  exact hK.mul_prod hI
lemma actual_physicalAnnulus_eq_shift {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M){u v:ℝ}(hu:0<u)(x:Plane):
    euclideanPlaneAnnulus K f u v x=shiftConvolution (physicalAnnulusMeasure u v) (annulusWeight K) physicalAnnulusShift f x:=by
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*f (x-physicalAnnulusShift p))
      (physicalAnnulusMeasure u v):=by
    simpa only [mul_comm,Function.comp_def,Pi.sub_apply] using (physicalAnnulusWeight_integrable hK (v:=v) hu).bdd_mul_uniform
      (hmf.comp (measurable_const.sub physicalAnnulusShift_measurable)).aestronglyMeasurable ⟨M,fun p=>hM _⟩
  unfold shiftConvolution physicalAnnulusMeasure
  rw [integral_prod_symm _ hi]
  unfold euclideanPlaneAnnulus weightedRadialIntegral circularConvolution shiftConvolution
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  unfold annulusWeight physicalAnnulusShift
  ring
theorem actual_inputMollified_annulus_ae_limit {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M){u v:ℝ}(hu:0<u):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>euclideanPlaneAnnulus K (inputMollified f n) u v x) atTop
      (𝓝 (euclideanPlaneAnnulus K f u v x)):=by
  let ν:=physicalAnnulusMeasure u v
  haveI:SigmaFinite ν:=by unfold ν physicalAnnulusMeasure;infer_instance
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤ M:=fun n x=>inputMollified_bound hmf hM n x
  have h:=actual_shiftConvolution_ae_limit ν (annulusWeight_measurable hmK) (physicalAnnulusWeight_integrable hK hu)
    physicalAnnulusShift_measurable (inputMollified f) f hg hmf hBound (actual_inputMollified_ae_tendsto hmf hM)
  filter_upwards [h] with x hx
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK (hg _) (hBound _) hu x,actual_physicalAnnulus_eq_shift hmK hK hmf hM hu x]
  exact hx
end
end R324

end

/-! ## R324.ActualJumpAELimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]
variable {X:Type*}[MeasurableSpace X]
variable [MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
theorem actual_jump_L2_ae_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    {lam:ℝ}(hlam:0<lam)(B:ℝ≥0∞)
    (hBound:∀n,ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a n x) lam:ℝ≥0∞) ∂μ)≤B):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤B:=by
  let c:=ENNReal.ofReal (lam^2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  let F:ℕ→X→ℝ≥0∞:=fun n x=>(finiteJumpCount (a n x) lam:ℝ≥0∞)
  have hMe:∀n,Measurable (F n):=fun n=>jumpCount_ennreal_measurable _ (ha n) _
  have hPoint:∀ᵐx ∂μ,(finiteJumpCount (b x) lam:ℝ≥0∞)≤liminf (fun n=>F n x) atTop:=by
    filter_upwards [h] with x hx
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [finiteJumpCount_eventually_le_of_tendsto (fun n=>a n x) (b x) hx lam] with n hn
    change (finiteJumpCount (b x) lam:ℝ≥0∞)≤(finiteJumpCount (a n x) lam:ℝ≥0∞)
    exact_mod_cast hn
  have hB:∀n,(∫⁻x,F n x ∂μ)≤B/c:=by
    intro n
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).2
    rw [mul_comm]
    exact hBound n
  have hL:liminf (fun n=>∫⁻x,F n x ∂μ) atTop≤B/c:=by
    exact (liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)
  have hFin:(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤B/c:=
    (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le hMe).trans hL)
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).1 hFin
end
end R324

end

/-! ## R324.ActualPlanarBoundedJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma euclideanPlaneAnnulus_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u):
    Measurable (fun x=>euclideanPlaneAnnulus K f u v x):=by
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK hmf hM hu]
  unfold shiftConvolution
  have h:Measurable (fun p:Plane×(Circle×ℝ)=>annulusWeight K p.2*f (p.1-physicalAnnulusShift p.2)):=
    ((annulusWeight_measurable hmK).comp measurable_snd).mul
      (hmf.comp (measurable_fst.sub (physicalAnnulusShift_measurable.comp measurable_snd)))
  haveI:SigmaFinite (physicalAnnulusMeasure u v):=by unfold physicalAnnulusMeasure;infer_instance
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=physicalAnnulusMeasure u v)).measurable

theorem actual_planar_unit_jump_bounded_budget_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hAE:∀ᵐx:Plane∂volume,∀i:Time N,Tendsto
      (fun n=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x) atTop
      (𝓝 (euclideanPlaneAnnulus K f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>actual_inputMollified_annulus_ae_limit hmK hK hmf hM (hr0 i)
  apply actual_jump_L2_ae_limit volume (fun n x i=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x)
    (fun x i=>euclideanPlaneAnnulus K f (r i) R x)
    (fun n i=>euclideanPlaneAnnulus_measurable hmK hK (hg n) (hBound n) (hr0 i)) hAE hlam
  intro n
  have hI:∫⁻x,ENNReal.ofReal (‖inputMollifiedSchwartz hmf hM n x‖^2)≤ENNReal.ofReal (J^2):=
    (actual_inputMollified_L2_contraction hmf n).trans hInput
  exact actual_planar_unit_jump_all_radii_L2 hmK hZero hMod r hr hr0 R hR (inputMollifiedSchwartz hmf hM n) hJ hlam hI

/-- Actual uniform estimate with the exact input squared norm and no
auxiliary positive budget, for all bounded measurable planar data. -/
theorem actual_planar_unit_jump_bounded_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
  have hP:0<planarUnitJumpBudget:=by
    unfold planarUnitJumpBudget
    have h:=longUnitJumpBudget_pos
    exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<48*longUnitJumpBudget^2 by positivity)).trans_le le_self_add)))
  by_cases hF:F=⊤
  · change _≤planarUnitJumpBudget*F
    rw [hF,ENNReal.mul_top hP.ne']
    exact le_top
  let J:ℕ→ℝ:=fun n=>Real.sqrt (F.toReal+1/((n:ℝ)+1))
  have hJ:∀n,0<J n:=fun n=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀n,J n^2=F.toReal+1/((n:ℝ)+1):=fun n=>Real.sq_sqrt (by positivity)
  have hI:∀n,F≤ENNReal.ofReal (J n^2):=by
    intro n
    rw [hEq,←ENNReal.ofReal_toReal hF,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((n:ℝ)+1) by positivity))
  have hAll:∀n,ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J n^2):=fun n=>
    actual_planar_unit_jump_bounded_budget_L2 hmK hZero hMod r hr hr0 R hR hmf hM (hJ n) hlam (hI n)
  have hT:Tendsto (fun n=>planarUnitJumpBudget*ENNReal.ofReal (J n^2)) atTop (𝓝 (planarUnitJumpBudget*F)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun n:ℕ=>F.toReal+1/((n:ℝ)+1)) atTop (𝓝 F.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add F.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hF] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr planarUnitJumpBudget_finite)
  exact ge_of_tendsto hT (Eventually.of_forall hAll)
end
end R324

end

/-! ## R324.ActualFrameAdmissible -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
variable {n:ℕ}
lemma actualModular_bound_of_real_modular {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {g:X→ℂ}{a B:ℝ}(ha:0<a)(hB:0≤B)(hI:Integrable (fun x=>Phi (‖g x‖/a)) μ)
    (hMod:(∫x,Phi (‖g x‖/a) ∂μ)≤B):
    orliczModular μ g (a*max 1 B)≤1:=by
  by_cases h:B≤1
  · rw [max_eq_left h,mul_one,orliczModular_eq_of_integrable ha hI]
    exact ENNReal.ofReal_le_one.mpr (hMod.trans h)
  · have hB':1<B:=lt_of_not_ge h
    have hP:0<a*B:=mul_pos ha (zero_lt_one.trans hB')
    rw [max_eq_right hB'.le]
    unfold orliczModular
    have hM:(∫⁻x,ENNReal.ofReal (Phi (‖g x‖/(a*B))) ∂μ)≤
        ∫⁻x,ENNReal.ofReal (Phi (‖g x‖/a)/B) ∂μ:=by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (Phi (‖g x‖/(a*B)))≤ENNReal.ofReal (Phi (‖g x‖/a)/B)
      rw [←div_div]
      exact ENNReal.ofReal_le_ofReal (Phi_div_le_div_Phi (div_nonneg (norm_nonneg _) ha.le) hB'.le)
    refine hM.trans ?_
    rw [←ofReal_integral_eq_lintegral_ofReal (hI.div_const B) (Eventually.of_forall fun x=>div_nonneg
      (Phi_nonneg (div_nonneg (norm_nonneg _) ha.le)) hB),integral_div]
    exact ENNReal.ofReal_le_one.mpr ((div_le_one (zero_lt_one.trans hB')).mpr hMod)

def frameScale (Ω:Vec (n+2)→ℂ)(a:ℝ)(Q:O (n+2)):ℝ:=2*a*max 1 (frameBudget Ω a Q)

lemma frameScale_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω){a:ℝ}(ha:0<a):
    Measurable (frameScale Ω a):=measurable_const.mul (measurable_const.max (frameBudget_measurable hm ha))

lemma frameScale_pos (Ω:Vec (n+2)→ℂ){a:ℝ}(ha:0<a)(Q:O (n+2)):0<frameScale Ω a Q:=
  mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))

theorem frameScale_admissible_ae {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)
    {a:ℝ}(ha:0<a)(hMod:orliczModular (sphereLaw n) Ω a≤1):
    ∀ᵐQ∂orthoHaar (n+2),orliczModular circleProb (frameKernelComplex Ω Q) (frameScale Ω a Q)≤1:=by
  have hFin:orliczModular (sphereLaw n) Ω a<⊤:=hMod.trans_lt ENNReal.one_lt_top
  have hΦI:=orliczModular_integrable hm ha hFin
  have hΩI:=orlicz_g_integrable hm ha hFin
  have hM:MeasurePreserving (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb) (sphereLaw n):=
    ⟨frameDir_measurable,actual_frame_marginal n⟩
  have hΦP:Integrable (fun p:O (n+2)×Circle=>Phi (‖Ω (frameDir n p.1 p.2)‖/a))
      ((orthoHaar (n+2)).prod circleProb):=(hM.integrable_comp hΦI.aestronglyMeasurable).mpr hΦI
  filter_upwards [frame_angular_ae_integrable hΩI,hΦP.prod_right_ae] with Q hQ hΦ
  have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):=(frame_angular_measurable hm).comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI,hM'⟩:=circleKernel_actual_modular hmQ hQ ha hΦ (angleLaw n)
  exact actualModular_bound_of_real_modular (by positivity:0<2*a) (frameBudget_nonneg Ω ha Q) hI hM'

lemma frameScale_integrable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω){a:ℝ}(ha:0<a)
    (hMod:orliczModular (sphereLaw n) Ω a≤1):Integrable (frameScale Ω a) (orthoHaar (n+2)):=by
  have hI:Integrable (frameBudget Ω a) (orthoHaar (n+2)):=(frame_actual_orlicz_budget hm ha hMod).1
  have hB:Integrable (fun Q=>1+frameBudget Ω a Q) (orthoHaar (n+2)):=(integrable_const _).add hI
  have hM:Integrable (fun Q=>max 1 (frameBudget Ω a Q)) (orthoHaar (n+2)):=
    hB.mono' (measurable_const.max (frameBudget_measurable hm ha)).aestronglyMeasurable
      (Eventually.of_forall fun Q=>by rw [Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))];
                                        exact max_le (le_add_of_nonneg_right (frameBudget_nonneg Ω ha Q)) (le_add_of_nonneg_left zero_le_one))
  exact hM.const_mul _
end
end R324

end

/-! ## R324.ActualPlanarJumpSlice -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {n N:ℕ}

/-- Literal finite-annulus planar estimate, recorded as the precise
outstanding analytic theorem. Its use in the transfer is conditional until
this proposition itself is proved in Lean. -/
def PlanarFiniteJumpAt (s C:ℝ):Prop:=
  ∀(N:ℕ)(ε:Time N→ℝ)(R:ℝ),Monotone ε→(∀i,0<ε i∧ε i<R)→
  ∀(K:Circle→ℂ)(g:Vec 2→ℂ),Measurable K→Measurable g→(∫z,K z ∂circleProb)=0→
  (∃M:ℝ,∀x,‖g x‖≤M)→∀(A u:ℝ),0<A→0<u → orliczModular circleProb K A≤1→
    (∫⁻x,(finiteJumpCount (fun i=>planeAnnulus K g (ε i) R x) u:ℝ≥0∞)^s ∂volume)≤
      ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻x,ENNReal.ofReal (‖g x‖^(2*s)) ∂volume)

lemma frame_slice_measurable (Q:O (n+2)){f:Vec (n+2)→ℂ}(hm:Measurable f)(y:Vec n):
    Measurable (sliceFunction Q f y):=
  hm.comp ((frameChart_volume_preserving Q).measurable.comp (measurable_id.prodMk measurable_const))

/-- Actual Fubini lift of the planar finite jump estimate to every fixed
orthogonal frame. No unproved geometry/slice factor is present. -/
theorem actual_planar_jump_slice {s C:ℝ}(hPlane:PlanarFiniteJumpAt s C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A u:ℝ}(hA:0<A)(hu:0<u)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1):
    (∫⁻x,(finiteJumpCount (fun i=>planarTruncation Ω f Q (ε i) R x) u:ℝ≥0∞)^s ∂volume)≤
      ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻x,ENNReal.ofReal (‖f x‖^(2*s)) ∂volume):=by
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i=>planarTruncation Ω f Q (ε i) R x) u:ℝ≥0∞)^s
  let G:Vec (n+2)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^(2*s))
  have hF:Measurable F:=(jumpCount_ennreal_measurable _
    (fun i=>(planarTruncation_joint_measurable hmΩ hmf (ε i) R).comp (measurable_const.prodMk measurable_id)) u).pow_const s
  have hG:Measurable G:=(hmf.norm.pow_const _).ennreal_ofReal
  have hMP:=frameChart_volume_preserving Q
  have hEqF:(∫⁻x,F x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,F (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
  have hEqG:(∫⁻x,G x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,G (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hG hMP.measurable]
  change (∫⁻x,F x ∂volume)≤ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻x,G x ∂volume)
  rw [hEqF,hEqG]
  change (∫⁻z,(F ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))≤
    ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻z,(G ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))
  rw [lintegral_prod_symm _ (hF.comp hMP.measurable).aemeasurable,
      lintegral_prod_symm _ (hG.comp hMP.measurable).aemeasurable]
  rw [←lintegral_const_mul'' _ (Measurable.lintegral_prod_left' (hG.comp hMP.measurable)).aemeasurable]
  apply lintegral_mono
  intro y
  have hKP:Measurable (frameKernelComplex Ω Q):=
    (frameKernel_joint_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hGP:Measurable (sliceFunction Q f y):=frame_slice_measurable Q hmf y
  have hB:∃M:ℝ,∀x:Vec 2,‖sliceFunction Q f y x‖≤M:=⟨M,fun x=>hM _⟩
  have hh:=hPlane N ε R hε hR (frameKernelComplex Ω Q) (sliceFunction Q f y) hKP hGP hKzero hB A u hA hu hMod
  simpa only [F,G,Function.comp_apply,actual_slice_planarTruncation,sliceFunction] using hh

lemma min_mul_max (s:ℝ):min 1 s * max 1 s=s:=by
  rcases le_total (1 : ℝ) s with h | h
  · rw [min_eq_left h, max_eq_right h, one_mul]
  · rw [min_eq_right h, max_eq_left h, mul_one]

/-- Literal positive moment version of the slice estimate, using a real
bound L on the actual L^{2s} norm of the entire input. -/
theorem actual_planar_jump_slice_budget {s C:ℝ}(hs:0<s)(hC:0<C)(hPlane:PlanarFiniteJumpAt s C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A u L:ℝ}(hA:0<A)(hu:0<u)(hL:0<L)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^(2*s)) ∂volume)≤ENNReal.ofReal (L^(2*s))):
    positiveMoment volume s (fun x=>(finiteJumpCount (fun i=>planarTruncation Ω f Q (ε i) R x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((C*A*L/u)^(2*min 1 s)):=by
  apply (positiveMoment_le_iff volume hs _ _).2
  refine (actual_planar_jump_slice hPlane ε R hε hR hmΩ hmf hM Q hKzero hA hu hMod).trans ?_
  refine (mul_le_mul_right hInput _).trans ?_
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),ofReal_rpow_pos _ (Real.rpow_nonneg (by positivity) _) (by positivity),
      ←Real.mul_rpow (by positivity) hL.le,←Real.rpow_mul (by positivity)]
  have he:2*min 1 s*max 1 s=2*s:=by rw [mul_assoc,min_mul_max]
  rw [he]
  have hE:C*A/u*L=C*A*L/u:=by ring
  rw [hE]
end
end R324

end

/-! ## R324.ActualDimFreeJumpTransfer -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {n N:ℕ}

/-- The actual dimension-free finite jump transfer, conditional solely on
the explicitly stated planar estimate (DHL analytic input). All geometry,
cost, Haar, Fubini, nonlinear averaging, actual count and conjugacy are
kernel-proved in the imports. This is not a declaration of the full paper
until PlanarFiniteJumpAt is discharged. -/
theorem actual_dim_free_finite_jump_transfer {s r C:ℝ}(hs:0<s)(hr:1≤r)(hr2:r<2)
    (hrs:1≤r*s)(hC:0<C)(hPlane:PlanarFiniteJumpAt s C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^(2*s)) ∂volume)≤ENNReal.ofReal (L^(2*s))):
    positiveMoment volume s (fun x=>(finiteJumpCount (fun i=>angularTruncation Ω f (ε i) R x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((4*C*A*L/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  have hΩ:Integrable Ω (sphereLaw n):=
    orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:O (n+2)×Vec (n+2)→Time N→ℂ:=fun p i=>planarTruncation Ω f p.1 (ε i) R p.2
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>planarTruncation_joint_measurable hmΩ hmf _ _
  have hai:∀x i,Integrable (fun Q=>a (Q,x) i) (orthoHaar (n+2)):=fun x i=>
    planarTruncation_integrable_frame hmΩ hΩ hmf hM x (hR i).1 (hR i).2
  let w:O (n+2)→ℝ:=fun Q=>C*frameScale Ω A Q*L
  have hw:Measurable w:=(measurable_const.mul (frameScale_measurable hmΩ hA)).mul_const L
  have hwP:∀Q,0<w Q:=fun Q=>mul_pos (mul_pos hC (frameScale_pos Ω hA Q)) hL
  have hwI:Integrable w (orthoHaar (n+2)):=
    ((frameScale_integrable hmΩ hA hMod).const_mul C).mul_const L
  let H:ℝ:=∫Q,w Q ∂orthoHaar (n+2)
  have hH:0<H:=by
    have hLower:∀Q,C*(2*A)*L≤w Q:=by
      intro Q
      unfold w frameScale
      apply mul_le_mul_of_nonneg_right _ hL.le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hh:=integral_mono (integrable_const (C*(2*A)*L)) hwI hLower
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact (by positivity:0<C*(2*A)*L).trans_le hh
  have hHB:H≤4*C*A*L:=by
    unfold H w
    rw [integral_mul_const,integral_const_mul]
    have hh:∫Q,frameScale Ω A Q ∂orthoHaar (n+2)≤4*A:=(frame_actual_orlicz_budget hmΩ hA hMod).2.2.2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hL.le).trans_eq (by ring)
  have hInt:(∫⁻Q,ENNReal.ofReal (w Q) ∂orthoHaar (n+2))=ENNReal.ofReal H:=
    (ofReal_integral_eq_lintegral_ofReal hwI (Eventually.of_forall fun Q=>(hwP Q).le)).symm
  have hJ:∀ᵐQ∂orthoHaar (n+2),∀u,0<u→positiveMoment volume s
      (fun x=>(finiteJumpCount (a (Q,x)) u:ℝ≥0∞))≤ENNReal.ofReal ((w Q/u)^(2*min 1 s)):=by
    filter_upwards [actual_frame_kernel_mean_zero hmΩ hΩ,frameScale_admissible_ae hmΩ hA hMod] with Q hQ hS
    intro u hu
    exact actual_planar_jump_slice_budget hs hC hPlane ε R hε hR hmΩ hmf hM Q hQ.2 (frameScale_pos Ω hA Q) hu hL hS hInput
  have hAvg:=actual_weighted_finite_jump_average volume (orthoHaar (n+2)) a ha hai w hw hwP H hH hInt hr hr2 hs hrs hlam hJ
  have hEq:∀x i,angularTruncation Ω f (ε i) R x=∫Q,a (Q,x) i ∂orthoHaar (n+2):=fun x i=>
    actual_radial_annulus_representation hmΩ hΩ hZero hmf hM x (hR i).1 (hR i).2
  simp_rw [hEq]
  have hFac:ENNReal.ofReal ((H/lam)^(2*min 1 s))≤ENNReal.ofReal ((4*C*A*L/lam)^(2*min 1 s)):=ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_nonneg hH.le hlam.le) (div_le_div_of_nonneg_right hHB hlam.le) (mul_nonneg (by norm_num) (le_min zero_le_one hs.le)))
  exact hAvg.trans (mul_le_mul_left hFac (geometricJumpFactor r s))
end
end R324

end

/-! ## R324.ActualPlanarRawJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem actual_planar_unit_jump_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>planeAnnulus K g (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_ofLp (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i x,euclideanPlaneAnnulus K f (r i) R x=planeAnnulus K g (r i) R (e x):=by
    intro i x
    rw [actual_euclideanPlaneAnnulus_eq hmK hK hmf hfB (hr0 i) (hR i)]
    congr 1
  have h:=actual_planar_unit_jump_bounded_L2 hmK hZero hMod r hr hr0 R hR hmf hfB hlam
  simp_rw [he] at h
  let F:Vec 2→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i=>planeAnnulus K g (r i) R x) lam:ℝ≥0∞)
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^2)
  have hF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R) _
  have hG:Measurable G:=hmg.norm.pow_const 2 |>.ennreal_ofReal
  change ENNReal.ofReal (lam^2)*(∫⁻x:Plane,F (e x))≤planarUnitJumpBudget*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h

def planarJumpC2:ℝ:=Real.sqrt planarUnitJumpBudget.toReal
lemma planarUnitJumpBudget_pos:0<planarUnitJumpBudget:=by
  unfold planarUnitJumpBudget
  have h:=longUnitJumpBudget_pos
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<48*longUnitJumpBudget^2 by positivity)).trans_le le_self_add)))
lemma planarJumpC2_pos:0<planarJumpC2:=
  Real.sqrt_pos.mpr (ENNReal.toReal_pos planarUnitJumpBudget_pos.ne' planarUnitJumpBudget_finite)
lemma planarJumpC2_squared:ENNReal.ofReal (planarJumpC2^2)=planarUnitJumpBudget:=by
  unfold planarJumpC2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal planarUnitJumpBudget_finite]

lemma planeAnnulus_kernel_smul (K:Circle→ℂ)(g:Vec 2→ℂ)(c:ℝ)(u v:ℝ)(x:Vec 2):
    planeAnnulus (fun z=>c•K z) g u v x=c•planeAnnulus K g u v x:=by
  unfold planeAnnulus
  simp_rw [smul_mul_assoc,integral_smul]

/-- The exact literal all-bounded-measurable planar jump proposition
at p=2, every positive admissible Luxemburg scale, discharged rather
than used as a premise in the dimension-free transfer. -/
theorem actual_PlanarFiniteJumpAt_two:PlanarFiniteJumpAt 1 planarJumpC2:=by
  intro N r R hr hR K g hmK hmg hZero hB A u hA hu hMod
  obtain ⟨M,hM⟩:=hB
  let c:=A⁻¹
  have hc:0<c:=inv_pos.mpr hA
  let Q:Circle→ℂ:=fun z=>c•K z
  have hmQ:Measurable Q:=by exact hmK.const_smul c
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,c,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_jump_raw_L2 hmQ hQ0 hQM r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le) hmg hM
    (show 0<u*c by positivity)
  have he:∀x i,planeAnnulus Q g (r i) R x=c•planeAnnulus K g (r i) R x:=fun x i=>planeAnnulus_kernel_smul K g c _ _ _
  simp_rw [he,finiteJumpCount_smul _ hc,show u*c/c=u by field_simp] at h
  let U:ℝ≥0∞:=∫⁻x,(finiteJumpCount (fun i=>planeAnnulus K g (r i) R x) u:ℝ≥0∞)
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖g x‖^2)
  change ENNReal.ofReal ((u*c)^2)*U≤planarUnitJumpBudget*F at h
  simp only [ENNReal.rpow_one,mul_one,Real.rpow_two]
  change U≤ENNReal.ofReal ((planarJumpC2*A/u)^2)*F
  have hp:0<ENNReal.ofReal ((u*c)^2):=ENNReal.ofReal_pos.mpr (by positivity)
  apply (ENNReal.mul_le_mul_iff_right hp.ne' ENNReal.ofReal_ne_top).1
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
  have he' : (u*c)^2*(planarJumpC2*A/u)^2=planarJumpC2^2:=by unfold c;field_simp <;> ring
  rw [he',planarJumpC2_squared]
  exact h

/-- Unconditional dimension-free p=2 finite jump on actual O(d) frame
average, with explicit common constants; arbitrary bounded measurable
input and mean-zero LlogL angular kernel. -/
theorem actual_dim_free_finite_jump_L2 {n N:ℕ}
    (r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)
    (hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≤ENNReal.ofReal (L^2)):
    positiveMoment volume 1 (fun x=>(finiteJumpCount (fun i=>angularTruncation Ω f (r i) R x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  simpa only [min_self,mul_one,Real.rpow_two] using actual_dim_free_finite_jump_transfer (r:=1) (s:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) planarJumpC2_pos actual_PlanarFiniteJumpAt_two
    r R hr hR hmΩ hmf hZero hM hA hL hlam hMod (by simpa only [mul_one,Real.rpow_two] using hInput)
end
end R324

end

/-! ## R324.ActualPlanarAllRadiiMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def finiteAnnulusMaxSq (K:Circle→ℂ)(f:Plane→ℂ){N:ℕ}(r:Time N→ℝ)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun p:Interval N=>ENNReal.ofReal (‖euclideanPlaneAnnulus K f (r p.1) (r p.2) x‖^2))

def planarUnitMaxBudget:ℝ≥0∞:=8*(ENNReal.ofReal (longUnitJumpBudget^2)+shortUnitBudget^2)
lemma planarUnitMaxBudget_finite:planarUnitMaxBudget≠⊤:=by
  unfold planarUnitMaxBudget
  apply ENNReal.mul_ne_top (by norm_num)
  have hS:shortUnitBudget≠⊤:=by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.pow_ne_top hS⟩
lemma planarUnitMaxBudget_pos:0<planarUnitMaxBudget:=by
  unfold planarUnitMaxBudget
  have h:=longUnitJumpBudget_pos
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<longUnitJumpBudget^2 by positivity)).trans_le le_self_add)))

/-- Strong L² maximal of every finite set of actual physical truncation
pairs, both inner and outer endpoints varying. No weak-jump replacement. -/
theorem actual_planar_unit_max_all_pairs_class_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤b:=show k i+1≤k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (long x)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=finiteMaxSq_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable)
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hSMax:∀x,finiteMaxSq (short x)≤V x:=by
    intro x
    apply finiteMaxSq_le
    intro i
    exact (radialShortError_one hmK hf.continuous.measurable (hr0 i) x).trans
      (Finset.single_le_sum (f:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f x) (fun _ _=>bot_le) (hS i))
  have hNeg:∀x,finiteMaxSq (fun i=>-short x i)=finiteMaxSq (short x):=fun x=>by simp only [finiteMaxSq,norm_neg]
  have hTail:∀x,finiteMaxSq (fun i=>euclideanPlaneAnnulus K f (r i) B x)≤2*(U x+V x):=by
    intro x
    simp_rw [he,sub_eq_add_neg]
    refine (finiteMaxSq_add (long x) (fun i=>-short x i)).trans ?_
    rw [hNeg x]
    exact mul_le_mul_right (add_le_add_right (hSMax x) _) _
  have hPt:∀x,finiteAnnulusMaxSq K f r x≤8*(U x+V x):=by
    intro x
    unfold finiteAnnulusMaxSq
    apply Finset.sup_le
    intro p hp
    by_cases h:p.1≤p.2
    · have hEq:=actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (hr0 p.1) (hr h) (hB p.2)
      rw [show euclideanPlaneAnnulus K f (r p.1) (r p.2) x=euclideanPlaneAnnulus K f (r p.1) B x-euclideanPlaneAnnulus K f (r p.2) B x by rw [←hEq];ring]
      let z:=fun i:Time N=>euclideanPlaneAnnulus K f (r i) B x
      have hh:‖z p.1-z p.2‖^2≤2*(‖z p.1‖^2+‖z p.2‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖z p.1‖-‖z p.2‖)])
      refine (ENNReal.ofReal_le_ofReal hh).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      refine (mul_le_mul_right (add_le_add (finiteMaxSq_ge z p.1) (finiteMaxSq_ge z p.2)) 2).trans ?_
      exact (mul_le_mul_right (add_le_add (hTail x) (hTail x)) 2).trans_eq (by ring)
    · have hRr:r p.2≤r p.1:=hr (le_of_not_ge h)
      have hEmpty:Set.Ioc (r p.1) (r p.2)=∅:=Set.Ioc_eq_empty (not_lt_of_ge hRr)
      simp [euclideanPlaneAnnulus,weightedRadialIntegral,hEmpty]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hU.fun_add hV),lintegral_add_left hU]
  have hLong:(∫⁻x,U x)≤ENNReal.ofReal ((longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_max_L2_monotone hmK hK hZero hFin S k hk hf hJ hInput).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2))
  have hShort:(∫⁻x,V x) ≤ shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy_class hmK hZero hMod S hf).trans (mul_le_mul_right hInput _)
  refine (mul_le_mul_right (add_le_add hLong hShort) 8).trans_eq ?_
  have hE:ENNReal.ofReal ((longUnitJumpBudget*J)^2)=ENNReal.ofReal (longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitMaxBudget
  ring
end
end R324

end

/-! ## R324.ActualPlanarBoundedMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

lemma finiteAnnulusMaxSq_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr0:∀i,0<r i):
    Measurable (finiteAnnulusMaxSq K f r):=by
  unfold finiteAnnulusMaxSq
  have h:∀S:Finset (Interval N),Measurable (fun x=>S.sup (fun p=>ENNReal.ofReal (‖euclideanPlaneAnnulus K f (r p.1) (r p.2) x‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Plane=>(0:ℝ≥0∞)))
    | @insert p S hp ih=>
      simp_rw [Finset.sup_insert]
      exact ((euclideanPlaneAnnulus_measurable hmK hK hmf hM (hr0 p.1)).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _

theorem actual_planar_unit_max_bounded_budget_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {J:ℝ}(hJ:0<J)(hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*ENNReal.ofReal (J^2):=by
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hAE:∀ᵐx:Plane∂volume,∀p:Interval N,Tendsto
      (fun n=>euclideanPlaneAnnulus K (inputMollified f n) (r p.1) (r p.2) x) atTop
      (𝓝 (euclideanPlaneAnnulus K f (r p.1) (r p.2) x)):=by
    rw [Filter.eventually_all]
    exact fun p=>actual_inputMollified_annulus_ae_limit hmK hK hmf hM (hr0 p.1)
  let F:ℕ→Plane→ℝ≥0∞:=fun n=>finiteAnnulusMaxSq K (inputMollified f n) r
  have hF:∀n,Measurable (F n):=fun n=>finiteAnnulusMaxSq_measurable hmK hK (hg n) (hBound n) r hr0
  have hP:∀ᵐx:Plane∂volume,finiteAnnulusMaxSq K f r x≤liminf (fun n=>F n x) atTop:=by
    filter_upwards [hAE] with x hx
    unfold finiteAnnulusMaxSq
    apply Finset.sup_le
    intro p hp
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx p).norm.pow 2)
    rw [←ht.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n=>Finset.le_sup (f:=fun q:Interval N=>ENNReal.ofReal
      (‖euclideanPlaneAnnulus K (inputMollified f n) (r q.1) (r q.2) x‖^2)) (Finset.mem_univ p))
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hF).trans ?_)
  have hAll:∀n,(∫⁻x,F n x)≤planarUnitMaxBudget*ENNReal.ofReal (J^2):=by
    intro n
    have hI:∫⁻x,ENNReal.ofReal (‖inputMollifiedSchwartz hmf hM n x‖^2)≤ENNReal.ofReal (J^2):=
      (actual_inputMollified_L2_contraction hmf n).trans hInput
    exact actual_planar_unit_max_all_pairs_class_L2 hmK hZero hMod r hr hr0
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ hI
  exact (liminf_le_liminf (Eventually.of_forall hAll)).trans_eq (liminf_const _)

theorem actual_planar_unit_max_bounded_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M):
    (∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
  by_cases hF:F=⊤
  · change _≤planarUnitMaxBudget*F
    rw [hF,ENNReal.mul_top planarUnitMaxBudget_pos.ne']
    exact le_top
  let J:ℕ→ℝ:=fun n=>Real.sqrt (F.toReal+1/((n:ℝ)+1))
  have hJ:∀n,0<J n:=fun n=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀n,J n^2=F.toReal+1/((n:ℝ)+1):=fun n=>Real.sq_sqrt (by positivity)
  have hI:∀n,F≤ENNReal.ofReal (J n^2):=by
    intro n
    rw [hEq,←ENNReal.ofReal_toReal hF,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((n:ℝ)+1) by positivity))
  have hAll:∀n,(∫⁻x,finiteAnnulusMaxSq K f r x)≤planarUnitMaxBudget*ENNReal.ofReal (J n^2):=fun n=>
    actual_planar_unit_max_bounded_budget_L2 hmK hZero hMod r hr hr0 hmf hM (hJ n) (hI n)
  have hT:Tendsto (fun n=>planarUnitMaxBudget*ENNReal.ofReal (J n^2)) atTop (𝓝 (planarUnitMaxBudget*F)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun n:ℕ=>F.toReal+1/((n:ℝ)+1)) atTop (𝓝 F.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add F.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hF] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr planarUnitMaxBudget_finite)
  exact ge_of_tendsto hT (Eventually.of_forall hAll)
end
end R324

end

/-! ## R324.ActualPlanarRawMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def finiteRawAnnulusMaxSq (K:Circle→ℂ)(g:Vec 2→ℂ){N:ℕ}(r:Time N→ℝ)(x:Vec 2):ℝ≥0∞:=
  Finset.univ.sup (fun p:Interval N=>ENNReal.ofReal (‖planeAnnulus K g (r p.1) (r p.2) x‖^2))
lemma finiteRawAnnulusMaxSq_measurable {K:Circle→ℂ}{g:Vec 2→ℂ}(hmK:Measurable K)(hmg:Measurable g)
    {N:ℕ}(r:Time N→ℝ):Measurable (finiteRawAnnulusMaxSq K g r):=by
  unfold finiteRawAnnulusMaxSq
  have h:∀S:Finset (Interval N),Measurable (fun x=>S.sup (fun p=>ENNReal.ofReal
    (‖planeAnnulus K g (r p.1) (r p.2) x‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Vec 2=>(0:ℝ≥0∞)))
    | @insert p S hp ih=>
      simp_rw [Finset.sup_insert]
      exact ((planeAnnulus_measurable hmK hmg (r p.1) (r p.2)).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _

lemma actual_euclideanPlaneAnnulus_eq_all {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){u v:ℝ}(hu:0<u)(x:Plane):
    euclideanPlaneAnnulus K f u v x=planeAnnulus K (fun y=>f ((WithLp.equiv 2 (Fin 2→ℝ)).symm y))
      u v ((WithLp.equiv 2 (Fin 2→ℝ)) x):=by
  by_cases h:u≤v
  · exact actual_euclideanPlaneAnnulus_eq hmK hK hmf hM hu h x
  · have he:Set.Ioc u v=∅:=Set.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h))
    simp [euclideanPlaneAnnulus,weightedRadialIntegral,planeAnnulus,radialResponse,he]

theorem actual_planar_unit_max_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M):
    (∫⁻x,finiteRawAnnulusMaxSq K g r x)≤planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_ofLp (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i j x,euclideanPlaneAnnulus K f (r i) (r j) x=planeAnnulus K g (r i) (r j) (e x):=by
    intro i j x
    rw [actual_euclideanPlaneAnnulus_eq_all hmK hK hmf hfB (hr0 i) x]
    congr 1
  have h:=actual_planar_unit_max_bounded_L2 hmK hZero hMod r hr hr0 hmf hfB
  have heF:∀x,finiteAnnulusMaxSq K f r x=finiteRawAnnulusMaxSq K g r (e x):=by
    intro x
    unfold finiteAnnulusMaxSq finiteRawAnnulusMaxSq
    simp_rw [he]
  simp_rw [heF] at h
  let F:Vec 2→ℝ≥0∞:=finiteRawAnnulusMaxSq K g r
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^2)
  have hF:Measurable F:=finiteRawAnnulusMaxSq_measurable hmK hmg r
  have hG:Measurable G:=hmg.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x:Plane,F (e x))≤planarUnitMaxBudget*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h

lemma finiteRawAnnulusMaxSq_scale (K:Circle→ℂ)(g:Vec 2→ℂ){N:ℕ}(r:Time N→ℝ)(x:Vec 2){c:ℝ}(hc:0≤c):
    finiteRawAnnulusMaxSq (fun z=>c•K z) g r x=ENNReal.ofReal (c^2)*finiteRawAnnulusMaxSq K g r x:=by
  unfold finiteRawAnnulusMaxSq
  simp_rw [planeAnnulus_kernel_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖planeAnnulus K g (r p.1) (r p.2) x‖^2)
  let C:=ENNReal.ofReal (c^2)
  have h:∀S:Finset (Interval N),S.sup (fun p=>C*F p)=C*S.sup F:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert p S hp ih=>
      rw [Finset.sup_insert,Finset.sup_insert,ih]
      rcases le_total (F p) (S.sup F) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_right h _)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_right h _)]
  exact h _

/-- Genuine strong p=2 maximal estimate over arbitrary finite sets of
inner and outer positive radii, every bounded measurable raw-plane datum,
true mean-zero angular LlogL normalized at arbitrary scale. -/
theorem actual_planar_max_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M):
    (∫⁻x,finiteRawAnnulusMaxSq K g r x)≤
      planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let Q:Circle→ℂ:=fun z=>A⁻¹•K z
  have hmQ:Measurable Q:=by exact hmK.const_smul A⁻¹
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_max_raw_L2 hmQ hQ0 hQM r hr hr0 hmg hM
  have he:∀x,finiteRawAnnulusMaxSq Q g r x=ENNReal.ofReal (A⁻¹^2)*finiteRawAnnulusMaxSq K g r x:=
    fun x=>finiteRawAnnulusMaxSq_scale K g r x (inv_nonneg.mpr hA.le)
  simp_rw [he] at h
  rw [lintegral_const_mul _ (finiteRawAnnulusMaxSq_measurable hmK hmg r)] at h
  have hC:ENNReal.ofReal (A⁻¹^2)*ENNReal.ofReal (A^2)=1:=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    have he:(A⁻¹)^2*A^2=1:=by field_simp
    rw [he,ENNReal.ofReal_one]
  apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0<A⁻¹^2 by positivity))) ENNReal.ofReal_ne_top).1
  calc
    _≤planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=h
    _=ENNReal.ofReal (A⁻¹^2)*(planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2))) :=by
      rw [show ENNReal.ofReal (A⁻¹^2)*(planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2)))=
        (ENNReal.ofReal (A⁻¹^2)*ENNReal.ofReal (A^2))*(planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖g x‖^2))) by ring,hC,one_mul]
end
end R324

end

/-! ## R324.ActualWeightedFamilyMaxAverage -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def familyMaxSq {I:Type*}[Fintype I](a:I→ℂ):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^2))
lemma familyMaxSq_ge {I:Type*}[Fintype I](a:I→ℂ)(i:I):ENNReal.ofReal (‖a i‖^2)≤familyMaxSq a:=
  Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (Finset.mem_univ _)
lemma familyMaxSq_le {I:Type*}[Fintype I](a:I→ℂ){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^2)≤B):familyMaxSq a≤B:=
  Finset.sup_le (fun i _=>h i)
lemma familyMaxSq_measurable {I X:Type*}[Fintype I][MeasurableSpace X]
    (a:X→I→ℂ)(ha:∀i,Measurable (fun x=>a x i)):Measurable (fun x=>familyMaxSq (a x)):=by
  unfold familyMaxSq
  have h:∀S:Finset I,Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _
lemma familyMaxSq_smul {I:Type*}[Fintype I](a:I→ℂ){c:ℝ}(hc:0≤c):
    familyMaxSq (fun i=>c•a i)=ENNReal.ofReal (c^2)*familyMaxSq a:=by
  unfold familyMaxSq
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:I→ℝ≥0∞:=fun i=>ENNReal.ofReal (‖a i‖^2)
  let C:=ENNReal.ofReal (c^2)
  have h:∀S:Finset I,S.sup (fun p=>C*F p)=C*S.sup F:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert p S hp ih=>
      rw [Finset.sup_insert,Finset.sup_insert,ih]
      rcases le_total (F p) (S.sup F) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_right h _)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_right h _)]
  exact h _

/-- Actual weighted family maximal L² under Bochner averaging. Positive
cost tilt is identical to the jump theorem; probability Jensen and
genuine Fubini replace quasi-seminorm averaging. -/
theorem actual_weighted_family_max_average_L2 {X Y I:Type*}[Fintype I][MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→I→ℂ)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    (B:ℝ≥0∞)
    (hBound:∀ᵐy ∂ν,(∫⁻x,familyMaxSq (a (y,x)) ∂μ)≤ENNReal.ofReal ((w y)^2)*B):
    (∫⁻x,familyMaxSq (fun i=>∫y,a (y,x) i ∂ν) ∂μ)≤ENNReal.ofReal (H^2)*B:=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1;rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
  let b:Y×X→I→ℂ:=fun z i=>(H/w z.1)•a z i
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(measurable_const.div (hw.comp measurable_fst)).smul (ha i)
  have hs:∀y x i,(f y).toReal•b (y,x) i=a (y,x) i:=by
    intro y x i
    change (ENNReal.ofReal (w y/H)).toReal•((H/w y)•a (y,x) i)=_
    rw [ENNReal.toReal_ofReal (div_nonneg (hwpos y).le hH.le),smul_smul]
    have he:w y/H*(H/w y)=1:=by field_simp [(hwpos y).ne',hH.ne']
    rw [he,one_smul]
  have hIntB:∀x i,(∫y,b (y,x) i ∂ν')=(∫y,a (y,x) i ∂ν):=by
    intro x i
    rw [integral_withDensity_eq_integral_toReal_smul hf (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [hs]
  have hPt:∀x,familyMaxSq (fun i=>∫y,a (y,x) i ∂ν)≤∫⁻y,familyMaxSq (b (y,x)) ∂ν':=by
    intro x
    simp_rw [←hIntB]
    apply familyMaxSq_le
    intro i
    exact (actual_probability_integral_square ν' (fun y=>b (y,x) i) ((hb i).comp (measurable_id.prodMk measurable_const))).trans
      (lintegral_mono (fun y=>familyMaxSq_ge (b (y,x)) i))
  refine (lintegral_mono hPt).trans ?_
  have hmB:Measurable (fun z=>familyMaxSq (b z)):=familyMaxSq_measurable b hb
  rw [←lintegral_prod_symm _ hmB.aemeasurable,lintegral_prod _ hmB.aemeasurable]
  have hB':∀ᵐy ∂ν', (∫⁻x,familyMaxSq (b (y,x)) ∂μ)≤ENNReal.ofReal (H^2)*B:=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hBound] with y hy
    have he:∀x,familyMaxSq (b (y,x))=ENNReal.ofReal ((H/w y)^2)*familyMaxSq (a (y,x)):=
      fun x=>familyMaxSq_smul _ (div_nonneg hH.le (hwpos y).le)
    simp_rw [he]
    have hMe:Measurable (fun x:X=>familyMaxSq (a (y,x))):=(familyMaxSq_measurable a ha).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hMe]
    refine (mul_le_mul_right hy _).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    field_simp [(hwpos y).ne']
  exact (lintegral_mono_ae hB').trans_eq (by simp)
end
end R324

end

/-! ## R324.ActualDimFreeMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 12000000
variable {n N:ℕ}

def finiteAngularMaxSq (Ω f:Vec (n+2)→ℂ)(r:Time N→ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  familyMaxSq (fun p:Interval N=>angularTruncation Ω f (r p.1) (r p.2) x)
def finiteFrameMaxSq (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(r:Time N→ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  familyMaxSq (fun p:Interval N=>planarTruncation Ω f Q (r p.1) (r p.2) x)

lemma actual_planar_max_slice_L2 (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A:ℝ}(hA:0<A)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1):
    (∫⁻x,finiteFrameMaxSq Ω f Q r x ∂volume)≤
      planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  let F:Vec (n+2)→ℝ≥0∞:=finiteFrameMaxSq Ω f Q r
  let G:Vec (n+2)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^2)
  have hF:Measurable F:=familyMaxSq_measurable _
    (fun p=>(planarTruncation_joint_measurable hmΩ hmf (r p.1) (r p.2)).comp (measurable_const.prodMk measurable_id))
  have hG:Measurable G:=(hmf.norm.pow_const 2).ennreal_ofReal
  have hMP:=frameChart_volume_preserving Q
  have hEqF:(∫⁻x,F x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,F (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
  have hEqG:(∫⁻x,G x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,G (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hG hMP.measurable]
  change (∫⁻x,F x ∂volume)≤_
  rw [hEqF,show (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,G x ∂volume from rfl,hEqG]
  change (∫⁻z,(F ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))≤
    planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻z,(G ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))
  rw [lintegral_prod_symm _ (hF.comp hMP.measurable).aemeasurable,
    lintegral_prod_symm _ (hG.comp hMP.measurable).aemeasurable,
    ←lintegral_const_mul'' _ (Measurable.lintegral_prod_left' (hG.comp hMP.measurable)).aemeasurable]
  apply lintegral_mono
  intro y
  have hKP:Measurable (frameKernelComplex Ω Q):=(frameKernel_joint_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hGP:Measurable (sliceFunction Q f y):=frame_slice_measurable Q hmf y
  have h:=actual_planar_max_raw_L2 hKP hKzero hA hMod r hr hr0 hGP (fun x=>hM (frameChart Q (x,y)))
  change (∫⁻x,finiteFrameMaxSq Ω f Q r (frameChart Q (x,y)))≤planarUnitMaxBudget*ENNReal.ofReal (A^2)*(∫⁻x,ENNReal.ofReal (‖f (frameChart Q (x,y))‖^2))
  unfold finiteFrameMaxSq familyMaxSq
  simp_rw [actual_slice_planarTruncation]
  exact h

/-- Unconditional dimension-independent strong L² maximal truncation
over any finite monotone positive radial set, all ordered inner/outer
pairs, actual rough measurable mean-zero angular input. -/
theorem actual_dim_free_finite_max_L2 (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A:ℝ}(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1):
    (∫⁻x,finiteAngularMaxSq Ω f r x)≤
      ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hΩ:Integrable Ω (sphereLaw n):=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:O (n+2)×Vec (n+2)→Interval N→ℂ:=fun p i=>planarTruncation Ω f p.1 (r i.1) (r i.2) p.2
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>planarTruncation_joint_measurable hmΩ hmf _ _
  have hai:∀x i,Integrable (fun Q=>a (Q,x) i) (orthoHaar (n+2)):=by
    intro x i
    by_cases h:r i.1<r i.2
    · exact planarTruncation_integrable_frame hmΩ hΩ hmf hM x (hr0 _) h
    · have he:Set.Ioc (r i.1) (r i.2)=∅:=Set.Ioc_eq_empty h
      simp [a,planarTruncation,radialResponse,he]
  let w:O (n+2)→ℝ:=frameScale Ω A
  have hw:Measurable w:=frameScale_measurable hmΩ hA
  have hwP:∀Q,0<w Q:=frameScale_pos Ω hA
  have hwI:Integrable w (orthoHaar (n+2)):=frameScale_integrable hmΩ hA hMod
  let H:ℝ:=∫Q,w Q ∂orthoHaar (n+2)
  have hH:0<H:=by
    have hLower:∀Q,2*A≤w Q:=by intro Q;unfold w frameScale;exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hh:=integral_mono (integrable_const (2*A)) hwI hLower
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact (by positivity:0<2*A).trans_le hh
  have hHB:H≤4*A:=(frame_actual_orlicz_budget hmΩ hA hMod).2.2.2
  have hInt:(∫⁻Q,ENNReal.ofReal (w Q) ∂orthoHaar (n+2))=ENNReal.ofReal H:=
    (ofReal_integral_eq_lintegral_ofReal hwI (Eventually.of_forall fun Q=>(hwP Q).le)).symm
  let B:ℝ≥0∞:=planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2))
  have hRows:∀ᵐQ∂orthoHaar (n+2),(∫⁻x,familyMaxSq (a (Q,x)))≤ENNReal.ofReal ((w Q)^2)*B:=by
    filter_upwards [actual_frame_kernel_mean_zero hmΩ hΩ,frameScale_admissible_ae hmΩ hA hMod] with Q hQ hS
    have hh:=actual_planar_max_slice_L2 r hr hr0 hmΩ hmf hM Q hQ.2 (frameScale_pos Ω hA Q) hS
    exact hh.trans_eq (by unfold B w;ring)
  have h:=actual_weighted_family_max_average_L2 volume (orthoHaar (n+2)) a ha hai w hw hwP H hH hInt B hRows
  have he:∀x i,angularTruncation Ω f (r i.1) (r i.2) x=∫Q,a (Q,x) i ∂orthoHaar (n+2):=by
    intro x i
    by_cases h:r i.1<r i.2
    · exact actual_radial_annulus_representation hmΩ hΩ hZero hmf hM x (hr0 _) h
    · have he:Set.Ioc (r i.1) (r i.2)=∅:=Set.Ioc_eq_empty h
      simp [a,angularTruncation,planarTruncation,radialResponse,he]
  simp_rw [finiteAngularMaxSq,he]
  refine h.trans ?_
  unfold B
  rw [mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hH.le hHB 2)) _
end
end R324

end

/-! ## R324.ActualAngularRadiusGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

lemma radialResponse_self (f:Vec (n+2)→ℂ)(x:Vec (n+2))(u:ℝ)(θ:Vec (n+2)):radialResponse f x u u θ=0:=by
  simp [radialResponse]
lemma radialResponse_bounded_integrableOn {f:Vec (n+2)→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x θ:Vec (n+2)){u v:ℝ}(hu:0<u):
    IntegrableOn (fun r:ℝ=>r⁻¹ • f (x-r•θ)) (Set.Ioc u v) volume:=by
  have hN:0≤M:=(norm_nonneg (f x)).trans (hM x)
  have hMeas:Measurable (fun r:ℝ=>r⁻¹ • f (x-r • θ)):=measurable_id.inv.smul
    (hmf.comp (measurable_const.sub (measurable_id.smul measurable_const)))
  apply (integrableOn_const (C:=u⁻¹*M) measure_Ioc_lt_top.ne).mono'
    hMeas.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hu.trans hr.1).le)]
  exact mul_le_mul (inv_anti₀ hu hr.1.le) (hM _) (norm_nonneg _) (inv_nonneg.mpr hu.le)
lemma radialResponse_add {f:Vec (n+2)→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x θ:Vec (n+2)){u v w:ℝ}(hu:0<u)(huv:u≤v)(hvw:v≤w):
    radialResponse f x u v θ+radialResponse f x v w θ=radialResponse f x u w θ:=by
  let g:ℝ→ℂ:=fun r=>r⁻¹ • f (x-r•θ)
  have h1:IntervalIntegrable g volume u v:=by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv];exact radialResponse_bounded_integrableOn hmf hM x θ hu
  have h2:IntervalIntegrable g volume v w:=by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvw];exact radialResponse_bounded_integrableOn hmf hM x θ (hu.trans_le huv)
  simpa [radialResponse,g,intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le hvw,
    intervalIntegral.integral_of_le (huv.trans hvw)] using intervalIntegral.integral_add_adjacent_intervals h1 h2
lemma radialResponse_bound_le {f:Vec (n+2)→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x θ:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    ‖radialResponse f x u v θ‖≤u⁻¹*M*(v-u):=by
  rcases lt_or_eq_of_le huv with h|rfl
  · exact radialResponse_bound hmf x hu h hM θ
  · simp [radialResponse_self]
lemma angularTruncation_self (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2))(u:ℝ):angularTruncation Ω f u u x=0:=by
  simp [angularTruncation,radialResponse_self]
lemma angularTruncation_integrand_integrable {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    Integrable (fun θ=>Ω θ*radialResponse f x u v θ) (sphereLaw n):=by
  simpa only [mul_comm] using hΩ.bdd_mul_uniform (radialResponse_measurable hmf x u v).aestronglyMeasurable
    ⟨u⁻¹*M*(v-u),fun θ=>radialResponse_bound_le hmf hM x θ hu huv⟩
lemma angularTruncation_add {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v w:ℝ}(hu:0<u)(huv:u≤v)(hvw:v≤w):
    angularTruncation Ω f u v x+angularTruncation Ω f v w x=angularTruncation Ω f u w x:=by
  unfold angularTruncation
  rw [←integral_add (angularTruncation_integrand_integrable hmf hΩ hM x hu huv)
    (angularTruncation_integrand_integrable hmf hΩ hM x (hu.trans_le huv) hvw)]
  apply integral_congr_ae (Eventually.of_forall _)
  intro θ
  rw [←mul_add,radialResponse_add hmf hM x θ hu huv hvw]
lemma angularTruncation_bound {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    ‖angularTruncation Ω f u v x‖≤u⁻¹*M*(v-u)*(∫θ,‖Ω θ‖ ∂sphereLaw n):=by
  unfold angularTruncation
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono (angularTruncation_integrand_integrable hmf hΩ hM x hu huv).norm (hΩ.norm.const_mul _)
  intro θ
  change ‖Ω θ * radialResponse f x u v θ‖ ≤ u⁻¹*M*(v-u)*‖Ω θ‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (radialResponse_bound_le hmf hM x θ hu huv) (norm_nonneg _)

def angularSignedTail (Ω f:Vec (n+2)→ℂ)(r:ℝ)(x:Vec (n+2)):ℂ:=
  if r≤1 then angularTruncation Ω f r 1 x else -angularTruncation Ω f 1 r x
lemma angularSignedTail_sub {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    angularSignedTail Ω f u x-angularSignedTail Ω f v x=angularTruncation Ω f u v x:=by
  unfold angularSignedTail
  by_cases h:v≤1
  · rw [if_pos (huv.trans h),if_pos h,←angularTruncation_add hmf hΩ hM x hu huv h]
    ring
  · rw [if_neg h]
    by_cases h':u≤1
    · rw [if_pos h',←angularTruncation_add hmf hΩ hM x hu h' (le_of_not_ge h)]
      ring
    · rw [if_neg h',←angularTruncation_add hmf hΩ hM x (by norm_num:0<(1:ℝ)) (le_of_not_ge h') huv]
      ring
lemma angularSignedTail_bound_sub {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(hv:0<v):
    ‖angularSignedTail Ω f u x-angularSignedTail Ω f v x‖≤
      (min u v)⁻¹*M*(∫θ,‖Ω θ‖ ∂sphereLaw n)*|u-v|:=by
  rcases le_total u v with h|h
  · rw [angularSignedTail_sub hmf hΩ hM x hu h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    exact (angularTruncation_bound hmf hΩ hM x hu h).trans_eq (by ring)
  · rw [norm_sub_rev,angularSignedTail_sub hmf hΩ hM x hv h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (angularTruncation_bound hmf hΩ hM x hv h).trans_eq (by ring)

theorem actual_angularSignedTail_continuousOn {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)):
    ContinuousOn (fun r:ℝ=>angularSignedTail Ω f r x) (Set.Ioi 0):=by
  intro r hr
  have hr0:0<r:=hr
  have hMn:0≤M:=(norm_nonneg (f x)).trans (hM x)
  let C:ℝ:=(r/2)⁻¹*M*(∫θ,‖Ω θ‖ ∂sphereLaw n)
  have hC:0≤C:=by unfold C;positivity
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let δ:=min (r/2) (ε/(C+1))
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht hdist
  have ht0:0<t:=ht
  have hclose:|t-r|<r/2:=by rw [Real.dist_eq] at hdist;exact hdist.trans_le (min_le_left _ _)
  have hmin:r/2 ≤ min t r:=le_min (by linarith [(abs_lt.mp hclose).1]) (by linarith)
  rw [dist_eq_norm]
  refine (angularSignedTail_bound_sub hmf hΩ hM x ht0 hr0).trans_lt ?_
  have hInv: (min t r)⁻¹≤(r/2)⁻¹:=inv_anti₀ (by positivity) hmin
  have h1:(min t r)⁻¹*M*(∫θ,‖Ω θ‖ ∂sphereLaw n)*|t-r|≤C*|t-r|:=by
    unfold C
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInv hMn) (integral_nonneg fun _=>norm_nonneg _)) (abs_nonneg _)
  refine h1.trans_lt ?_
  rw [Real.dist_eq] at hdist
  have hD:|t-r|<ε/(C+1):=hdist.trans_le (min_le_right _ _)
  have hh: (C+1)*|t-r|<ε:=by
    have h:= (lt_div_iff₀ (by positivity:0<C+1)).1 hD
    simpa only [mul_comm] using h
  nlinarith only [hh,abs_nonneg (t-r)]
end
end R324

end

/-! ## R324.ActualAngularUnboundedL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {n:ℕ}

def angularAnnulusMeasure (n:ℕ)(u v:ℝ):Measure (Vec (n+2)×ℝ):=
  (sphereLaw n).prod (volume.restrict (Set.Ioc u v))
def angularAnnulusShift (p:Vec (n+2)×ℝ):Vec (n+2):=p.2•p.1
def angularAnnulusWeight (Ω:Vec (n+2)→ℂ)(p:Vec (n+2)×ℝ):ℂ:=Ω p.1*(p.2:ℂ)⁻¹
def angularJointConvolution (Ω f:Vec (n+2)→ℂ)(u v:ℝ)(x:Vec (n+2)):ℂ:=
  ∫p,angularAnnulusWeight Ω p*f (x-angularAnnulusShift p) ∂angularAnnulusMeasure n u v
lemma angularAnnulusShift_measurable:Measurable (angularAnnulusShift (n:=n)):=measurable_snd.smul measurable_fst
lemma angularAnnulusWeight_measurable {Ω:Vec (n+2)→ℂ}(hmΩ:Measurable Ω):Measurable (angularAnnulusWeight Ω):=
  (hmΩ.comp measurable_fst).mul ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv)
lemma angularAnnulusWeight_integrable {Ω:Vec (n+2)→ℂ}(hΩ:Integrable Ω (sphereLaw n)){u v:ℝ}(hu:0<u):
    Integrable (angularAnnulusWeight Ω) (angularAnnulusMeasure n u v):=by
  have hI:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Set.Ioc u v)):=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖(r:ℂ)⁻¹‖ ≤ u⁻¹
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  exact hΩ.mul_prod hI

/-- For every integrable weight on a sigma-finite parameter space, the
shifted L² data has a.e. absolutely integrable weighted sections. The
proof is direct Tonelli over the literal translated argument. -/
theorem actual_weighted_shift_L2_integrable_ae {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Vec (n+2)}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Vec (n+2)→ℂ}(hmf:Measurable f)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    ∀ᵐx:Vec (n+2) ∂volume,Integrable (fun p=>‖w p‖*‖f (x-z p)‖) ν:=by
  let A:P→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖w p‖
  let B:Vec (n+2)×P→ℝ≥0∞:=fun t=>A t.2*ENNReal.ofReal (‖f (t.1-z t.2)‖^2)
  have hA:Measurable A:=hmw.norm.ennreal_ofReal
  have hAi:(∫⁻p,A p ∂ν)<⊤:=by
    unfold A
    simp_rw [ofReal_norm]
    exact hw.hasFiniteIntegral
  have hB:Measurable B:=(hA.comp measurable_snd).mul
    ((hmf.comp (measurable_fst.sub (hmz.comp measurable_snd))).norm.pow_const 2).ennreal_ofReal
  have hEq:∀p:P,(∫⁻x:Vec (n+2),ENNReal.ofReal (‖f (x-z p)‖^2))=∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
    intro p
    have hMap:Measure.map (fun x:Vec (n+2)=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure (Vec (n+2)))) (-z p)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const 2).ennreal_ofReal
      (show Measurable (fun x:Vec (n+2)=>x-z p) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  have hInt:(∫⁻x:Vec (n+2),∫⁻p,B (x,p) ∂ν)<⊤:=by
    rw [←lintegral_prod _ hB.aemeasurable,lintegral_prod_symm _ hB.aemeasurable]
    have he:∀p:P,(∫⁻x:Vec (n+2),B (x,p))=A p*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
      intro p
      change (∫⁻x:Vec (n+2),A p*ENNReal.ofReal (‖f (x-z p)‖^2))=_
      have hM:Measurable (fun x:Vec (n+2)=>ENNReal.ofReal (‖f (x-z p)‖^2)):=((hmf.comp (measurable_id.sub_const (z p))).norm.pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul _ hM,hEq]
    simp_rw [he]
    rw [lintegral_mul_const _ hA]
    exact ENNReal.mul_lt_top hAi hF
  have hAEB:∀ᵐx:Vec (n+2)∂volume,(∫⁻p,B (x,p) ∂ν)<⊤:=
    ae_lt_top (hB.lintegral_prod_right') hInt.ne
  filter_upwards [hAEB] with x hx
  have hMe:Measurable (fun p=>‖w p‖*‖f (x-z p)‖):=hmw.norm.mul ((hmf.comp (measurable_const.sub hmz)).norm)
  refine ⟨hMe.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun p=>A p+B (x,p)) fun p=>?_) ?_
  · rw [←ofReal_norm,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _)]
    change ENNReal.ofReal ‖w p‖*ENNReal.ofReal ‖f (x-z p)‖≤ENNReal.ofReal ‖w p‖+ENNReal.ofReal ‖w p‖*ENNReal.ofReal (‖f (x-z p)‖^2)
    calc
      _≤ENNReal.ofReal ‖w p‖*ENNReal.ofReal (1+‖f (x-z p)‖^2):=mul_le_mul_right (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖f (x-z p)‖-1/2)])) _
      _=_:=by rw [ENNReal.ofReal_add (by norm_num) (sq_nonneg _),ENNReal.ofReal_one,mul_add,mul_one]
  · rw [lintegral_add_left hA]
    exact ENNReal.add_lt_top.mpr ⟨hAi,hx⟩

lemma weighted_shift_integrable_from_norm {P:Type*}[MeasurableSpace P](ν:Measure P)
    {w:P→ℂ}{z:P→Vec (n+2)}(hmw:Measurable w)(hmz:Measurable z){f:Vec (n+2)→ℂ}(hmf:Measurable f)
    (x:Vec (n+2))(h:Integrable (fun p=>‖w p‖*‖f (x-z p)‖) ν):
    Integrable (fun p=>w p*f (x-z p)) ν:=by
  apply h.mono' (hmw.mul (hmf.comp (measurable_const.sub hmz))).aestronglyMeasurable
  exact Eventually.of_forall fun p=>by change ‖w p*f (x-z p)‖≤_;rw [norm_mul]

theorem actual_angularJoint_integrable_ae {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v):=by
  let ν:=angularAnnulusMeasure n u v
  haveI:SigmaFinite ν:=by unfold ν angularAnnulusMeasure;infer_instance
  filter_upwards [actual_weighted_shift_L2_integrable_ae ν (angularAnnulusWeight_measurable hmΩ)
    (angularAnnulusWeight_integrable hΩ hu) angularAnnulusShift_measurable hmf hF] with x hx
  exact weighted_shift_integrable_from_norm ν (angularAnnulusWeight_measurable hmΩ) angularAnnulusShift_measurable hmf x hx

lemma angularTruncation_eq_joint {Ω f:Vec (n+2)→ℂ}{u v:ℝ}(x:Vec (n+2))
    (h:Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v)):
    angularTruncation Ω f u v x=angularJointConvolution Ω f u v x:=by
  unfold angularJointConvolution angularAnnulusMeasure
  rw [integral_prod _ h]
  unfold angularTruncation radialResponse
  apply integral_congr_ae (Eventually.of_forall _)
  intro θ
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  unfold angularAnnulusWeight angularAnnulusShift
  rw [Complex.real_smul,Complex.ofReal_inv,mul_assoc]
end
end R324

end

/-! ## R324.ActualAdaptiveGreedy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def adaptiveHeld (a:ℕ→ℝ)(c:ℝ):ℕ→ℝ
  | 0=>a 0
  | k+1=>if c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k| then a (k+1) else adaptiveHeld a c k
def adaptivePending (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=a k-adaptiveHeld a c k
def adaptiveResetSquare (a:ℕ→ℝ)(c:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)| then
    (a j-adaptiveHeld a c (j-1))^2 else 0
def adaptiveCompletedEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  ∑j∈Finset.range (k+1),adaptiveResetSquare a c j
def adaptiveTotalEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  adaptiveCompletedEnergy a c k+(adaptivePending a c k)^2
lemma adaptiveResetSquare_nonneg (a:ℕ→ℝ)(c:ℝ)(j:ℕ):0≤ adaptiveResetSquare a c j:=by
  unfold adaptiveResetSquare
  split_ifs <;> positivity
lemma adaptiveCompleted_nonneg (a:ℕ→ℝ)(c:ℝ)(k:ℕ):0≤ adaptiveCompletedEnergy a c k:=
  Finset.sum_nonneg (fun j _=>adaptiveResetSquare_nonneg _ _ _)

lemma runningAbsMax_mono (a:ℕ→ℝ):Monotone (runningAbsMax a):=
  monotone_nat_of_le_succ (fun k=>le_max_left _ _)
lemma runningAbsMax_attained (a:ℕ→ℝ)(k:ℕ):∃j≤ k,|a j|=runningAbsMax a k:=by
  induction k with
  | zero=>exact ⟨0,le_rfl,rfl⟩
  | succ k ih=>
    rcases le_total (runningAbsMax a k) |a (k+1)| with h|h
    · exact ⟨k+1,le_rfl,(max_eq_right h).symm⟩
    · obtain ⟨j,hj,he⟩:=ih
      exact ⟨j,hj.trans (Nat.le_succ _),he.trans (max_eq_left h).symm⟩
lemma adaptivePending_bound (a:ℕ→ℝ){c:ℝ}(hc:0≤ c)(k:ℕ):
    |adaptivePending a c k| ≤ c*runningAbsMax a k:=by
  cases k with
  | zero=>simp [adaptivePending,adaptiveHeld,runningAbsMax];positivity
  | succ k=>
    unfold adaptivePending adaptiveHeld
    split_ifs with h
    · rw [sub_self,abs_zero];exact mul_nonneg hc (runningAbsMax_nonneg _ _)
    · exact le_of_not_gt h
lemma adaptiveHeld_origin (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    ∃j≤ k,adaptiveHeld a c k=a j∧(j=0∨c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|):=by
  induction k with
  | zero=>exact ⟨0,le_rfl,rfl,Or.inl rfl⟩
  | succ k ih=>
    rw [show adaptiveHeld a c (k+1)=(if c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k| then a (k+1) else adaptiveHeld a c k) from rfl]
    split_ifs with h
    · exact ⟨k+1,le_rfl,rfl,Or.inr (by simpa using h)⟩
    · obtain ⟨j,hj,he,hr⟩:=ih
      exact ⟨j,hj.trans (Nat.le_succ _),he,hr⟩
lemma adaptiveHeld_bound (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    |adaptiveHeld a c k| ≤ runningAbsMax a k:=by
  obtain ⟨j,hj,he,_⟩:=adaptiveHeld_origin a c k
  rw [he]
  exact runningAbsMax_ge _ hj
lemma adaptiveHeld_same_without_reset (a:ℕ→ℝ)(c:ℝ){s t:ℕ}(hst:s≤ t)
    (hNo:∀j,s<j→j≤ t→|a j-adaptiveHeld a c (j-1)| ≤ c*runningAbsMax a j):
    adaptiveHeld a c t=adaptiveHeld a c s:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hst
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show s+(k+1)=s+k+1 by omega,adaptiveHeld]
    rw [if_neg (not_lt_of_ge (by simpa using hNo (s+k+1) (by omega) (by omega)))]
    exact ih (by omega) (fun j hj hJ=>hNo j hj (by omega))

/-- Crucial self-normalized reset receiver. A physical jump d between s,t,
strictly above twice its relative threshold c G_t, forces a reset in
(s,t] with both sufficient magnitude and running maximum ≥ G_t/2. -/
lemma adaptive_jump_receive (a:ℕ→ℝ){c:ℝ}(hc:0<c)(hc1:c≤1/4)
    {s t:ℕ}(hst:s<t)(hJump:2*c*runningAbsMax a t < |a t-a s|):
    ∃j,s<j∧j≤ t∧runningAbsMax a t/2≤ runningAbsMax a j∧
      c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|:=by
  have hExists:∃j,s<j∧j≤ t∧c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|:=by
    by_contra h
    push_neg at h
    have he:=adaptiveHeld_same_without_reset a c hst.le (fun j hj ht=>h j hj ht)
    have hA:|a t-a s| ≤ |adaptivePending a c t|+|adaptivePending a c s|:=by
      unfold adaptivePending
      rw [←he]
      have he':a t-a s=(a t-adaptiveHeld a c t)-(a s-adaptiveHeld a c t):=by ring
      rw [he']
      exact abs_sub _ _
    have hh:|a t-a s| ≤ 2*c*runningAbsMax a t:=by
      have h1:=adaptivePending_bound a hc.le t
      have h2:|adaptivePending a c s| ≤ c*runningAbsMax a t:=(adaptivePending_bound a hc.le s).trans
        (mul_le_mul_of_nonneg_left (runningAbsMax_mono a hst.le) hc.le)
      linarith only [hA,h1,h2]
    exact (not_le_of_gt hJump) hh
  by_cases hG:runningAbsMax a t/2≤ runningAbsMax a s
  · obtain ⟨j,hj,ht,hr⟩:=hExists
    exact ⟨j,hj,ht,hG.trans (runningAbsMax_mono a hj.le),hr⟩
  · obtain ⟨v,hv,he⟩:=runningAbsMax_attained a t
    have hvs:s<v:=by
      by_cases h:s<v
      · exact h
      · exfalso
        have hh:=runningAbsMax_ge a (le_of_not_gt h)
        rw [he] at hh
        exact (not_le_of_gt (lt_of_not_ge hG)) ((by linarith [runningAbsMax_nonneg a t]:runningAbsMax a t/2≤ runningAbsMax a t).trans hh)
    obtain ⟨j,hj,hHeld,hReset⟩:=adaptiveHeld_origin a c v
    have hH:runningAbsMax a t ≤ |adaptiveHeld a c v|+|adaptivePending a c v|:=by
      rw [←he]
      unfold adaptivePending
      have hh:=abs_add_le (a v-adaptiveHeld a c v) (adaptiveHeld a c v)
      rw [sub_add_cancel] at hh
      linarith only [hh]
    have hP:|adaptivePending a c v| ≤ c*runningAbsMax a t:=(adaptivePending_bound a hc.le v).trans
      (mul_le_mul_of_nonneg_left (runningAbsMax_mono a hv) hc.le)
    have hGpos:0<runningAbsMax a t:=lt_of_le_of_ne (runningAbsMax_nonneg _ _) (by
      intro h;rw [←h] at hG;exact hG (by linarith [runningAbsMax_nonneg a s]))
    have hLarge:runningAbsMax a t/2 < |a j|:=by
      rw [hHeld] at hH
      nlinarith only [hH,hP,hc1,hGpos,mul_le_mul_of_nonneg_right hc1 hGpos.le]
    have hjs:s<j:=by
      by_cases h:s<j
      · exact h
      · exfalso
        exact (not_le_of_gt hLarge) ((runningAbsMax_ge a (le_of_not_gt h)).trans (le_of_lt (lt_of_not_ge hG)))
    have hr:c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|:=hReset.resolve_left (by omega)
    exact ⟨j,hjs,hj.trans hv,hLarge.le.trans (runningAbsMax_ge a le_rfl),hr⟩

lemma adaptiveTotalEnergy_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveTotalEnergy a c (k+1)=adaptiveTotalEnergy a c k+(a (k+1)-a k)^2+
      2*adaptivePending a c k*(a (k+1)-a k):=by
  unfold adaptiveTotalEnergy adaptiveCompletedEnergy
  rw [Finset.sum_range_succ]
  simp only [adaptivePending]
  have hE:adaptiveResetSquare a c (k+1)=if c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k| then (a (k+1)-adaptiveHeld a c k)^2 else 0:=by
    simp only [adaptiveResetSquare,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
  rw [hE,adaptiveHeld]
  split_ifs <;> ring
lemma adaptiveTotalEnergy_zero (a:ℕ→ℝ)(c:ℝ):adaptiveTotalEnergy a c 0=0:=by
  simp [adaptiveTotalEnergy,adaptiveCompletedEnergy,adaptiveResetSquare,adaptivePending,adaptiveHeld]
end
end R324

end

