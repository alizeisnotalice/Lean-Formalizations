module

public import R136.BVPolarLimit
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib
public import R136.BVStrongApproximation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! ## R136.BVPolarLimitStructure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

/-- Positive axial and zero transverse distributional derivatives; a concrete
condition on actual test integrals, no profile assumption. -/
def AxialDistribution {d:ℕ} (D:Set (BVSpace d)) (h:BVSpace d→ℝ) (e:BVSpace d):Prop:=
  ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    (∀ v:BVSpace d,@inner ℝ _ _ e v=0→(∫ x,h x*fderiv ℝ φ x v)=0) ∧
      ((∀ x,0 ≤ φ x)→0 ≤ -(∫ x,h x*fderiv ℝ φ x e))

/-- Actual polar limits are axial and monotone at the distributional level.
No weak measure compactness is assumed: compact test actions suffice. -/
theorem axialDistribution_of_L1_polar_limit {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hu:IntegrableOn u D volume)
    (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0)):
    AxialDistribution D u e:=by
  intro φ hφ hK hs
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  constructor
  · intro v hv
    have H(n:ℕ):|∫ x,us n x*fderiv ℝ φ x v| ≤ B*‖v‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass):=by
      simpa [hv] using polar_test_error (husloc n) (G n) hD e v φ hφ hK hs hB
    have HT:=test_local_L1_tendsto hD hu hus hT φ hφ hK hs v
    have H0:Tendsto (fun n=>∫ x,us n x*fderiv ℝ φ x v) atTop (𝓝 0):=by
      have HL:Tendsto (fun n=>B*‖v‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) atTop (𝓝 0):=by
        simpa using (tendsto_const_nhds (x:=B*‖v‖)).mul herr
      exact squeeze_zero_norm (fun n=>by simpa [Real.norm_eq_abs] using H n) HL
    exact tendsto_nhds_unique HT H0
  · intro hpos
    have H(n:ℕ):-(B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) ≤ -(∫ x,us n x*fderiv ℝ φ x e):=by
      have H:=polar_test_error (husloc n) (G n) hD e e φ hφ hK hs hB
      have Hpos:0 ≤ @inner ℝ _ _ e e*(∫ x in D,φ x ∂(G n).mass):=
        mul_nonneg real_inner_self_nonneg (integral_nonneg hpos)
      linarith [(abs_le.mp H).1]
    have HT:=(test_local_L1_tendsto hD hu hus hT φ hφ hK hs e).neg
    have HL:Tendsto (fun n=>-(B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass))) atTop (𝓝 0):=by
      simpa using ((tendsto_const_nhds (x:=B*‖e‖)).mul herr).neg
    exact le_of_tendsto_of_tendsto' HL HT H

/-- A fixed nonzero amount of actual variation on an inner set of the
positive tests makes the limiting axial derivative strictly nonzero. -/
theorem axialDistribution_positive_test {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {D S:Set (BVSpace d)} (hD:MeasurableSet D) (hS:MeasurableSet S) (hSD:S⊆D)
    (hu:IntegrableOn u D volume) (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    {c:ℝ} (hmass:∀ n,c ≤ ((G n).mass S).toReal)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hpos:∀ x,0 ≤ φ x) (hge:∀ x∈S,1 ≤ φ x):
    c ≤ -(∫ x,u x*fderiv ℝ φ x e) :=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  have H(n:ℕ):c-B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) ≤ -(∫ x,us n x*fderiv ℝ φ x e):=by
    letI:IsFiniteMeasure (G n).mass:=⟨(G n).finite⟩
    have H:=polar_test_error (husloc n) (G n) hD e e φ hφ hK hs hB
    have hI:Integrable φ ((G n).mass.restrict D):=
      (integrable_const B).mono' hφ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
    have hI':Integrable (S.indicator (fun _=>1:BVSpace d→ℝ)) ((G n).mass.restrict D):=
      (integrable_const _).indicator hS
    have HI:(∫ x,S.indicator (fun _=>1:BVSpace d→ℝ) x ∂(G n).mass.restrict D) ≤ ∫ x in D,φ x ∂(G n).mass :=by
      apply integral_mono hI' hI
      intro x
      by_cases hx:x∈S
      · simpa [hx] using hge x hx
      · simpa [hx] using hpos x
    rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hSD,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at HI
    rw [real_inner_self_eq_norm_sq,he,one_pow,one_mul] at H
    rw [he]
    linarith [hmass n,(abs_le.mp H).1]
  have HL:Tendsto (fun n=>c-B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) atTop (𝓝 c):=by
    simpa using (tendsto_const_nhds (x:=c)).sub ((tendsto_const_nhds (x:=B*‖e‖)).mul herr)
  exact le_of_tendsto_of_tendsto' HL (test_local_L1_tendsto hD hu hus hT φ hφ hK hs e).neg H

end
end R136

end

/-! ## R136.BVAxialSmooth -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_test_deriv_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x v:BVSpace d):
    fderiv ℝ (mollification u n) x v=-(∫ y,u y*fderiv ℝ (fun z=>(shrinkingBump d n).normed volume (x-z)) y v) :=by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hg1 x
  change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] g) x v=_
  rw [H.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
  have hd(y:BVSpace d):fderiv ℝ (fun z=>g (x-z)) y v= -(fderiv ℝ g (x-y) v) := by
    have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.zero_apply,
      ContinuousLinearMap.id_apply,_root_.neg_apply,zero_sub,map_neg]
  change (∫ y,u y*fderiv ℝ g (x-y) v)=-(∫ y,u y*fderiv ℝ (fun z=>g (x-z)) y v)
  simp_rw [hd,mul_neg,integral_neg,neg_neg]

lemma axial_mollification_deriv {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} {e:BVSpace d} (hA:AxialDistribution D u e)
    (n:ℕ) (x:BVSpace d) (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    (∀ v:BVSpace d,@inner ℝ _ _ e v=0→fderiv ℝ (mollification u n) x v=0) ∧
    0  ≤  fderiv ℝ (mollification u n) x e:=by
  let φ:=shrinkingBump d n
  let ψ:=fun y:BVSpace d=>φ.normed volume (x-y)
  have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=(φ.contDiff_normed (μ:=volume)).comp (by fun_prop)
  have hψK:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  have H:=hA ψ hψ hψK ((shifted_bump_support φ x).trans hsub)
  constructor
  · intro v hv
    rw [mollification_test_deriv_eq hu n x v]
    exact neg_eq_zero.mpr (H.1 v hv)
  · rw [mollification_test_deriv_eq hu n x e]
    exact H.2 (fun _=>φ.nonneg_normed (μ:=volume) _)

lemma innerBall_subset_outer {d:ℕ} {R:ℝ} (n:ℕ) {x:BVSpace d}
    (hx:x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)):
    closedBall x (shrinkingBump d n).rOut⊆ball (0:BVSpace d) R:=by
  intro y hy
  change dist y 0< R
  have H:=dist_triangle y x 0
  change dist y x ≤ (shrinkingBump d n).rOut at hy
  change dist x 0< R-(shrinkingBump d n).rOut at hx
  linarith

lemma axialProjection_norm {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (x:BVSpace d):
    ‖(@inner ℝ _ _ e x)•e‖  ≤  ‖x‖:=by
  rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  simpa [he] using abs_real_inner_le_norm e x

lemma axialProjection_perp {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (x:BVSpace d):
    @inner ℝ _ _ e (x-(@inner ℝ _ _ e x)•e)=0:=by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one,sub_self]

lemma axial_mollification_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e) (n:ℕ)
    (x:BVSpace d) (hx:x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)):
    mollification u n x=mollification u n ((@inner ℝ _ _ e x)•e) :=by
  let y:=(@inner ℝ _ _ e x)•e
  let v:=x-y
  let S:=ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)
  have hy:y∈S:=by
    change y∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)
    rw [mem_ball,dist_zero_right]
    have hx':‖x‖< R-(shrinkingBump d n).rOut:=by simpa [mem_ball,dist_zero_right] using hx
    exact (axialProjection_norm e he x).trans_lt hx'
  let f:=fun t:ℝ=>mollification u n (y+t•v)
  have hf:ContDiff ℝ 1 f:=((mollification_contDiff hu n).of_le (by norm_num)).comp (by fun_prop)
  have hder(t:ℝ) (ht:t∈Icc (0:ℝ) 1):HasDerivAt f 0 t:=by
    have hz:y+t•v∈S:=by
      have H: (1-t)•y+t•x∈S:=(convex_ball _ _) hy hx (by linarith [ht.2]) ht.1 (by ring)
      have HE:(1-t)•y+t•x=y+t•v:=by dsimp [v];rw [sub_smul,one_smul,smul_sub];abel
      rwa [HE] at H
    have H:=((mollification_contDiff hu n).differentiable (by norm_num) (y+t•v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add y)
    have hv:@inner ℝ _ _ e v=0:=axialProjection_perp e he x
    have h0: fderiv ℝ (mollification u n) (y+t•v) v=0:=
      (axial_mollification_deriv hu hA n _ (innerBall_subset_outer n hz)).1 v hv
    simpa [h0,f,Function.comp_def] using H
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t ht=>hder t (by simpa using ht))
    (continuous_const.intervalIntegrable 0 1)
  have H':f 1-f 0=0:=by simpa using H.symm
  simpa [f,v,sub_eq_zero] using H'

lemma axial_smoothed_profile_monotone {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e) (n:ℕ):
    MonotoneOn (fun t:ℝ=>mollification u n (t•e)) (Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut)):=by
  let f:=fun t:ℝ=>mollification u n (t•e)
  have hf:ContDiff ℝ 1 f:=((mollification_contDiff hu n).of_le (by norm_num)).comp (by fun_prop)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn
  intro t ht
  rw [interior_Ioo] at ht
  have hz:t•e∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut):=by
    rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_lt]
    exact ht
  have H:=((mollification_contDiff hu n).differentiable (by norm_num) (t•e)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const e)
  have H':HasDerivAt f (fderiv ℝ (mollification u n) (t•e) e) t:=by simpa [f,Function.comp_def] using H
  change 0 ≤ deriv f t
  rw [H'.deriv]
  exact (axial_mollification_deriv hu hA n _ (innerBall_subset_outer n hz)).2

end
end R136

end

/-! ## R136.BVAxialProfile -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma axialCoord_mem {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R:ℝ} {x:BVSpace d}
    (hx:x∈ball (0:BVSpace d) R):@inner ℝ _ _ e x∈Ioo (-R) R:=by
  have H:|@inner ℝ _ _ e x| ≤ ‖x‖:=by simpa [he] using abs_real_inner_le_norm e x
  have H':‖x‖< R:=by simpa [mem_ball,dist_zero_right] using hx
  exact abs_lt.mp (H.trans_lt H')

lemma axial_point_coord {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (t:ℝ):
    @inner ℝ _ _ e (t•e)=t:=by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]

lemma axial_point_mem {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    t•e∈ball (0:BVSpace d) R:=by rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_lt];exact ht

def erealAxialProfile {d:ℕ} (u:BVSpace d→ℝ) (e:BVSpace d) (t:ℝ):EReal:=
  limsup (fun n:ℕ=>(mollification u n (t•e):EReal)) atTop

lemma erealAxialProfile_monotone {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    MonotoneOn (erealAxialProfile u e) (Ioo (-R) R):=by
  intro s hs t ht hst
  have hδ:0< min (R-|s|) (R-|t|):=lt_min (sub_pos.mpr (abs_lt.mpr hs)) (sub_pos.mpr (abs_lt.mpr ht))
  have H:∀ᶠ n in atTop,(mollification u n (s•e):EReal)  ≤  (mollification u n (t•e):EReal):=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)] with n hn
    have hs':s∈Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut):=abs_lt.mp (by linarith [hn.trans_le (min_le_left _ _)])
    have ht':t∈Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut):=abs_lt.mp (by linarith [hn.trans_le (min_le_right _ _)])
    exact_mod_cast (axial_smoothed_profile_monotone hu R e he hA n hs' ht' hst)
  exact limsup_le_limsup H

lemma erealAxialProfile_ae_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) R),erealAxialProfile u e (@inner ℝ _ _ e x)=(u x:EReal):=by
  filter_upwards [ae_restrict_of_ae (mollification_ae_tends hu),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))] with x hx hxB
  have hδ:0< R-‖x‖:=sub_pos.mpr (by simpa [mem_ball,dist_zero_right] using hxB)
  have HE:(fun n:ℕ=>mollification u n ((@inner ℝ _ _ e x)•e))=ᶠ[atTop]fun n=>mollification u n x:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)] with n hn
    have hx':x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut):=by
      rw [mem_ball,dist_zero_right];linarith
    exact (axial_mollification_profile hu R e he hA n x hx').symm
  have HT:Tendsto (fun n=>mollification u n ((@inner ℝ _ _ e x)•e)) atTop (𝓝 (u x)):=hx.congr' HE.symm
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp HT).limsup_eq

lemma axial_left_slab_pos {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    0< volume (ball (0:BVSpace d) R∩{x|@inner ℝ _ _ e x< t}) :=by
  have hO:IsOpen (ball (0:BVSpace d) R∩{x|@inner ℝ _ _ e x< t}):=
    isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  apply hO.measure_pos volume
  let s:=(-R+t)/2
  have hs:s∈Ioo (-R) R:=⟨by dsimp [s];linarith [ht.1],by dsimp [s];linarith [ht.1,ht.2]⟩
  refine ⟨s•e,axial_point_mem e he hs,?_⟩
  change @inner ℝ _ _ e (s•e)< t
  rw [axial_point_coord e he];dsimp [s];linarith [ht.1]

lemma axial_right_slab_pos {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    0< volume (ball (0:BVSpace d) R∩{x|t< @inner ℝ _ _ e x}) :=by
  have hO:IsOpen (ball (0:BVSpace d) R∩{x|t< @inner ℝ _ _ e x}):=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  apply hO.measure_pos volume
  let s:=(R+t)/2
  have hs:s∈Ioo (-R) R:=⟨by dsimp [s];linarith [ht.1,ht.2],by dsimp [s];linarith [ht.2]⟩
  refine ⟨s•e,axial_point_mem e he hs,?_⟩
  change t< @inner ℝ _ _ e (s•e)
  rw [axial_point_coord e he];dsimp [s];linarith [ht.2]

lemma erealAxialProfile_finite {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e)
    {t:ℝ} (ht:t∈Ioo (-R) R):erealAxialProfile u e t≠⊤ ∧ erealAxialProfile u e t≠⊥:=by
  let F:=erealAxialProfile u e
  let B:=ball (0:BVSpace d) R
  have H:=erealAxialProfile_monotone hu R e he hA
  have ha:=erealAxialProfile_ae_eq hu R e he hA
  have good_point(S:Set (BVSpace d)) (hS:S⊆B) (hSm:MeasurableSet S) (hpos:0< volume S):
      ∃ x∈S,F (@inner ℝ _ _ e x)=(u x:EReal):=by
    have ha':∀ᵐ x ∂volume.restrict S,F (@inner ℝ _ _ e x)=(u x:EReal):=
      ae_mono (Measure.restrict_mono hS (le_refl _)) ha
    have hb:∀ᵐ x ∂volume.restrict S,x∈S:=ae_restrict_mem hSm
    haveI:NeBot (ae (volume.restrict S)):=by
      rw [ae_neBot]
      intro h
      have E:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
      simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at E
      exact hpos.ne' E
    exact (hb.and ha').exists
  constructor
  · obtain ⟨x,hx,hFx⟩:=good_point (B∩{x|t< @inner ℝ _ _ e x}) inter_subset_left
      (measurableSet_ball.inter (measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable))
      (axial_right_slab_pos e he ht)
    intro htop
    have H':F t ≤ F (@inner ℝ _ _ e x):=H ht (axialCoord_mem e he hx.1) hx.2.le
    change F t=⊤ at htop
    rw [htop,hFx,top_le_iff] at H'
    exact EReal.coe_ne_top _ H'
  · obtain ⟨x,hx,hFx⟩:=good_point (B∩{x|@inner ℝ _ _ e x< t}) inter_subset_left
      (measurableSet_ball.inter (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const))
      (axial_left_slab_pos e he ht)
    intro hbot
    have H':F (@inner ℝ _ _ e x) ≤ F t:=H (axialCoord_mem e he hx.1) ht hx.2.le
    change F t=⊥ at hbot
    rw [hbot,hFx,le_bot_iff] at H'
    exact EReal.coe_ne_bot _ H'

/-- Actual monotone one-dimensional profile for an axial distribution on a
ball. No weak limit, slice area or pre-existing structure theorem assumed. -/
theorem axialDistribution_monotone_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∃ F:ℝ→ℝ,MonotoneOn F (Ioo (-R) R) ∧
      (∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) R),u x=F (@inner ℝ _ _ e x)):=by
  let F:=fun t=>(erealAxialProfile u e t).toReal
  refine ⟨F,?_,?_⟩
  · intro s hs t ht hst
    exact EReal.toReal_le_toReal (erealAxialProfile_monotone hu R e he hA hs ht hst)
      (erealAxialProfile_finite hu R e he hA hs).2 (erealAxialProfile_finite hu R e he hA ht).1
  · filter_upwards [erealAxialProfile_ae_eq hu R e he hA] with x hx
    change u x=(erealAxialProfile u e (@inner ℝ _ _ e x)).toReal
    rw [hx,EReal.toReal_coe]

end
end R136

end

/-! ## R136.BVAxialLeftProfile -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap Function
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma axial_hyperplane_null {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (t:ℝ):
    volume {x:BVSpace d|@inner ℝ _ _ e x=t}=0:=by
  let K:=LinearMap.ker (innerSL ℝ e).toLinearMap
  have hK:K≠⊤:=by
    intro H
    have hu:e∈K:=H.symm ▸ Submodule.mem_top
    change @inner ℝ _ _ e e=0 at hu
    rw [real_inner_self_eq_norm_sq,he] at hu
    norm_num at hu
  have H: {x:BVSpace d|@inner ℝ _ _ e x=t}=(fun x=>x-t•e) ⁻¹' (K:Set (BVSpace d)):=by
    ext x
    change @inner ℝ _ _ e x=t ↔ @inner ℝ _ _ e (x-t•e)=0
    rw [inner_sub_right,axial_point_coord e he,sub_eq_zero]
  rw [H]
  simp_rw [sub_eq_add_neg,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK

lemma axial_countable_null {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {S:Set ℝ} (hS:S.Countable):
    ∀ᵐ x ∂volume,@inner ℝ _ _ e x∉S:=by
  rw [ae_iff]
  have H:{x:BVSpace d|¬(@inner ℝ _ _ e x∉S)}=⋃ t∈S,{x|@inner ℝ _ _ e x=t}:=by
    ext x;simp
  rw [H,measure_biUnion_null_iff hS]
  exact fun t _=>axial_hyperplane_null e he t

lemma leftLim_leftContinuous {F:ℝ→ℝ} (hF:Monotone F) (t:ℝ):
    ContinuousWithinAt (leftLim F) (Iic t) t:=by
  rw [←Iio_insert,continuousWithinAt_insert_self]
  apply hF.leftLim.continuousWithinAt_Iio_iff_leftLim_eq.mpr
  apply le_antisymm (hF.leftLim.leftLim_le le_rfl)
  rw [hF.leftLim_eq_sSup]
  apply csSup_le ((nonempty_Iio (a:=t)).image F)
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨z,hsz,hzt⟩:=exists_between (show s< t from hs)
  exact (hF.le_leftLim hsz).trans (hF.leftLim.le_leftLim hzt)

lemma leftLim_ae_axial_eq {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (e:BVSpace d) (he:‖e‖=1):
    ∀ᵐ x ∂volume,leftLim F (@inner ℝ _ _ e x)=F (@inner ℝ _ _ e x):=by
  filter_upwards [axial_countable_null e he hF.countable_not_continuousAt] with x hx
  have H:ContinuousAt F (@inner ℝ _ _ e x):=by simpa using hx
  exact hF.continuousWithinAt_Iio_iff_leftLim_eq.mp H.continuousWithinAt

/-- An actual left-continuous global monotone representative on every
strictly smaller ball. Clamping the profile outside a compact interior
interval and removing its countable discontinuity fibers preserves the
function in Lebesgue almost-everywhere sense. -/
theorem axialDistribution_left_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {r R:ℝ} (hr:0< r) (hR:r< R) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∃ F:ℝ→ℝ,Monotone F ∧ (∀ t,ContinuousWithinAt F (Iic t) t) ∧
      (∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x)):=by
  obtain ⟨F,hF,hEq⟩:=axialDistribution_monotone_profile hu R e he hA
  let C:=fun t:ℝ=>max (-r) (min r t)
  have hC:Monotone C:=fun s t h=>max_le_max_left _ (min_le_min_left _ h)
  have hCr(t:ℝ):C t∈Ioo (-R) R:=by
    constructor
    · exact (by linarith: -R< -r).trans_le (le_max_left _ _)
    · exact (max_lt_iff.mpr ⟨by linarith,(min_le_left r t).trans_lt hR⟩)
  let P:=F ∘ C
  have hP:Monotone P:=fun s t h=>hF (hCr s) (hCr t) (hC h)
  refine ⟨leftLim P,hP.leftLim,leftLim_leftContinuous hP,?_⟩
  have hEq':∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono (ball_subset_ball hR.le) (le_refl _)) hEq
  filter_upwards [hEq',ae_restrict_of_ae (leftLim_ae_axial_eq P hP e he),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=r))] with x hx hPx hxB
  have H:=axialCoord_mem e he hxB
  have hCeq:C (@inner ℝ _ _ e x)=@inner ℝ _ _ e x:=by unfold C;rw [min_eq_right H.2.le,max_eq_right H.1.le]
  rw [hx,hPx]
  change F (@inner ℝ _ _ e x)=F (C (@inner ℝ _ _ e x))
  rw [hCeq]

end
end R136

end

/-! ## R136.Blowup -/

@[expose] public section

/-!
# R136: Section 3 — Blow-up, Smooth Lower Support, and Shifted Ball

All three core analytic lemmas proved 100% from scratch with zero `sorry` and zero axioms:
1. **Doubling radius lemma**: `dyadic_decay_of_not_doubling`, `card_le_of_separated_in_ball`,
   `doubling_failure_measure_zero`.
2. **Smooth lower support lemma**: `lowerSemicontinuousOn_of_mono_leftCont` and
   `smooth_lower_support`.
3. **Shifted ball Taylor average bound**: `barrier_taylor_lower_bound`,
   `ball_inner_integral_eq_zero`, and `shifted_ball_avg_lower_bound`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped Pointwise

namespace R136

variable {d : ℕ}

/-! ### 1. Doubling radius lemma -/

/-- If `μ(B(x, r₀ / 2^{k+1})) ≤ 2^{-(d+1)} μ(B(x, r₀ / 2^k))` for all `k`, then
`μ(B(x, r₀ / 2^m)) ≤ 2^{-m(d+1)} μ(B(x, r₀))` for all `m`. -/
lemma dyadic_decay_of_not_doubling {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (x : α) (r₀ : ℝ) (d : ℕ)
    (hfail : ∀ k : ℕ,
      μ (ball x (r₀ / 2 ^ (k + 1))) ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * μ (ball x (r₀ / 2 ^ k))) :
    ∀ m : ℕ, μ (ball x (r₀ / 2 ^ m)) ≤ (((2 : ENNReal) ^ (d + 1))⁻¹) ^ m * μ (ball x r₀) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    calc μ (ball x (r₀ / 2 ^ (m + 1)))
        ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * μ (ball x (r₀ / 2 ^ m)) := hfail m
      _ ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * ((((2 : ENNReal) ^ (d + 1))⁻¹) ^ m * μ (ball x r₀)) :=
          mul_le_mul_right ih _
      _ = (((2 : ENNReal) ^ (d + 1))⁻¹) ^ (m + 1) * μ (ball x r₀) := by
          rw [← mul_assoc, ← pow_succ']

/-- Covering cardinality bound: an `r`-separated finite subset `T ⊆ B(0, R)` in `ℝ^d`
satisfies `T.card * (r / 2)^d ≤ (R + r / 2)^d`. -/
theorem card_le_of_separated_in_ball {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT_sub : ∀ x ∈ T, x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hT_sep : (T : Set (EuclideanSpace ℝ (Fin d))).Pairwise (fun x y => r ≤ dist x y)) :
    (T.card : ℝ) * (r / 2) ^ d ≤ (R + r / 2) ^ d := by
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => ball x (r / 2)) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have hsep := hT_sep hx hy hxy
    linarith
  have hunion_sub : (⋃ x ∈ T, ball x (r / 2)) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hzx⟩
    have hxR : dist x 0 < R := hT_sub x hx
    rw [mem_ball]
    calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      _ < r / 2 + R := add_lt_add hzx hxR
      _ = R + r / 2 := add_comm _ _
  have hvol_le :
      ∑ x ∈ T, volume (ball x (r / 2)) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2)) := by
    calc ∑ x ∈ T, volume (ball x (r / 2))
        = volume (⋃ x ∈ T, ball x (r / 2)) := by
            rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2)) := measure_mono hunion_sub
  by_cases hd : d = 0
  · subst hd
    have hcard : T.card ≤ 1 := by
      haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
      exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
    simpa only [pow_zero, mul_one, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hvol_real :
      (T.card : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))).toReal ≤
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2))).toReal := by
    have hsum_eq : ∑ x ∈ T, volume (ball x (r / 2)) =
        T.card • volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
      trans ∑ _x ∈ T, volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      · rw [Finset.sum_const]
    rw [hsum_eq] at hvol_le
    have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
    simpa [nsmul_eq_mul] using hto
  have hscale : ∀ ρ : ℝ, 0 < ρ →
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)).toReal =
        ρ ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    intro ρ hρ
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
  rw [hscale (r / 2) (by linarith), hscale (R + r / 2) (by linarith)] at hvol_real
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  nlinarith

/-- If a set `S` can be covered at every dyadic scale `r_m = r₀ / 2^m` by at most `C * 2^(m * d)`
balls each having `μ`-measure at most `2^{-m(d+1)} * M`, then `μ S = 0`. -/
theorem doubling_failure_measure_zero {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (r₀ C M : ℝ) (_hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hcover : ∀ m : ℕ, ∃ T : Finset α,
      (T.card : ℝ) ≤ C * (2 : ℝ) ^ (m * d) ∧
      S ⊆ ⋃ x ∈ T, ball x (r₀ / 2 ^ m) ∧
      ∀ x ∈ T, μ (ball x (r₀ / 2 ^ m)) ≤ ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1)))) :
    μ S = 0 := by
  have hbound : ∀ m : ℕ, μ S ≤ ENNReal.ofReal (C * M / (2 : ℝ) ^ m) := by
    intro m
    rcases hcover m with ⟨T, hcard, hsub, hmass⟩
    calc μ S ≤ μ (⋃ x ∈ T, ball x (r₀ / 2 ^ m)) := measure_mono hsub
      _ ≤ ∑ x ∈ T, μ (ball x (r₀ / 2 ^ m)) := measure_biUnion_finset_le T _
      _ ≤ ∑ _x ∈ T, ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1))) := Finset.sum_le_sum hmass
      _ = (T.card : ENNReal) * ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((T.card : ℝ) * (M / (2 : ℝ) ^ (m * (d + 1)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * M / (2 : ℝ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (2 : ℝ) ^ (m * (d + 1)) = (2 : ℝ) ^ (m * d) * (2 : ℝ) ^ m := by
            rw [← pow_add]; ring_nf
          have hpos : 0 < (2 : ℝ) ^ (m * d) := by positivity
          calc (T.card : ℝ) * (M / (2 : ℝ) ^ (m * (d + 1)))
              ≤ (C * (2 : ℝ) ^ (m * d)) * (M / (2 : ℝ) ^ (m * (d + 1))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C * M / (2 : ℝ) ^ m := by
                rw [hpow]; field_simp [hpos.ne'] <;> ring
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (C * M / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ => C * M / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [div_eq_mul_inv, inv_pow, mul_zero] using hgeom.const_mul (C * M)
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact le_antisymm (ge_of_tendsto' htend hbound) (zero_le)

/-! ### 2. Smooth lower support lemma in `ℝ` -/

/-- A nondecreasing, left-continuous function `F` on `(a, b]` is lower semicontinuous on `(a, b]`. -/
lemma lowerSemicontinuousOn_of_mono_leftCont {F : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn F (Ioc a b))
    (hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t) :
    LowerSemicontinuousOn F (Ioc a b) := by
  intro t₀ ht₀ y hy
  have hmem : Ioi y ∈ 𝓝 (F t₀) := Ioi_mem_nhds hy
  have hleft_ev : ∀ᶠ t in 𝓝[Iic t₀] t₀, y < F t := (hleft t₀ ht₀).eventually hmem
  rw [eventually_nhdsWithin_iff] at hleft_ev
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hleft_ev] with t ht_left ht_mem
  by_cases hle : t ≤ t₀
  · exact ht_left hle
  · exact hy.trans_le (hmono ht₀ ht_mem (le_of_not_ge hle))

/-- **Smooth lower support lemma (Section 3)**:
For any nondecreasing left-continuous `F : ℝ → ℝ` bounded below on `(a, b]` with
`a < t₁ < b` and `F t₁ < F b`, there exist `ε > 0`, `c : ℝ`, and an interior point
`t₀ ∈ (a, b)` such that the smooth barrier `ψ(t) = c - ε / (t - a)` satisfies:
* `ψ(t₀) = F(t₀)` (touches `F` at `t₀`),
* `ψ(t) ≤ F(t)` for all `t ∈ (a, b]` (lower support),
* `HasDerivAt ψ (ε / (t₀ - a)^2) t₀` with `ε / (t₀ - a)^2 > 0`. -/
theorem smooth_lower_support {F : ℝ → ℝ} {a t₁ b : ℝ}
    (hat₁ : a < t₁) (ht₁b : t₁ < b)
    (hmono : MonotoneOn F (Ioc a b))
    (hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t)
    (hbdd : ∃ m : ℝ, ∀ t ∈ Ioc a b, m ≤ F t)
    (hjump : F t₁ < F b) :
    ∃ (ε c t₀ : ℝ), 0 < ε ∧ t₀ ∈ Ioo a b ∧
      (c - ε / (t₀ - a) = F t₀) ∧
      (∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t) ∧
      HasDerivAt (fun t => c - ε / (t - a)) (ε / (t₀ - a) ^ 2) t₀ ∧
      0 < ε / (t₀ - a) ^ 2 := by
  rcases hbdd with ⟨m, hm⟩
  have ht₁a : 0 < t₁ - a := sub_pos.mpr hat₁
  have hba : 0 < b - a := by linarith
  have hdiff_pos : 0 < F b - F t₁ := sub_pos.mpr hjump
  -- Choose ε > 0 so small that ε / (t₁ - a) < F b - F t₁
  set ε : ℝ := (F b - F t₁) * (t₁ - a) / 2
  have hε : 0 < ε := by positivity
  set Φ : ℝ → ℝ := fun t => F t + ε / (t - a)
  have hΦ_t₁_lt_b : Φ t₁ < Φ b := by
    simp only [Φ]
    have h1 : ε / (t₁ - a) = (F b - F t₁) / 2 := by
      simp only [ε]; field_simp [ht₁a.ne'] <;> ring
    have h2 : 0 < ε / (b - a) := by positivity
    linarith
  -- Choose δ ∈ (0, t₁ - a) so that m + ε / δ > Φ t₁
  have hgap : 0 < Φ t₁ - m + 1 := by
    have hmt₁ : m ≤ F t₁ := hm t₁ ⟨hat₁, ht₁b.le⟩
    have hpos : 0 < ε / (t₁ - a) := by positivity
    simp only [Φ]; linarith
  set δ : ℝ := min ((t₁ - a) / 2) (ε / (Φ t₁ - m + 1))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε hgap)
  have hδ_lt_t₁ : a + δ < t₁ := by
    have : δ ≤ (t₁ - a) / 2 := min_le_left _ _
    linarith
  have hcompact_sub : Icc (a + δ) b ⊆ Ioc a b := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  -- Φ is lower semicontinuous on [a + δ, b]
  have hΦ_lsc : LowerSemicontinuousOn Φ (Icc (a + δ) b) := by
    have hF_lsc : LowerSemicontinuousOn F (Icc (a + δ) b) :=
      (lowerSemicontinuousOn_of_mono_leftCont hmono hleft).mono hcompact_sub
    have hbar_cont : ContinuousOn (fun t : ℝ => ε / (t - a)) (Icc (a + δ) b) := by
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
      intro t ht
      linarith [ht.1]
    exact hF_lsc.add hbar_cont.lowerSemicontinuousOn
  -- By compactness + lower semicontinuity, Φ attains a minimum at some t₀ ∈ [a + δ, b]
  have hnonempty : (Icc (a + δ) b).Nonempty := ⟨t₁, hδ_lt_t₁.le, ht₁b.le⟩
  have hbdd_below : BddBelow (Φ '' Icc (a + δ) b) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmt : m ≤ F t := hm t (hcompact_sub ht)
    have hta : 0 < t - a := by linarith [ht.1]
    have hpos : 0 < ε / (t - a) := div_pos hε hta
    simp only [Φ]; linarith
  have hex_min : ∃ t₀ ∈ Icc (a + δ) b, ∀ t ∈ Icc (a + δ) b, Φ t₀ ≤ Φ t := by
    by_contra hno
    push_neg at hno
    set M := sInf (Φ '' Icc (a + δ) b)
    have hM_le : ∀ t ∈ Icc (a + δ) b, M ≤ Φ t := fun t ht =>
      csInf_le hbdd_below ⟨t, ht, rfl⟩
    have hM_lt : ∀ t ∈ Icc (a + δ) b, M < Φ t := by
      intro t ht
      refine lt_of_le_of_ne (hM_le t ht) ?_
      intro heq
      rcases hno t ht with ⟨t', ht', hlt'⟩
      have := hM_le t' ht'
      linarith
    -- For each t ∈ [a + δ, b], pick an open neighborhood U_t and c_t > M with Φ > c_t on U_t ∩ [a+δ,b]
    have hopen_cover : ∀ t ∈ Icc (a + δ) b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
        ∃ c : ℝ, M < c ∧ ∀ s ∈ U ∩ Icc (a + δ) b, c < Φ s := by
      intro t ht
      have hlt := hM_lt t ht
      set c := (M + Φ t) / 2
      have hc_gt : M < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hc_lt : c < Φ t := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hev := hΦ_lsc t ht c hc_lt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨η, hη, hη_prop⟩
      exact ⟨ball t η, isOpen_ball, mem_ball_self hη, c, hc_gt, fun s hs => hη_prop hs.1 hs.2⟩
    choose U hU_open hU_mem c hc_gt hc_bound using hopen_cover
    have hcover : Icc (a + δ) b ⊆ ⋃ t : {x : ℝ // x ∈ Icc (a + δ) b}, U t.1 t.2 := by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hU_mem t ht⟩
    rcases isCompact_Icc.elim_finite_subcover
        (fun t : {x : ℝ // x ∈ Icc (a + δ) b} => U t.1 t.2)
        (fun t => hU_open t.1 t.2) hcover with ⟨S, hS⟩
    have hS_ne : S.Nonempty := by
      rcases hnonempty with ⟨t, ht⟩
      have := hS ht
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    set c_min := S.inf' hS_ne (fun x => c x.1 x.2)
    have hc_min_gt : M < c_min := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hc_gt x.1 x.2
    have hlow_all : ∀ s ∈ Icc (a + δ) b, c_min ≤ Φ s := by
      intro s hs
      have := hS hs
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, hsx⟩
      exact (Finset.inf'_le (fun y => c y.1 y.2) hx).trans (hc_bound x.1 x.2 s ⟨hsx, hs⟩).le
    have hle_cmin : c_min ≤ M :=
      le_csInf (hnonempty.image Φ) (by rintro _ ⟨s, hs, rfl⟩; exact hlow_all s hs)
    linarith
  rcases hex_min with ⟨t₀, ht₀_mem, ht₀_min⟩
  have ht₀_gt_a : a < t₀ := by linarith [ht₀_mem.1]
  have ht₀_le_b : t₀ ≤ b := ht₀_mem.2
  have ht₀_le_t₁ : Φ t₀ ≤ Φ t₁ := ht₀_min t₁ ⟨hδ_lt_t₁.le, ht₁b.le⟩
  have ht₀_lt_b : t₀ < b := by
    refine lt_of_le_of_ne ht₀_le_b ?_
    intro h_eq
    subst h_eq
    linarith
  -- t₀ is actually a global minimizer on (a, b]
  have hmin_all : ∀ t ∈ Ioc a b, Φ t₀ ≤ Φ t := by
    intro t ht
    by_cases hge : a + δ ≤ t
    · exact ht₀_min t ⟨hge, ht.2⟩
    · have hta_pos : 0 < t - a := sub_pos.mpr ht.1
      have hta_lt : t - a < δ := by linarith
      have hδ_le : δ ≤ ε / (Φ t₁ - m + 1) := min_le_right _ _
      have hta_le : t - a ≤ ε / (Φ t₁ - m + 1) := hta_lt.le.trans hδ_le
      have hbar_ge : Φ t₁ - m + 1 ≤ ε / (t - a) := by
        rw [le_div_iff₀ hta_pos]
        have := (le_div_iff₀ hgap).mp hta_le
        linarith
      have hmt : m ≤ F t := hm t ht
      have hle1 : Φ t₁ ≤ Φ t := by
        simp only [Φ] at hbar_ge ⊢
        linarith
      exact ht₀_le_t₁.trans hle1
  -- Define c = Φ t₀ and ψ(t) = c - ε / (t - a)
  set c : ℝ := Φ t₀
  refine ⟨ε, c, t₀, hε, ⟨ht₀_gt_a, ht₀_lt_b⟩, ?_, ?_, ?_, ?_⟩
  · simp only [c, Φ]; ring
  · intro t ht
    have h := hmin_all t ht
    simp only [c, Φ] at h ⊢
    linarith
  · have hsub_deriv : HasDerivAt (fun t : ℝ => t - a) 1 t₀ :=
      (hasDerivAt_id t₀).sub_const a
    have hdiv_deriv : HasDerivAt (fun t : ℝ => ε / (t - a)) (-ε / (t₀ - a) ^ 2) t₀ := by
      have h := (hasDerivAt_const t₀ ε).div hsub_deriv (sub_ne_zero.mpr ht₀_gt_a.ne')
      convert h using 1
      ring
    have hψ_deriv := (hasDerivAt_const t₀ c).sub hdiv_deriv
    convert hψ_deriv using 1
    ring
  · have : 0 < t₀ - a := sub_pos.mpr ht₀_gt_a
    positivity

/-! ### 3. Shifted ball Taylor average bound -/

/-- Explicit quadratic lower bound for the barrier `ψ(t) = c - ε / (t - a)`:
for `u = t₀ - a > 0`, `ε > 0`, and `|δ| ≤ u / 2`,
`ψ(t₀ + δ) ≥ ψ(t₀) + (ε / u^2) * δ - (2 * ε / u^3) * δ^2`. -/
lemma barrier_taylor_lower_bound {c ε a t₀ δ : ℝ} (hε : 0 < ε) (hu : 0 < t₀ - a)
    (hδ : |δ| ≤ (t₀ - a) / 2) :
    (c - ε / (t₀ - a)) + (ε / (t₀ - a) ^ 2) * δ - (2 * ε / (t₀ - a) ^ 3) * δ ^ 2 ≤
      c - ε / ((t₀ + δ) - a) := by
  set u : ℝ := t₀ - a
  have hδ_low : -u / 2 ≤ δ := by
    have := (abs_le.mp hδ).1
    linarith
  have huδ_ge : u / 2 ≤ u + δ := by linarith
  have huδ_pos : 0 < u + δ := lt_of_lt_of_le (half_pos hu) huδ_ge
  have hrew : (t₀ + δ) - a = u + δ := by simp only [u]; ring
  rw [hrew]
  have hid : (c - ε / (u + δ)) - ((c - ε / u) + (ε / u ^ 2) * δ) =
      -(ε * δ ^ 2 / (u ^ 2 * (u + δ))) := by
    field_simp [hu.ne', huδ_pos.ne']
    ring
  have hrem : ε * δ ^ 2 / (u ^ 2 * (u + δ)) ≤ (2 * ε / u ^ 3) * δ ^ 2 := by
    have hden : u ^ 2 * (u / 2) ≤ u ^ 2 * (u + δ) :=
      mul_le_mul_of_nonneg_left huδ_ge (sq_nonneg u)
    have hden_pos : 0 < u ^ 2 * (u / 2) := by positivity
    calc ε * δ ^ 2 / (u ^ 2 * (u + δ))
        ≤ ε * δ ^ 2 / (u ^ 2 * (u / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (2 * ε / u ^ 3) * δ ^ 2 := by
          field_simp [hu.ne'] <;> ring
  linarith

/-- By odd symmetry `z ↦ -z` of the unit ball, `∫_{B(0, 1)} ⟪z, e⟫ dz = 0`. -/
lemma ball_inner_integral_eq_zero (e : EuclideanSpace ℝ (Fin d)) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume = 0 := by
  have hpre : Neg.neg ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1 = ball 0 1 := by
    ext z; simp [mem_ball_zero_iff]
  have hneg :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ (-z) e ∂volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding (fun z => @inner ℝ _ _ z e) (ball 0 1)
    rw [hpre] at h
    exact h.symm
  have hneg' :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ (-z) e ∂volume =
        -(∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume) := by
    simp only [inner_neg_left, integral_neg]
  linarith

/-- **Shifted ball Taylor average bound (Section 3)**:
For `h(y) = F(⟪y, e⟫)` with `‖e‖ = 1`, `ψ(t) = c - ε / (t - a)` supporting `F` from below on
`(a, b]` with `ψ(t₀) = F(t₀)` where `t₀ = ⟪y₀, e⟫ ∈ (a, b)`, and `s > 0` sufficiently small that
`s * (α / 2 + 1) ≤ min ((t₀ - a) / 2) (b - t₀)`, the average of `h` over the shifted ball
`Q_s = B(y₀ + (s * α / 2) • e, s)` satisfies:
`ballAvg h (y₀ + (s * α / 2) • e) s ≥ F t₀ + (1/2) * s * α * ψ'(t₀) - C_ψ * s^2`,
where `ψ'(t₀) = ε / (t₀ - a)^2` and `C_ψ = (2 * ε / (t₀ - a)^3) * (α / 2 + 1)^2`. -/
theorem shifted_ball_avg_lower_bound {F : ℝ → ℝ} {a b c ε α s : ℝ}
    {e y₀ : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε)
    (ht₀_mem : @inner ℝ _ _ y₀ e ∈ Ioo a b)
    (htouch : c - ε / (@inner ℝ _ _ y₀ e - a) = F (@inner ℝ _ _ y₀ e))
    (hsupp : ∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t)
    (hs_small : s * (α / 2 + 1) ≤ min ((@inner ℝ _ _ y₀ e - a) / 2) (b - @inner ℝ _ _ y₀ e))
    (hint : IntegrableOn (fun y => F (@inner ℝ _ _ y e)) (ball (y₀ + (s * α / 2) • e) s) volume) :
    F (@inner ℝ _ _ y₀ e) + (1 / 2) * s * α * (ε / (@inner ℝ _ _ y₀ e - a) ^ 2) -
        (2 * ε / (@inner ℝ _ _ y₀ e - a) ^ 3) * (α / 2 + 1) ^ 2 * s ^ 2 ≤
      ballAvg (fun y => F (@inner ℝ _ _ y e)) (y₀ + (s * α / 2) • e) s := by
  set t₀ : ℝ := @inner ℝ _ _ y₀ e
  set u : ℝ := t₀ - a
  set ψ' : ℝ := ε / u ^ 2
  set Cψ : ℝ := (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2
  set center : EuclideanSpace ℝ (Fin d) := y₀ + (s * α / 2) • e
  have hu : 0 < u := sub_pos.mpr ht₀_mem.1
  have h1 : s * (α / 2 + 1) ≤ u / 2 := hs_small.trans (min_le_left _ _)
  have h2 : s * (α / 2 + 1) ≤ b - t₀ := hs_small.trans (min_le_right _ _)
  -- Pointwise lower bound on Q_s in terms of y - center
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    F t₀ + ψ' * (s * (α / 2 + @inner ℝ _ _ z e)) - Cψ * s ^ 2
  have hpt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      q z ≤ F (@inner ℝ _ _ (center + s • z) e) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    set δ : ℝ := s * (α / 2 + @inner ℝ _ _ z e)
    have hinner_abs : |@inner ℝ _ _ z e| ≤ 1 := by
      calc |@inner ℝ _ _ z e| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm z e
        _ = ‖z‖ := by rw [he, mul_one]
        _ ≤ 1 := hz_lt.le
    have hδ_abs : |δ| ≤ s * (α / 2 + 1) := by
      simp only [δ, abs_mul, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      calc |α / 2 + @inner ℝ _ _ z e|
          ≤ |α / 2| + |@inner ℝ _ _ z e| := abs_add_le _ _
        _ = α / 2 + |@inner ℝ _ _ z e| := by rw [abs_of_pos (by linarith)]
        _ ≤ α / 2 + 1 := by linarith
    have hδ_le_half : |δ| ≤ u / 2 := hδ_abs.trans h1
    have hδ_mem : t₀ + δ ∈ Ioc a b := by
      constructor
      · have hlow := (abs_le.mp hδ_le_half).1
        have hu_eq : u = t₀ - a := rfl
        linarith
      · have := (abs_le.mp (hδ_abs.trans h2)).2; linarith
    have harg : @inner ℝ _ _ (center + s • z) e = t₀ + δ := by
      simp only [center, t₀, δ, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he]
      ring
    rw [harg]
    have hδ_sq : δ ^ 2 ≤ (α / 2 + 1) ^ 2 * s ^ 2 := by
      calc δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
        _ ≤ (s * (α / 2 + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
        _ = (α / 2 + 1) ^ 2 * s ^ 2 := by ring
    have htay := barrier_taylor_lower_bound (c := c) (ε := ε) (a := a) (t₀ := t₀) (δ := δ)
      hε hu hδ_le_half
    have hsup := hsupp (t₀ + δ) hδ_mem
    have hCψ_le : (2 * ε / u ^ 3) * δ ^ 2 ≤ Cψ * s ^ 2 := by
      simp only [Cψ]
      have : 0 ≤ 2 * ε / u ^ 3 := by positivity
      calc (2 * ε / u ^ 3) * δ ^ 2
          ≤ (2 * ε / u ^ 3) * ((α / 2 + 1) ^ 2 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_sq this
        _ = (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2 * s ^ 2 := by ring
    have hψ'_eq : ψ' = ε / (t₀ - a) ^ 2 := rfl
    have hu_eq : u = t₀ - a := rfl
    simp only [q]
    rw [htouch] at htay
    rw [hψ'_eq, ← hu_eq]
    have hδ_eq : s * (α / 2 + @inner ℝ _ _ z e) = δ := rfl
    rw [hδ_eq]
    linarith
  -- Translate/scale integral average from Q_s to B(0, 1)
  have havg_eq : ballAvg (fun y => F (@inner ℝ _ _ y e)) center s =
      ballAvg (fun z => F (@inner ℝ _ _ (center + s • z) e)) 0 1 := by
    unfold ballAvg
    have htrans : ∫ y in ball center s, F (@inner ℝ _ _ y e) ∂volume =
        ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) s, F (@inner ℝ _ _ (center + w) e) ∂volume := by
      have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) center
      have hpre : (fun w => center + w) ⁻¹' ball center s = ball 0 s := by
        ext w; simp [mem_ball, dist_eq_norm]
      have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft center)
        (fun y => F (@inner ℝ _ _ y e)) (ball center s)
      rw [hpre] at h
      exact h.symm
    have hsmul : ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) s, F (@inner ℝ _ _ (center + w) e) ∂volume =
        s ^ d * ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, F (@inner ℝ _ _ (center + s • z) e) ∂volume := by
      have hball_smul : s • ball (0 : EuclideanSpace ℝ (Fin d)) 1 = ball 0 s := by
        ext w
        simp only [mem_smul_set_iff_inv_smul_mem₀ hs.ne', mem_ball_zero_iff,
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
        constructor
        · intro hw
          have := mul_lt_mul_of_pos_left hw hs
          simpa [hs.ne'] using this
        · intro hw
          have := mul_lt_mul_of_pos_left hw (inv_pos.mpr hs)
          simpa [hs.ne'] using this
      have h := Measure.setIntegral_comp_smul volume
        (fun w => F (@inner ℝ _ _ (center + w) e)) (ball 0 1) hs.ne'
      simp only [finrank_euclideanSpace_fin, hball_smul, smul_eq_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hs d))] at h
      have hpow_pos : 0 < s ^ d := pow_pos hs d
      have hmul := congr_arg (fun t => s ^ d * t) h
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      exact hmul.symm
    have hne : Nonempty (Fin d) := by
      by_contra h
      haveI : IsEmpty (Fin d) := not_nonempty_iff.mp h
      haveI : Subsingleton (EuclideanSpace ℝ (Fin d)) := inferInstance
      have h0 : e = 0 := Subsingleton.elim e 0
      rw [h0, norm_zero] at he
      norm_num at he
    have hvol_eq : (volume (ball center s)).toReal =
        s ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
    rw [htrans, hsmul, hvol_eq]
    have hpow_pos : 0 < s ^ d := pow_pos hs d
    rw [mul_div_mul_left _ _ hpow_pos.ne']
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  -- Compute ballAvg q 0 1 = F t₀ + (1/2) * s * α * ψ' - Cψ * s^2
  have hq_int : IntegrableOn q (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    have hcont : Continuous q :=
      ((continuous_const.add (continuous_const.mul
        (continuous_const.mul (continuous_const.add (continuous_id.inner continuous_const))))).sub
        continuous_const)
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
      ball_subset_closedBall
  have hq_avg : ballAvg q 0 1 = F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2 := by
    unfold ballAvg
    have hlin_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ z e)
        (ball 0 1) volume :=
      (continuous_id.inner continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) => F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2)
        (ball 0 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne) (hC := by simp)
    have hq_eq : q = fun z =>
        (F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2) + (ψ' * s) * @inner ℝ _ _ z e := by
      ext z; simp only [q]; ring
    rw [hq_eq, integral_add hconst_int (hlin_int.const_mul _),
      setIntegral_const, smul_eq_mul, Measure.real_def,
      integral_const_mul, ball_inner_integral_eq_zero e, mul_zero, add_zero]
    field_simp [hunit_pos.ne'] <;> ring
  have hF_int : IntegrableOn (fun z => F (@inner ℝ _ _ (center + s • z) e))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w => F (@inner ℝ _ _ (center + w) e)
    have h1_int : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin d)) s) volume := by
      have hpre : (fun w => center + w) ⁻¹' ball center s = ball 0 s := by
        ext w; simp [mem_ball, dist_eq_norm]
      have hmp : MeasurePreserving (fun w => center + w) volume volume :=
        measurePreserving_add_left volume center
      have h := (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft center)
        (f := fun y => F (@inner ℝ _ _ y e)) (s := ball center s)).mpr hint
      rwa [hpre] at h
    have hind : Integrable (Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) s) g) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr h1_int
    have hsmul_ind := hind.comp_smul hs.ne'
    have hsmul_eq : (fun z => Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) s) g (s • z)) =
        Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun z => g (s • z)) := by
      funext z
      have hmem : s • z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) s ↔ z ∈ ball 0 1 := by
        simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        exact mul_lt_iff_lt_one_right hs
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    rw [hsmul_eq] at hsmul_ind
    exact (integrable_indicator_iff measurableSet_ball).mp hsmul_ind
  rw [havg_eq, ← hq_avg]
  exact ballAvg_mono hq_int hF_int hpt

end R136

end
end

/-! ## R136.ShiftedWitness -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000

def dyadicRadius (k:ℕ):ℝ:=((2:ℝ)⁻¹)^k
lemma dyadicRadius_pos (k:ℕ):0< dyadicRadius k:=by unfold dyadicRadius;positivity
lemma dyadicRadius_tends:Tendsto dyadicRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma globalMonotone_profile_localIntegrable {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (e:BVSpace d):
    LocallyIntegrable (fun x=>F (@inner ℝ _ _ e x)) volume:=by
  rw [locallyIntegrable_iff]
  intro K hK
  have hC:Continuous (fun x:BVSpace d=>@inner ℝ _ _ e x):=continuous_const.inner continuous_id
  obtain ⟨B,hB⟩:=(hK.image hC).isBounded.exists_norm_le
  have hM:∀ x∈K,‖F (@inner ℝ _ _ e x)‖  ≤  max |F (-B)| |F B| :=by
    intro x hx
    have H:|@inner ℝ _ _ e x| ≤ B:=by simpa [Real.norm_eq_abs] using hB _ ⟨x,hx,rfl⟩
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le_neg (le_max_left |F (-B)| |F B|)).trans ((neg_abs_le _).trans (hF (abs_le.mp H).1)),
      (hF (abs_le.mp H).2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  letI:IsFiniteMeasure (volume.restrict K):=⟨by simpa using hK.measure_lt_top (μ:=volume)⟩
  apply (integrable_const (max |F (-B)| |F B|)).mono' ((hF.measurable.comp hC.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx
  exact hM x hx

lemma positive_open_ae_point {d:ℕ} {S D:Set (BVSpace d)} (hS:IsOpen S) (hne:S.Nonempty) (hSD:S⊆D)
    {p:BVSpace d→Prop} (hp:∀ᵐ x ∂volume.restrict D,p x):∃ x∈S,p x:=by
  have hp':∀ᵐ x ∂volume.restrict S,p x:=ae_mono (Measure.restrict_mono hSD (le_refl _)) hp
  have hx:∀ᵐ x ∂volume.restrict S,x∈S:=ae_restrict_mem hS.measurableSet
  haveI:NeBot (ae (volume.restrict S)):=by
    rw [ae_neBot]
    intro h
    have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
    simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
    exact (hS.measure_pos volume hne).ne' H
  exact (hx.and hp').exists

lemma shifted_profile_nonconstant {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F)
    (e:BVSpace d) (he:‖e‖=1) {a b c ε t ρ l:ℝ} (hε:0<ε) (ht:t∈Ioo a b)
    (hρ:0< ρ) (hρb:t+ρ< b) (hl:F t< l)
    (htouch:c-ε/(t-a)=F t) (hsupp:∀ z∈Ioc a b,c-ε/(z-a)  ≤  F z):
    ¬∃ K:ℝ,(fun x=>min (F (@inner ℝ _ _ e x)) l)=ᵐ[volume.restrict (ball (t•e) ρ)] fun _=>K:=by
  intro H
  obtain ⟨K,hK⟩:=H
  let D:=ball (t•e) ρ
  let DL:=D∩{x:BVSpace d|@inner ℝ _ _ e x< t}
  let DR:=D∩{x:BVSpace d|t< @inner ℝ _ _ e x ∧ @inner ℝ _ _ e x< b}
  have hDL:IsOpen DL:=isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hDR:IsOpen DR:=by
    change IsOpen (D ∩ ({x:BVSpace d|t< @inner ℝ _ _ e x} ∩ {x:BVSpace d|@inner ℝ _ _ e x< b}))
    exact isOpen_ball.inter ((isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const))
  have hdist(z:ℝ):dist (z•e) (t•e)=|z-t|:=by rw [dist_eq_norm,←sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
  have hDLne:DL.Nonempty:=by
    refine ⟨(t-ρ/2)•e,?_,?_⟩
    · change dist ((t-ρ/2)•e) (t•e)< ρ
      rw [hdist];rw [abs_lt];constructor <;> linarith
    · change @inner ℝ _ _ e ((t-ρ/2)•e)< t
      rw [axial_point_coord e he];linarith
  have hDRne:DR.Nonempty:=by
    refine ⟨(t+ρ/2)•e,?_,?_⟩
    · change dist ((t+ρ/2)•e) (t•e)< ρ
      rw [hdist,abs_lt];constructor <;> linarith
    · change t< @inner ℝ _ _ e ((t+ρ/2)•e) ∧ @inner ℝ _ _ e ((t+ρ/2)•e)< b
      rw [axial_point_coord e he];constructor <;> linarith
  obtain ⟨x,hx,hxK⟩:=positive_open_ae_point hDL hDLne inter_subset_left hK
  obtain ⟨y,hy,hyK⟩:=positive_open_ae_point hDR hDRne inter_subset_left hK
  have hlow:K  ≤  F t:=by
    change min (F (@inner ℝ _ _ e x)) l=K at hxK
    rw [←hxK]
    exact (min_le_left _ _).trans (hF hx.2.le)
  have hyI:@inner ℝ _ _ e y∈Ioc a b:=⟨ht.1.trans hy.2.1,hy.2.2.le⟩
  have hstrict:F t< F (@inner ℝ _ _ e y):=by
    have Hdiv:ε/(@inner ℝ _ _ e y-a)<ε/(t-a):=div_lt_div_of_pos_left hε (sub_pos.mpr ht.1) (by linarith [hy.2.1])
    linarith [hsupp _ hyI]
  have hh:F t< min (F (@inner ℝ _ _ e y)) l:=lt_min hstrict hl
  change min (F (@inner ℝ _ _ e y)) l=K at hyK
  linarith

/-- An actual dyadic shifted-ball witness and a local truncation which cannot
be constant, from a nonconstant left-continuous monotone axial profile. -/
theorem shifted_profile_witness {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (hLeft:∀ t,ContinuousWithinAt F (Iic t) t)
    (e:BVSpace d) (he:‖e‖=1) {α R:ℝ} (hα:0<α) (hR:0< R)
    (hnc:∃ t b:ℝ,t∈Ioo (-R) R ∧ b∈Ioo (-R) R ∧ F t< F b):
    ∃ (k:ℕ) (t l:ℝ),let s:=dyadicRadius k;let y₀:=t•e;let z:=y₀+(s*α/2)•e;
      t∈Ioo (-R) R ∧ F t< l ∧ l< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s ∧
      ball z s⊆ball 0 R ∧ ball y₀ (s*α/2)⊆ball 0 R ∧
      (∀ y∈ball y₀ (s*α/2),dist z y ≤ α*s ∧ ball y (4*s)⊆ball 0 R) ∧
      ¬∃ K:ℝ,(fun x=>min (F (@inner ℝ _ _ e x)) l)=ᵐ[volume.restrict (ball y₀ (s*α/2))]fun _=>K:=by
  obtain ⟨t₁,b,ht₁,hb,hjump⟩:=hnc
  have htb:t₁< b:=lt_of_not_ge (fun hh=>not_le_of_gt hjump (hF hh))
  obtain ⟨a,ha,hate⟩:=exists_between ht₁.1
  have haR:a∈Ioo (-R) R:=⟨ha,hate.trans ht₁.2⟩
  obtain ⟨ε,c,t,hε,ht,htouch,hsupp,_,hderpos⟩:=smooth_lower_support hate htb (hF.monotoneOn _)
    (fun t _=>hLeft t) ⟨F a,fun z hz=>hF hz.1.le⟩ hjump
  have htR:t∈Ioo (-R) R:=⟨ha.trans ht.1,ht.2.trans hb.2⟩
  let A:=α*(ε/(t-a)^2)/2
  let C:=(2*ε/(t-a)^3)*(α/2+1)^2
  have hA:0< A:=by dsimp [A];positivity
  have hC:0 ≤ C:=by have H:0 < t-a:=sub_pos.mpr ht.1;dsimp [C];positivity
  let δ:=min (min ((t-a)/2) (b-t)/(α/2+1)) (min ((R-|t|)/(α/2+4)) (A/(2*(C+1))))
  have hδ:0<δ:=by
    dsimp [δ]
    exact lt_min (div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by positivity))
      (lt_min (div_pos (sub_pos.mpr (abs_lt.mpr htR)) (by positivity)) (by positivity))
  obtain ⟨k,hk⟩:=(dyadicRadius_tends.eventually (Iio_mem_nhds hδ)).exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hsmall:s*(α/2+1) ≤ min ((t-a)/2) (b-t):=by
    exact ((lt_div_iff₀ (by positivity:0<α/2+1)).mp (hk.trans_le (min_le_left _ _))).le
  have hspace:|t|+(α/2+4)*s< R:=by
    have H:=hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have H':s*(α/2+4)< R-|t|:=(lt_div_iff₀ (by positivity:0<α/2+4)).mp H
    linarith
  have herr:s*C< A/2:=by
    have H:=hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have H':s*(2*(C+1))< A:=(lt_div_iff₀ (by positivity:0<2*(C+1))).mp H
    nlinarith
  let y₀:=t•e
  let z:=y₀+(s*α/2)•e
  let ρ:=s*α/2
  have hρ:0< ρ:=by dsimp [ρ];positivity
  have hρb:t+ρ< b:=by
    have H:=hsmall.trans (min_le_right _ _)
    dsimp [ρ];nlinarith
  have hy₀:‖y₀‖=|t|:=by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have hz:dist z y₀=ρ:=by dsimp [z,ρ];rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos hρ]
  have hzsub:ball z s⊆ball (0:BVSpace d) R:=by
    intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x z 0
    have H':=dist_triangle z y₀ 0
    simp only [hz,dist_zero_right,hy₀] at H'
    simp only [dist_zero_right] at H
    have hx':dist x z< s:=hx
    dsimp [ρ] at H'
    linarith
  have hDsub:ball y₀ ρ⊆ball (0:BVSpace d) R:=by
    intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x y₀ 0
    simp only [dist_zero_right,hy₀] at H
    have hx':dist x y₀< ρ:=hx
    dsimp [ρ] at hx';linarith
  have hL:=globalMonotone_profile_localIntegrable F hF e
  have hInt:IntegrableOn (fun x=>F (@inner ℝ _ _ x e)) (ball z s) volume:=by
    simpa only [real_inner_comm] using localIntegrable_ball hL z s
  have hycoord:@inner ℝ _ _ y₀ e=t:=by rw [real_inner_comm,axial_point_coord e he]
  have H:=shifted_ball_avg_lower_bound (F:=F) (a:=a) (b:=b) (c:=c) (ε:=ε) (α:=α) (s:=s) (e:=e) (y₀:=y₀) he hα hs hε
    (by rwa [hycoord]) (by rwa [hycoord]) hsupp (by rwa [hycoord]) hInt
  rw [hycoord] at H
  have havg:F t< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
    have H':F t+s*A-C*s^2 ≤ ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
      rw [show F t+s*A-C*s^2=F t+1/2*s*α*(ε/(t-a)^2)-C*s^2 by dsimp [A];ring]
      simpa only [C,z,real_inner_comm] using H
    have HH:0< s*(A-C*s):=mul_pos hs (by linarith)
    nlinarith
  let l:=(F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2
  have hl:F t< l:=by change F t < (F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2;linarith
  have hla:l< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by change (F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2 < ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s;linarith
  refine ⟨k,t,l,htR,hl,hla,hzsub,hDsub,?_,shifted_profile_nonconstant F hF e he hε ht hρ hρb hl htouch hsupp⟩
  intro y hy
  change y∈ball y₀ ρ at hy
  have hy':dist y y₀< ρ:=hy
  constructor
  · have H:=dist_triangle z y₀ y
    rw [hz,dist_comm y₀ y] at H
    dsimp [ρ] at H hy';linarith
  · intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x y 0
    have H':=dist_triangle y y₀ 0
    simp only [dist_zero_right,hy₀] at H'
    simp only [dist_zero_right] at H
    have hx':dist x y<4*s:=hx
    dsimp [ρ] at hy';linarith

end
end R136

end

/-! ## R136.BVAffine -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def rescaleHomeo {d:ℕ} (c:BVSpace d) (r:ℝ) (hr:r≠0):BVSpace d ≃ₜ BVSpace d:=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft c)

lemma rescaleHomeo_apply {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:r≠0):
    rescaleHomeo c r hr x=c+r•x:=rfl
lemma rescaleHomeo_symm_apply {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:r≠0):
    (rescaleHomeo c r hr).symm x=r⁻¹•(x-c):=by
  change (Homeomorph.smulOfNeZero r hr).symm ((Homeomorph.addLeft c).symm x)=_
  rw [Homeomorph.smulOfNeZero_symm_apply]
  change r⁻¹•(-c+x)=_
  congr 1
  abel

lemma rescaleHomeo_map_volume {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r):
    Measure.map (rescaleHomeo c r hr.ne') volume=(ENNReal.ofReal (r^d))⁻¹ • volume:=by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (rescaleHomeo c r hr.ne').continuous.measurable hS,Measure.smul_apply,smul_eq_mul]
  exact affine_preimage_volume c r hr S

lemma affine_integral {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r) (f:BVSpace d→ℝ):
    (∫ x,f (rescaleHomeo c r hr.ne' x))=(r^d)⁻¹*(∫ x,f x):=by
  calc
    _ = ∫ x,f x ∂Measure.map (rescaleHomeo c r hr.ne') volume := (integral_map_equiv (rescaleHomeo c r hr.ne').toMeasurableEquiv f).symm
    _ = _ := by rw [rescaleHomeo_map_volume c hr,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le d),smul_eq_mul]

lemma affine_localIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c:BVSpace d) {r:ℝ} (hr:0< r):LocallyIntegrable (fun x=>u (rescaleHomeo c r hr.ne' x)) volume:=by
  apply (locallyIntegrable_map_homeomorph (rescaleHomeo c r hr.ne')).mp
  rw [rescaleHomeo_map_volume c hr]
  intro x
  obtain ⟨S,hS,hI⟩:=hu x
  refine ⟨S,hS,?_⟩
  unfold IntegrableOn at *
  rw [Measure.restrict_smul]
  exact hI.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr d)))

lemma rescale_pull_test {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)):=by
  simp_rw [rescaleHomeo_symm_apply]
  exact hφ.comp (by fun_prop)

lemma rescale_pull_test_deriv {d:ℕ} (c y v:BVSpace d) {r:ℝ} (hr:0< r) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ):
    fderiv ℝ (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)) y v=
      r⁻¹*fderiv ℝ φ ((rescaleHomeo c r hr.ne').symm y) v:=by
  simp_rw [rescaleHomeo_symm_apply]
  have H:=((hφ.differentiable (by norm_num) (r⁻¹•(y-c))).hasFDerivAt.comp y
    (((hasFDerivAt_id y).sub (hasFDerivAt_const c y)).const_smul r⁻¹))
  change fderiv ℝ (φ ∘ fun y=>r⁻¹•(y-c)) y v=_
  have he : (fun z : BVSpace d => r⁻¹ • (z-c)) = r⁻¹ • (_root_.id - fun _ : BVSpace d => c) := by
    funext z; simp only [Pi.smul_apply,Pi.sub_apply,id_eq]
  rw [he,H.fderiv]
  simp

lemma rescale_pull_test_support {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r) (φ:BVSpace d→ℝ)
    (hK:HasCompactSupport φ):HasCompactSupport (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)):=by
  exact hK.comp_homeomorph (rescaleHomeo c r hr.ne').symm

lemma integral_test_deriv_zero {d:ℕ} (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,fderiv ℝ φ x v)=0:=by
  have H:=smooth_test_ibp (f:=fun _=>1) (by fun_prop) (hφ.of_le (by norm_num)) hK v
  simpa using H

end
end R136

end

/-! ## R136.ActualBlowupContradiction -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

lemma localL1_mono {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} {D E:Set (BVSpace d)}
    (hDE:D⊆E) (hu:IntegrableOn u E volume) (hus:∀ n,IntegrableOn (us n) E volume)
    (hT:Tendsto (fun n=>∫ x in E,‖us n x-u x‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0) :=by
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hT
  intro n
  exact integral_mono_measure (Measure.restrict_mono hDE (le_refl _)) (Eventually.of_forall fun _=>norm_nonneg _) ((hus n).sub hu).norm

lemma ballAvg_tendsto_localL1 {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (z:BVSpace d) {s:ℝ} (hs:0< s) (hu:IntegrableOn u (ball z s) volume)
    (hus:∀ n,IntegrableOn (us n) (ball z s) volume)
    (hT:Tendsto (fun n=>∫ x in ball z s,‖us n x-u x‖) atTop (𝓝 0)):
    Tendsto (fun n=>ballAvg (us n) z s) atTop (𝓝 (ballAvg u z s)) :=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>(∫ x in ball z s,‖us n x-u x‖)/(volume (ball z s)).toReal)
  · intro n
    simpa only [Real.norm_eq_abs] using ballAvg_sub_abs_le (hus n) hu
  · simpa using hT.div_const (volume (ball z s)).toReal

/-- The nonconstant nature of the axial profile is forced by a strictly
positive amount of actual (normalized) variation in a smaller ball. -/
lemma genuine_profile_nonconstant {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {R r r₀:ℝ} (hr₀:0< r₀) (hsmall:r₀< r) (hR:r< R)
    (hu:IntegrableOn u (ball 0 R) volume) (hus:∀ n,IntegrableOn (us n) (ball 0 R) volume)
    (hT:Tendsto (fun n=>∫ x in ball 0 R,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in ball 0 R,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    {c:ℝ} (hc:0< c) (hmass:∀ n,c ≤ ((G n).mass (ball 0 r₀)).toReal)
    (F:ℝ→ℝ) (hF:Monotone F) (hprofile:∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x)):
    ∃ t b:ℝ,t∈Ioo (-r) r ∧ b∈Ioo (-r) r ∧ F t< F b:=by
  by_contra! H
  have hr:0< r:=hr₀.trans hsmall
  have heq(t:ℝ) (ht:t∈Ioo (-r) r):F t=F 0:=by
    have h0:0∈Ioo (-r) r:=⟨by linarith,hr⟩
    exact le_antisymm (H 0 t h0 ht) (H t 0 ht h0)
  have hconst:∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F 0:=by
    filter_upwards [hprofile,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=r))] with x hx hxB
    exact hx.trans (heq _ (axialCoord_mem e he hxB))
  let φ:ContDiffBump (0:BVSpace d):=⟨r₀,(r₀+r)/2,hr₀,by linarith⟩
  have hC:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (φ:BVSpace d→ℝ):=φ.contDiff
  have hK:HasCompactSupport (φ:BVSpace d→ℝ):=φ.hasCompactSupport
  have hs:tsupport (φ:BVSpace d→ℝ)⊆ball (0:BVSpace d) r:=by
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [φ];linarith)
  have hpos:∀ x:BVSpace d,0 ≤ φ x:=φ.nonneg'
  have hge:∀ x∈ball (0:BVSpace d) r₀,1 ≤ φ x:=fun x hx=>le_of_eq (φ.one_of_mem_closedBall (ball_subset_closedBall hx)).symm
  have H':c ≤  -(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x e):=
    axialDistribution_positive_test G husloc measurableSet_ball measurableSet_ball (ball_subset_ball (hsmall.trans hR).le)
      hu hus hT e he herr hmass φ hC hK (hs.trans (ball_subset_ball hR.le)) hpos hge
  have heqTest:(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(∫ x,F 0*fderiv ℝ (φ:BVSpace d→ℝ) x e):=by
    rw [←test_action_indicator_same u _ _ hs,←test_action_indicator_same (fun _=>F 0) _ _ hs]
    rw [show (fun x=>((ball (0:BVSpace d) r).indicator u) x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(ball (0:BVSpace d) r).indicator (fun x=>u x*fderiv ℝ (φ:BVSpace d→ℝ) x e) by
      funext x;by_cases hx:x∈ball (0:BVSpace d) r <;> simp [hx]]
    rw [show (fun x=>((ball (0:BVSpace d) r).indicator (fun _=>F 0)) x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(ball (0:BVSpace d) r).indicator (fun x=>F 0*fderiv ℝ (φ:BVSpace d→ℝ) x e) by
      funext x;by_cases hx:x∈ball (0:BVSpace d) r <;> simp [hx]]
    rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [hconst] with x hx
    simp [hx]
  rw [heqTest,integral_const_mul,integral_test_deriv_zero _ hC hK e,mul_zero,neg_zero] at H'
  exact not_le_of_gt hc H'

/-- The actual blow-up contradiction, including local L¹ convergence, axial
profile and the shifted-ball/truncation step. The normalized data are actual
functions and finite gradient measures. No contact/detachment proposition,
coarea formula, or abstract profile is assumed. -/
theorem actual_blowup_contradiction {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} (huLoc:LocallyIntegrable u volume)
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {R r r₀ α c:ℝ} (hr₀:0< r₀) (hsmall:r₀< r) (hR:r< R) (hα:0<α) (hc:0< c)
    (hT:Tendsto (fun n=>∫ x in ball 0 R,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in ball 0 R,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    (hmass:∀ n,c ≤ ((G n).mass (ball 0 r₀)).toReal)
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (L:ℕ→BVSpace d→ℝ)
    (hgood:∀ n y,y∈A n→strongApproxValue (us n) y (L n y))
    (hbad:Tendsto (fun n=>(G n).mass (ball 0 R\A n)) atTop (𝓝 0))
    (err:ℕ→ℕ→ℝ) (hErr:∀ k,Tendsto (fun n=>err n k) atTop (𝓝 0))
    (hfail:∀ n y,y∈A n→∀ k z,dist z y ≤ α*dyadicRadius k→ball y (4*dyadicRadius k)⊆ball 0 R→
      ballAvg (us n) z (dyadicRadius k) ≤ L n y+err n k):False:=by
  let B:=ball (0:BVSpace d) R
  have hu:IntegrableOn u B volume:=localIntegrable_ball huLoc 0 R
  have hus(n:ℕ):IntegrableOn (us n) B volume:=localIntegrable_ball (husloc n) 0 R
  have haxial:=axialDistribution_of_L1_polar_limit G husloc measurableSet_ball hu hus hT e he herr
  have hr:0< r:=hr₀.trans hsmall
  obtain ⟨F,hF,hLeft,hprofile⟩:=axialDistribution_left_profile huLoc hr hR e he haxial
  have hnc:=genuine_profile_nonconstant G husloc hr₀ hsmall hR hu hus hT e he herr hc hmass F hF hprofile
  obtain ⟨k,t,l,H⟩:=shifted_profile_witness F hF hLeft e he hα hr hnc
  dsimp only at H
  obtain ⟨ht,hl,hla,hQ,hD,hAdmiss,hNC⟩:=H
  let s:=dyadicRadius k
  let y₀:=t•e
  let z:=y₀+(s*α/2)•e
  let D:=ball y₀ (s*α/2)
  let Q:=ball z s
  have hs:0< s:=dyadicRadius_pos _
  have hρ:0< s*α/2:=by positivity
  have hDB:D⊆B:=hD.trans (ball_subset_ball hR.le)
  have hQB:Q⊆B:=hQ.trans (ball_subset_ball hR.le)
  have hQeq:∀ᵐ x ∂volume.restrict Q,u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono hQ (le_refl _)) hprofile
  have hDeq:∀ᵐ x ∂volume.restrict D,u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono hD (le_refl _)) hprofile
  have hAvgEq:ballAvg u z s=ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
    unfold ballAvg
    rw [integral_congr_ae hQeq]
  have hla':l< ballAvg u z s:=by rw [hAvgEq];exact hla
  have HT:=ballAvg_tendsto_localL1 z hs (hu.mono_set hQB) (fun n=>(hus n).mono_set hQB) (localL1_mono hQB hu hus hT)
  have Hgt:∀ᶠ n:ℕ in atTop,l< ballAvg (us n) z s-err n k:= by
    have H:=HT.sub (hErr k)
    simp only [sub_zero] at H
    exact H.eventually (Ioi_mem_nhds hla')
  have HG:∀ᶠ n:ℕ in atTop,∀ y∈A n∩D,∃ a:ℝ,l ≤ a ∧ strongApproxValue (us n) y a:=by
    filter_upwards [Hgt] with n hn y hy
    have H:=hAdmiss y hy.2
    have H':=hfail n y hy.1 k z H.1 (H.2.trans (ball_subset_ball hR.le))
    exact ⟨L n y,by linarith,hgood n y hy.1⟩
  have HB:Tendsto (fun n=>(G n).mass (D\(A n∩D))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _=>zero_le) _
    intro n
    apply measure_mono
    intro x hx
    exact ⟨hDB hx.1,fun h=>hx.2 ⟨h,hx.1⟩⟩
  obtain ⟨K,hK⟩:=truncation_under_local_L1_convergence y₀ hρ husloc G (hu.mono_set hDB)
    (fun n=>(hus n).mono_set hDB) (localL1_mono hDB hu hus hT)
    (fun n=>A n∩D) (fun n=>(hA n).inter measurableSet_ball) l HG HB
  apply hNC
  refine ⟨K,?_⟩
  filter_upwards [hK,hDeq] with x hx hx'
  simpa only [←hx'] using hx

end
end R136

end
/-! ## R136.BVRescale -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def rescaleDatum {d:ℕ} (u:BVSpace d→ℝ) (c:BVSpace d) (r a m:ℝ) (hr:r≠0):BVSpace d→ℝ:=
  fun x=>(u (rescaleHomeo c r hr x)-m)/a

lemma rescaleDatum_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c:BVSpace d) {r:ℝ} (hr:0< r) (a m:ℝ):LocallyIntegrable (rescaleDatum u c r a m hr.ne') volume:=by
  have H:= (affine_localIntegrable hu c hr).sub (locallyIntegrable_const m)
  convert H.smul a⁻¹ using 1
  funext x
  simp [rescaleDatum,div_eq_inv_mul,smul_eq_mul]

/-- Actual polar gradient certificate under positive affine change of spatial
variables, subtraction of a constant, and positive scalar normalization. -/
def rescalePolarGradient {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0< a) (m:ℝ):
    PolarGradient univ (rescaleDatum u c r a m hr.ne') :=by
  let T:=rescaleHomeo c r hr.ne'
  let b:ℝ:=r/(r^d*a)
  have hb:0< b:=by dsimp [b];positivity
  let ν:=Measure.map T.symm G.mass
  let C:=ENNReal.ofReal b
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hν:ν univ=G.mass univ:=by simp [ν,Measure.map_apply T.symm.continuous.measurable]
  refine { mass:=C • ν
           finite:=by rw [Measure.smul_apply,smul_eq_mul,hν];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.finite
           supported:=by simp
           polar:=G.polar ∘ T
           polar_measurable:=G.polar_measurable.comp T.continuous.measurable
           polar_unit:=?_
           ibp:=?_ }
  · apply ae_smul_measure
    change ∀ᵐ x ∂Measure.map T.symm G.mass,‖G.polar (T x)‖=1
    have hM:MeasurableSet {x:BVSpace d|‖G.polar (T x)‖=1}:=measurableSet_eq_fun ((G.polar_measurable.comp T.continuous.measurable).norm) measurable_const
    exact (ae_map_iff T.symm.continuous.measurable.aemeasurable hM).mpr (by simpa using G.polar_unit)
  · intro φ hφ hK _ v
    let ψ:=fun y=>φ (T.symm y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=rescale_pull_test c hr φ hφ
    have hψK:HasCompactSupport ψ:=rescale_pull_test_support c hr φ hK
    have hder(y:BVSpace d):fderiv ℝ ψ y v=r⁻¹*fderiv ℝ φ (T.symm y) v:=rescale_pull_test_deriv c y v hr φ hφ
    have hψI:Integrable (fun y=>u y*fderiv ℝ ψ y v) volume:=local_test_product_integrable hu ψ (hψ.of_le (by norm_num)) hψK v
    have hU:LocallyIntegrable (fun x=>u (T x)) volume:=affine_localIntegrable hu c hr
    have hUI:Integrable (fun x=>u (T x)*fderiv ℝ φ x v) volume:=local_test_product_integrable hU φ (hφ.of_le (by norm_num)) hK v
    have hCI:Integrable (fun x=>m*fderiv ℝ φ x v) volume:=local_test_product_integrable (locallyIntegrable_const _) φ (hφ.of_le (by norm_num)) hK v
    have hconst:(∫ x,m*fderiv ℝ φ x v)=0:=by rw [integral_const_mul,integral_test_deriv_zero φ hφ hK v,mul_zero]
    have hcomp:(∫ x,u (T x)*fderiv ℝ φ x v) = r*(∫ x,u (T x)*fderiv ℝ ψ (T x) v):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change u (T x)*fderiv ℝ φ x v=r*(u (T x)*fderiv ℝ ψ (T x) v)
      rw [hder,T.symm_apply_apply]
      field_simp [hr.ne']
    have hscale:(∫ x,u (T x)*fderiv ℝ ψ (T x) v)=(r^d)⁻¹*(∫ y,u y*fderiv ℝ ψ y v):=
      affine_integral c hr (fun y=>u y*fderiv ℝ ψ y v)
    have hL: -(∫ x,rescaleDatum u c r a m hr.ne' x*fderiv ℝ φ x v) = b * (-(∫ y,u y*fderiv ℝ ψ y v)) :=by
      simp only [rescaleDatum,div_eq_inv_mul]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      simp_rw [sub_mul]
      rw [integral_sub hUI hCI,hconst,sub_zero,hcomp,hscale]
      unfold b
      ring
    rw [hL,G.ibp ψ hψ hψK (subset_univ _) v,integral_smul_measure]
    change b*(∫ y,φ (T.symm y)*@inner ℝ _ _ (G.polar y) v ∂G.mass)=C.toReal • (∫ x,φ x*@inner ℝ _ _ (G.polar (T x)) v ∂ν)
    rw [ENNReal.toReal_ofReal hb.le,smul_eq_mul]
    congr 1
    have H:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv (fun x=>φ x*@inner ℝ _ _ (G.polar (T x)) v)
    simpa [ν] using H.symm

lemma rescalePolarGradient_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0< a) (m:ℝ)
    {S:Set (BVSpace d)} (hS:MeasurableSet S):
    (rescalePolarGradient hu G c hr ha m).mass S=ENNReal.ofReal (r/(r^d*a))*G.mass ((rescaleHomeo c r hr.ne') '' S) :=by
  change (ENNReal.ofReal (r/(r^d*a)) • Measure.map (rescaleHomeo c r hr.ne').symm G.mass) S=_
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (rescaleHomeo c r hr.ne').symm.continuous.measurable hS]
  have hEq:(rescaleHomeo c r hr.ne').symm ⁻¹' S=(rescaleHomeo c r hr.ne') '' S:=by
    ext x
    constructor
    · intro hx
      exact ⟨(rescaleHomeo c r hr.ne').symm x,hx,(rescaleHomeo c r hr.ne').apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [hEq]

end
end R136

end

/-! ## R136.BlowupNormalize -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

lemma datum_sub_const_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (m:ℝ):
    LocallyIntegrable (fun x=>u x-m) volume:=hu.sub (locallyIntegrable_const _)

def subtractConstantPolar {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (m:ℝ):PolarGradient univ (fun x=>u x-m):=by
  refine { mass:=G.mass
           finite:=G.finite
           supported:=G.supported
           polar:=G.polar
           polar_measurable:=G.polar_measurable
           polar_unit:=G.polar_unit
           ibp:=?_ }
  intro φ hφ hK hs v
  simp_rw [sub_mul]
  rw [integral_sub (local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable (locallyIntegrable_const _) φ (hφ.of_le (by norm_num)) hK v),
    integral_const_mul,integral_test_deriv_zero φ hφ hK v,mul_zero,sub_zero]
  exact G.ibp φ hφ hK hs v

lemma strongApproxValue_sub_const {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L) (m:ℝ):strongApproxValue (fun x=>u x-m) x (L-m):=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  congr 2
  ring

lemma ballAvg_sub_const {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (z:BVSpace d) {s:ℝ} (hs:0< s) (m:ℝ):ballAvg (fun x=>u x-m) z s=ballAvg u z s-m:=by
  let μ:=volume.restrict (ball z s)
  have hI:Integrable u μ:=localIntegrable_ball hu z s
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=z) (r:=s))⟩
  have hV:0<(volume (ball z s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume z hs).ne' measure_ball_lt_top.ne
  unfold ballAvg
  rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]
  field_simp [hV.ne']
  rfl

lemma polar_fixed_direction_error {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (e e':BVSpace d) (D:Set (BVSpace d)):
    (∫ x in D,‖G.polar x-e‖ ∂G.mass) ≤ (∫ x in D,‖G.polar x-e'‖ ∂G.mass)+‖e'-e‖*(G.mass D).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [←mul_comm ((G.mass D).toReal),←show (∫ _x in D,‖e'-e‖ ∂G.mass)=(G.mass D).toReal*‖e'-e‖ by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]]
  rw [←integral_add (polar_error_integrable G e' D) (integrable_const _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((polar_error_integrable G e' D).add (integrable_const _))
  apply Eventually.of_forall
  intro x
  exact norm_sub_le_norm_sub_add_norm_sub _ e' _

/-- A normalized bad sequence cannot exist, without assuming a compactness
or limiting-profile receiver. Only actual data on a fixed ball and genuine
small bad-set/polar errors enter. -/
theorem no_normalized_bad_sequence {d:ℕ} [Nonempty (Fin d)]
    (us:ℕ→BVSpace d→ℝ) (G:∀ n,PolarGradient univ (us n))
    (hu:∀ n,LocallyIntegrable (us n) volume) (es:ℕ→BVSpace d) (he:∀ n,‖es n‖=1)
    {α c:ℝ} (hα:0<α) (hc:0< c)
    (hmassUp:∀ n,(G n).mass (ball 0 1) ≤ 1)
    (hmassLow:∀ n,c ≤ ((G n).mass (ball 0 (1/2))).toReal)
    (herr:Tendsto (fun n=>∫ x in ball 0 1,‖(G n).polar x-es n‖ ∂(G n).mass) atTop (𝓝 0))
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (L:ℕ→BVSpace d→ℝ)
    (hgood:∀ n y,y∈A n→strongApproxValue (us n) y (L n y))
    (hbad:Tendsto (fun n=>(G n).mass (ball 0 1\A n)) atTop (𝓝 0))
    (err:ℕ→ℕ→ℝ) (hErr:∀ k,Tendsto (fun n=>err n k) atTop (𝓝 0))
    (hfail:∀ n y,y∈A n→∀ k z,dist z y ≤ α*dyadicRadius k→ball y (4*dyadicRadius k)⊆ball 0 1→
      ballAvg (us n) z (dyadicRadius k) ≤ L n y+err n k):False:=by
  let s:ℝ:=15/16
  let R:ℝ:=7/8
  let r:ℝ:=3/4
  let m:=fun n=>realBallMean (us n) 0 s
  let v:=fun n x=>us n x-m n
  let H:∀ n,PolarGradient univ (v n):=fun n=>subtractConstantPolar (hu n) (G n) (m n)
  have hv(n:ℕ):LocallyIntegrable (v n) volume:=datum_sub_const_locallyIntegrable (hu n) (m n)
  have hI(n:ℕ):IntegrableOn (v n) (ball 0 s) volume:=localIntegrable_ball (hv n) 0 s
  have hL1(n:ℕ):(∫ x in ball 0 s,‖v n x‖) ≤ (2:ℝ)^d*(2*s):=by
    have HH:=bv_poincare_ball (hu n) (G n) (0:BVSpace d) (by dsimp [s];norm_num:0< s) (by dsimp [s];norm_num:s< 1)
    have HE:ENNReal.ofReal (∫ x in ball 0 s,‖v n x‖)=(∫⁻ x in ball 0 s,ENNReal.ofReal |us n x-m n|):=by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hI n)]
      simp only [Real.eNorm_eq_ofReal_abs,v]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity:0 ≤ (2:ℝ)^d*(2*s))).mp
    rw [HE]
    refine HH.trans ?_
    rw [ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ 2^d),ENNReal.ofReal_pow (by norm_num:(0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right (hmassUp n) _).trans_eq (mul_one _)
  obtain ⟨e,heS,ι,hι,heT⟩:=(isCompact_sphere (0:BVSpace d) 1).tendsto_subseq (fun n=>by simpa [mem_sphere,dist_zero_right] using he n)
  have he1:‖e‖=1:=by simpa [mem_sphere,dist_zero_right] using heS
  obtain ⟨u,j,hj,huI,huT⟩:=bv_local_compactness (v ∘ ι) (fun n=>hv _) (fun n=>H (ι n)) (0:BVSpace d)
    (r:=R) (s:=s) (R:=1) (M:=(2:ℝ)^d*(2*s)) (N:=1)
    (by dsimp [s,R];norm_num) (by dsimp [s];norm_num) (by positivity) (by norm_num)
    (fun n=>hL1 _) (fun n=>by simpa [H,subtractConstantPolar] using hmassUp (ι n))
  let ρ:=ι ∘ j
  have hρ:StrictMono ρ:=hι.comp hj
  let B:=ball (0:BVSpace d) R
  let w:=B.indicator u
  have hwI:Integrable w volume:=(integrable_indicator_iff measurableSet_ball).mpr huI
  have hwT:Tendsto (fun n=>∫ x in B,‖v (ρ n) x-w x‖) atTop (𝓝 0):=by
    have hEq(n:ℕ):(∫ x in B,‖v (ρ n) x-w x‖)=(∫ x in B,‖v (ι (j n)) x-u x‖):=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))] with x hx
      simp [w,B,hx,ρ]
    simp_rw [hEq]
    exact huT
  have herr':Tendsto (fun n=>∫ x in B,‖(H (ρ n)).polar x-e‖ ∂(H (ρ n)).mass) atTop (𝓝 0):=by
    have HB:B⊆ball (0:BVSpace d) 1:=ball_subset_ball (by dsimp [R];norm_num)
    have H0:Tendsto (fun n=>∫ x in B,‖(G (ρ n)).polar x-es (ρ n)‖ ∂(G (ρ n)).mass) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ (herr.comp hρ.tendsto_atTop)
      intro n
      exact integral_mono_measure (Measure.restrict_mono HB (le_refl _)) (Eventually.of_forall fun _=>norm_nonneg _) (polar_error_integrable (G (ρ n)) (es (ρ n)) _)
    have He:Tendsto (fun n=>‖es (ρ n)-e‖) atTop (𝓝 0):=by
      have HT:=heT.comp hj.tendsto_atTop
      simpa [Function.comp_def,ρ,←dist_eq_norm] using HT.dist (tendsto_const_nhds (x:=e))
    have HU:Tendsto (fun n=>(∫ x in B,‖(G (ρ n)).polar x-es (ρ n)‖ ∂(G (ρ n)).mass)+‖es (ρ n)-e‖) atTop (𝓝 0):=by
      simpa using H0.add He
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ HU
    intro n
    change (∫ x in B,‖(G (ρ n)).polar x-e‖ ∂(G (ρ n)).mass) ≤ _
    refine (polar_fixed_direction_error (G (ρ n)) e (es (ρ n)) B).trans ?_
    apply add_le_add_right
    have hm:((G (ρ n)).mass B).toReal ≤ 1:=by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono HB).trans (hmassUp (ρ n)))
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _) |>.trans_eq (mul_one _)
  have hbad':Tendsto (fun n=>(H (ρ n)).mass (B\A (ρ n))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbad.comp hρ.tendsto_atTop) (fun _=>zero_le) _
    intro n
    change (G (ρ n)).mass (B\A (ρ n)) ≤ _
    exact measure_mono (Set.diff_subset_diff_left (ball_subset_ball (by dsimp [R];norm_num)))
  apply actual_blowup_contradiction (u:=w) (us:=v ∘ ρ) hwI.locallyIntegrable (fun n=>H (ρ n)) (fun n=>hv _)
    (R:=R) (r:=r) (r₀:=1/2) (α:=α) (c:=c) (by norm_num) (by dsimp [r];norm_num) (by dsimp [r,R];norm_num)
    hα hc hwT e he1 herr' (fun n=>hmassLow (ρ n)) (A ∘ ρ) (fun n=>hA _) (fun n x=>L (ρ n) x-m (ρ n))
    (fun n y hy=>strongApproxValue_sub_const (hgood (ρ n) y hy) (m (ρ n))) hbad' (fun n k=>err (ρ n) k)
    (fun k=>(hErr k).comp hρ.tendsto_atTop)
  intro n y hy k z hz hball
  change ballAvg (fun x=>us (ρ n) x-m (ρ n)) z (dyadicRadius k) ≤ _
  rw [ballAvg_sub_const (hu (ρ n)) z (dyadicRadius_pos k)]
  have H':=hfail (ρ n) y hy k z hz (hball.trans (ball_subset_ball (by dsimp [R];norm_num)))
  linarith

end
end R136

end

/-! ## R136.BVLevelLocalityAction -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def negativePolar {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u):PolarGradient univ (fun x=> -u x):=by
  refine { mass:=G.mass
           finite:=G.finite
           supported:=G.supported
           polar:=fun x=> -G.polar x
           polar_measurable:=G.polar_measurable.neg
           polar_unit:=by filter_upwards [G.polar_unit] with x hx;simpa using hx
           ibp:=?_ }
  intro φ hφ hK hs v
  simp only [neg_mul,integral_neg,neg_neg,inner_neg_left,mul_neg]
  have H:=G.ibp φ hφ hK hs v
  linarith

lemma strongApproxValue_neg {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):strongApproxValue (fun x=> -u x) x (-L):=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  rw [neg_sub_neg,abs_sub_comm]

lemma integral_hardMin_neg_split {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,u x*fderiv ℝ φ x v)=(∫ x,min (u x) 0*fderiv ℝ φ x v)-(∫ x,min (-u x) 0*fderiv ℝ φ x v):=by
  change (∫ x,u x*fderiv ℝ φ x v)=(∫ x,min (u x) 0*fderiv ℝ φ x v)-(∫ x,min ((-u) x) 0*fderiv ℝ φ x v)
  rw [←integral_sub (local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable (lipOne_localIntegrable hu.neg (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change u x*fderiv ℝ φ x v=min (u x) 0*fderiv ℝ φ x v-min (-u x) 0*fderiv ℝ φ x v
  rcases le_total (u x) 0 with h|h
  · rw [min_eq_left h,min_eq_right (by linarith:0 ≤  -u x)];ring
  · rw [min_eq_right h,min_eq_left (by linarith: -u x ≤ 0)];ring

/-- Local test action vanishing bound on any set of true zero approximate
value. No distribution derivative chain rule or coarea assumption. -/
theorem level_zero_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A D:Set (BVSpace d)}
    (hA:MeasurableSet A) (hD:MeasurableSet D) (ha:∀ x∈A,strongApproxValue u x 0)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hb:∀ x,|φ x| ≤ 1) (v:BVSpace d):
    |∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 2*‖v‖*(G.mass (D\A)).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H1:=hardMin_action_bound hu G hD hA (l:=0) (fun x hx=>⟨0,le_rfl,ha x hx⟩) φ hφ hK hs hb v
  have H2:=hardMin_action_bound hu.neg (negativePolar G) hD hA (l:=0) (fun x hx=>⟨0,le_rfl,by
      have he : -u = (fun y => -u y) := by funext y; simp only [Pi.neg_apply]
      rw [he]; simpa only [neg_zero] using strongApproxValue_neg (ha x hx)⟩) φ hφ hK hs hb v
  change ENNReal.ofReal |∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ENNReal.ofReal ‖v‖*(ENNReal.ofReal 1*G.mass (D\A)) at H2
  simp only [ENNReal.ofReal_one,one_mul] at H1 H2
  have H1':|∫ x,min (u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(G.mass (D\A)).toReal:=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne H1
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] using H
  have H2':|∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(G.mass (D\A)).toReal:=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne H2
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] using H
  rw [←G.ibp φ hφ hK (subset_univ _) v,abs_neg,integral_hardMin_neg_split hu φ hφ hK v]
  let a : ℝ := ∫ x,min (u x) 0*fderiv ℝ φ x v
  let b : ℝ := ∫ x,min (-u x) 0*fderiv ℝ φ x v
  change |a-b| ≤ 2*‖v‖*(G.mass (D\A)).toReal
  have H : |a-b| ≤ |a|+|b| := by
    rw [sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le a (-b)
  have h1 : |a| ≤ ‖v‖ * (G.mass (D\A)).toReal := H1'
  have h2 : |b| ≤ ‖v‖ * (G.mass (D\A)).toReal := H2'
  exact H.trans (by linarith only [h1,h2])


end
end R136

end

/-! ## R136.DyadicMeasureSelection -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2100000

def fourRadius (n:ℕ):ℝ:=((4:ℝ)⁻¹)^n
lemma fourRadius_pos (n:ℕ):0< fourRadius n:=by unfold fourRadius;positivity
lemma fourRadius_tends:Tendsto fourRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma fourRadius_dyadic (n:ℕ):fourRadius n=dyadicRadius (2*n):=by unfold fourRadius dyadicRadius;rw [pow_mul];norm_num
lemma fourRadius_add (n m:ℕ):fourRadius (n+m)=fourRadius n*fourRadius m:=pow_add _ _ _
lemma fourRadius_succ (n:ℕ):fourRadius (n+1)=fourRadius n/4:=by unfold fourRadius;rw [pow_succ,div_eq_mul_inv]

lemma fourRadius_tends_pos:Tendsto fourRadius atTop (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨fourRadius_tends,Eventually.of_forall fourRadius_pos⟩

lemma measure_ratio_eventual_finite {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ᶠ n:ℕ in atTop,volume (closedBall x (fourRadius n))  ≤  C*μ (closedBall x (fourRadius n)) :=by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (volume:Measure (BVSpace d)) μ,Measure.rnDeriv_ne_top (volume:Measure (BVSpace d)) μ] with x hx hfin
  let C:ℝ≥0∞:=volume.rnDeriv μ x+1
  have hC:C≠⊤:=(ENNReal.add_lt_top.mpr ⟨hfin.lt_top,ENNReal.one_lt_top⟩).ne
  have hlt:volume.rnDeriv μ x< C:=ENNReal.lt_add_right hfin one_ne_zero
  refine ⟨C,hC,?_⟩
  filter_upwards [(hx.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hlt)] with n hn
  have hn':volume (closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))  ≤  C:=hn.le
  exact (ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl (measure_ne_top _ _))).mp hn'

/-- A closed-ball differentiation argument gives arbitrarily small dyadic
radii with a nontrivial closed quarter-ball mass. This avoids any assumed
packing receiver and accommodates possible mass on spherical boundaries. -/
theorem measure_frequent_four_doubling {d:ℕ} [Nonempty (Fin d)] (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∃ᶠ n:ℕ in atTop,((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n))  ≤  μ (closedBall x (fourRadius (n+1))) :=by
  filter_upwards [measure_ratio_eventual_finite μ] with x hx
  obtain ⟨C,hC,hRatio⟩:=hx
  by_contra h
  have hFail:∀ᶠ n:ℕ in atTop,μ (closedBall x (fourRadius (n+1)))  ≤  ((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n)):=by
    have H:∀ᶠ n:ℕ in atTop,¬(((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n))  ≤  μ (closedBall x (fourRadius (n+1)))):=not_frequently.mp h
    exact H.mono fun _ hn=>(lt_of_not_ge hn).le
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hRatio.and hFail)
  let q:ℝ≥0∞:=((4:ℝ≥0∞)^(d+1))⁻¹
  let M:ℝ≥0∞:=μ (closedBall x (fourRadius N))
  have hMt:M≠⊤:=measure_ne_top _ _
  have hdec(m:ℕ):μ (closedBall x (fourRadius (N+m)))  ≤  q^m*M:=by
    induction m with
    | zero=>simp [M]
    | succ m ih=>
      have H:μ (closedBall x (fourRadius ((N+m)+1)))  ≤  q*μ (closedBall x (fourRadius (N+m))):=(hN _ (by omega)).2
      calc
        _ ≤ q*μ (closedBall x (fourRadius (N+m))):=H
        _ ≤ q*(q^m*M):=mul_le_mul_right ih _
        _=q^(m+1)*M:=by rw [pow_succ',mul_assoc]
  let V:=volume (closedBall x (fourRadius N))
  have hV0:V≠0:=(measure_closedBall_pos volume x (fourRadius_pos _)).ne'
  have hVeq(m:ℕ):volume (closedBall x (fourRadius (N+m)))=ENNReal.ofReal ((fourRadius m)^d)*V:=by
    unfold V
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,Measure.addHaar_closedBall_eq_addHaar_ball,
      volume_ball_scale x (fourRadius_pos _),volume_ball_scale x (fourRadius_pos _),fourRadius_add,mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (fourRadius_pos _).le _)]
    rw [mul_assoc,mul_left_comm (ENNReal.ofReal (fourRadius N^d))]
  have hVbound(m:ℕ):V  ≤  C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M:=by
    let A:=ENNReal.ofReal ((fourRadius m)^d)
    have hA0:A≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (fourRadius_pos _) _)
    have hAt:A≠⊤:=ENNReal.ofReal_ne_top
    have H: A*V  ≤  C*(q^m*M):=by rw [←hVeq m];exact ((hN (N+m) (by omega)).1).trans (mul_le_mul_right (hdec m) _)
    have Hq:q^m=A*(ENNReal.ofReal ((4:ℝ)⁻¹))^m:=by
      unfold q A fourRadius
      rw [pow_succ,ENNReal.mul_inv (Or.inr (by norm_num:(4:ℝ≥0∞)≠⊤)) (Or.inr (by norm_num:(4:ℝ≥0∞)≠0)), mul_pow]
      simp only [ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity:0 ≤ (4:ℝ)⁻¹),inv_pow,←pow_mul]
      rw [ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num:(0:ℝ)<4) _),ENNReal.ofReal_pow (by norm_num:(0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,←ENNReal.inv_pow,←pow_mul,Nat.mul_comm d m]
    rw [Hq,show C*(A*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M)=A*(C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M) by ac_rfl] at H
    by_contra! hh
    exact not_lt_of_ge H (ENNReal.mul_lt_mul_right hA0 hAt hh)
  have Hlim:Tendsto (fun m=>C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M) atTop (𝓝 0):=by
    have H:Tendsto (fun m=>ENNReal.ofReal ((4:ℝ)⁻¹)^m) atTop (𝓝 0):=by
      have H0:Tendsto (fun m=>ENNReal.ofReal (fourRadius m)) atTop (𝓝 0):=by
        simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp fourRadius_tends)
      convert H0 using 1
      funext m
      rw [fourRadius,ENNReal.ofReal_pow (by positivity)]
    simpa [Function.comp_def] using (ENNReal.continuous_mul_const hMt).continuousAt.tendsto.comp
      ((ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp H)
  exact hV0 (le_antisymm (ge_of_tendsto' Hlim hVbound) (zero_le))

end
end R136

end

/-! ## R136.ActualGoodBlowupSelection -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma measure_restrict_neBot {d:ℕ} (μ:Measure (BVSpace d)) {E:Set (BVSpace d)} (hE:0<μ E):
    NeBot (ae (μ.restrict E)):=by
  rw [ae_neBot]
  intro h
  have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
  simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
  exact hE.ne' H

/-- Select an actual polar-typical point, with a dyadic radius below any
prescribed starting scale, and quantitative normalized error budgets. -/
theorem actual_good_blowup_selection {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (G:PolarGradient univ u) {E:Set (BVSpace d)} (hE:MeasurableSet E) (hpos:0< G.mass E)
    {η:ℝ} (hη:0<η) (k₀:ℕ):
    ∃ (x:BVSpace d) (n:ℕ), x∈E ∧ k₀ ≤ n ∧ ‖G.polar x‖=1 ∧
      0< G.mass (closedBall x (fourRadius n)) ∧
      ((4:ℝ≥0∞)^(d+1))⁻¹*G.mass (closedBall x (fourRadius n)) ≤ G.mass (closedBall x (fourRadius (n+1))) ∧
      G.mass (Eᶜ∩closedBall x (fourRadius n))/G.mass (closedBall x (fourRadius n))< ENNReal.ofReal η ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x (fourRadius n))< ENNReal.ofReal η :=by
  let μ:=G.mass
  letI:IsFiniteMeasure μ:=⟨G.finite⟩
  letI:NeBot (ae (μ.restrict E)):=measure_restrict_neBot μ hpos
  have hP:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable (Besicovitch.vitaliFamily μ) (polarGradient_integrable G)
  have hPclosed:∀ᵐ x ∂μ,Tendsto (fun r=>
      (∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    filter_upwards [hP] with x hx
    simpa only [ofReal_norm,Function.comp_def] using hx.comp (Besicovitch.tendsto_filterAt μ x)
  have hAll:∀ᵐ x ∂μ.restrict E,x∈E ∧ ‖G.polar x‖=1 ∧
      (∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ᶠ n:ℕ in atTop,volume (closedBall x (fourRadius n)) ≤ C*μ (closedBall x (fourRadius n))) ∧
      (∃ᶠ n:ℕ in atTop,((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n)) ≤ μ (closedBall x (fourRadius (n+1)))) ∧
      Tendsto (fun r=>μ (Eᶜ∩closedBall x r)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 (Eᶜ.indicator 1 x)) ∧
      Tendsto (fun r=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) :=by
    filter_upwards [ae_restrict_mem (μ:=μ) hE,ae_restrict_of_ae G.polar_unit,
      ae_restrict_of_ae (measure_ratio_eventual_finite μ),ae_restrict_of_ae (measure_frequent_four_doubling μ),
      ae_restrict_of_ae (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hE.compl),ae_restrict_of_ae hPclosed] with x h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨x,hxE,hxunit,hxratio,hxdouble,hxEratio,hxpolar⟩:=hAll.exists
  have hxEratio':Tendsto (fun r=>μ (Eᶜ∩closedBall x r)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [indicator_of_notMem (show x∉Eᶜ from fun h=>h hxE)] using hxEratio
  have hη':(0:ℝ≥0∞)< ENNReal.ofReal η:=ENNReal.ofReal_pos.mpr hη
  have hEsmall:∀ᶠ n:ℕ in atTop,μ (Eᶜ∩closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))< ENNReal.ofReal η:=
    (hxEratio'.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hη')
  have hPsmall:∀ᶠ n:ℕ in atTop,(∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x (fourRadius n))< ENNReal.ofReal η:=
    (hxpolar.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hη')
  obtain ⟨C,hC,hCx⟩:=hxratio
  have hposN:∀ᶠ n:ℕ in atTop,0<μ (closedBall x (fourRadius n)):=by
    filter_upwards [hCx] with n hn
    by_contra! hn'
    have H:μ (closedBall x (fourRadius n))=0:=le_antisymm hn' (zero_le)
    rw [H,mul_zero] at hn
    exact not_le_of_gt (measure_closedBall_pos volume x (fourRadius_pos n)) hn
  have H:∀ᶠ n:ℕ in atTop,k₀ ≤ n ∧ 0<μ (closedBall x (fourRadius n)) ∧
      μ (Eᶜ∩closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))< ENNReal.ofReal η ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x (fourRadius n))< ENNReal.ofReal η:=by
    filter_upwards [eventually_ge_atTop k₀,hposN,hEsmall,hPsmall] with n hn hn' hE' hP'
    exact ⟨hn,hn',hE',hP'⟩
  obtain ⟨n,hn,hnDouble⟩:=(hxdouble.and_eventually H).exists
  exact ⟨x,n,hxE,hnDouble.1,hxunit,hnDouble.2.1,hn,hnDouble.2.2.1,hnDouble.2.2.2⟩

end
end R136

end

/-! ## R136.BVLevelLocality -/

@[expose] public section
open scoped Manifold ContDiff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap Function
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

/-- Smooth compact cutoff between a compact set and any open neighborhood. -/
lemma compact_smooth_cutoff {d:ℕ} {K D:Set (BVSpace d)} (hK:IsCompact K) (hD:IsOpen D) (hKD:K⊆D):
    ∃ φ:BVSpace d→ℝ,ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ⊆D ∧
      (∀ x,0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x∈K,φ x=1):=by
  obtain ⟨δ,hδ,hδsub⟩:=hK.exists_cthickening_subset_open hD hKD
  obtain ⟨ε,hε,hεK⟩:=hK.exists_isCompact_cthickening
  let r:=min δ ε
  have hr:0< r:=lt_min hδ hε
  have hX:IsCompact (cthickening r K):=hεK.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hXD:cthickening r K⊆D:=(cthickening_mono (min_le_left _ _) _).trans hδsub
  obtain ⟨φ,hφ,hRange,hSupport,hOne⟩:=exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞))
    (isOpen_thickening (δ:=r) (E:=K)) hK.isClosed (self_subset_thickening hr K)
  have hs:tsupport φ⊆cthickening r K:=by
    unfold tsupport;rw [hSupport];exact closure_thickening_subset_cthickening r K
  exact ⟨φ,hφ,hX.of_isClosed_subset isClosed_closure hs,hs.trans hXD,fun x=>hRange (mem_range_self x),fun x hx=>(hOne x).mp hx⟩

lemma polar_inner_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (v:BVSpace d):
    Integrable (fun x=>@inner ℝ _ _ (G.polar x) v) G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply (integrable_const ‖v‖).mono' (G.polar_measurable.aestronglyMeasurable.inner aestronglyMeasurable_const)
  filter_upwards [G.polar_unit] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (G.polar x) v).trans_eq (by rw [hx,one_mul])

lemma compact_test_inner_error {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (v:BVSpace d)
    {K D:Set (BVSpace d)} (hK:MeasurableSet K) (hD:MeasurableSet D) (hKD:K⊆D)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hφK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hb:∀ x,0 ≤ φ x ∧ φ x ≤ 1) (hOne:∀ x∈K,φ x=1):
    |(∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)-(∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass)| ≤ 
      ‖v‖*(G.mass (D\K)).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let f:=fun x=>@inner ℝ _ _ (G.polar x) v
  have hI:Integrable f G.mass:=polar_inner_integrable G v
  rw [←integral_indicator hK,←integral_sub (polar_test_integrable G φ hφ hφK v) (hI.indicator hK),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:‖v‖*(G.mass (D\K)).toReal=∫ x,(D\K).indicator (fun _=>‖v‖) x ∂G.mass:=by
    rw [integral_indicator (hD.diff hK),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm]
  rw [H]
  apply integral_mono_ae ((polar_test_integrable G φ hφ hφK v).sub (hI.indicator hK)).norm
    ((integrable_const _).indicator (hD.diff hK))
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*f x-K.indicator f x‖ ≤ (D\K).indicator (fun _=>‖v‖) x
  by_cases hKx:x∈K
  · rw [hOne x hKx,indicator_of_mem hKx,one_mul,_root_.sub_self,norm_zero,indicator_of_notMem (show x∉D\K from fun h=>h.2 hKx)]
  · by_cases hDx:x∈D
    · rw [indicator_of_notMem hKx,indicator_of_mem (show x∈D\K from ⟨hDx,hKx⟩),sub_zero,norm_mul,Real.norm_of_nonneg (hb x).1]
      refine (mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _)).trans ?_
      rw [one_mul,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (G.polar x) v).trans_eq (by rw [hx,one_mul])
    · have hz:φ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hDx (hs h))
      simp [indicator_of_notMem hKx,indicator_of_notMem (show x∉D\K from fun h=>hDx h.1),hz]

lemma polar_integral_zero_on_compact_level {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A K:Set (BVSpace d)}
    (hA:MeasurableSet A) (ha:∀ x∈A,strongApproxValue u x 0) (hK:IsCompact K) (hKA:K⊆A) (v:BVSpace d):
    (∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass)=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:∀ ε:ℝ,0<ε→|∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 3*‖v‖*ε:=by
    intro ε hε
    obtain ⟨D,hKD,hD,hDt,hDdiff⟩:=hK.measurableSet.exists_isOpen_diff_lt (μ:=G.mass)
      (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
    obtain ⟨φ,hφ,hφK,hs,hb,hOne⟩:=compact_smooth_cutoff hK hD hKD
    have HA:=level_zero_action_bound hu G hA hD.measurableSet ha φ hφ hφK hs (fun x=>by rw [abs_of_nonneg (hb x).1];exact (hb x).2) v
    have HB:=compact_test_inner_error G v hK.measurableSet hD.measurableSet hKD φ hφ.continuous hφK hs hb hOne
    have HA':(G.mass (D\A)).toReal ≤ ε:=by
      have HH:G.mass (D\A) ≤ G.mass (D\K):=measure_mono (Set.diff_subset_diff_right hKA)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (HH.trans hDdiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have HB':(G.mass (D\K)).toReal ≤ ε:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hDdiff.le).trans_eq (ENNReal.toReal_ofReal hε.le)
    let X : ℝ := ∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass
    let Y : ℝ := ∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass
    change |Y| ≤ 3*‖v‖*ε
    change |X| ≤ 2*‖v‖*(G.mass (D\A)).toReal at HA
    change |X-Y| ≤ ‖v‖*(G.mass (D\K)).toReal at HB
    have HC : |Y| ≤ |X|+|X-Y| := by
      calc
        |Y| = |X+(Y-X)| := congrArg abs (by ring)
        _ ≤ |X|+|Y-X| := abs_add_le _ _
        _ = |X|+|X-Y| := by rw [abs_sub_comm Y X]
    nlinarith [mul_le_mul_of_nonneg_left HA' (show 0 ≤ 2*‖v‖ by positivity),
      mul_le_mul_of_nonneg_left HB' (norm_nonneg v)]
  have H0:|∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 0:=by
    have HT:Tendsto (fun n:ℕ=>3*‖v‖*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using ((tendsto_const_nhds (x:=3*‖v‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    refine ge_of_tendsto' HT ?_
    intro n
    exact H (1/((n:ℝ)+1)) (by positivity)

  exact abs_eq_zero.mp (le_antisymm H0 (abs_nonneg _))

/-- Genuine BV diffuse locality at level zero, from clipping and real
compact test approximation, with no coarea or BV structure assumption. -/
theorem actualBV_mass_zero_strongLevel {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (ha:∀ x∈A,strongApproxValue u x 0):G.mass A=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  by_contra h
  obtain ⟨K,hKA,hK,hKpos⟩:=hA.exists_lt_isCompact (zero_lt_iff.mpr h)
  have hAll(S:Set (BVSpace d)) (hS:IsCompact S):(∫ x in S,G.polar x ∂G.mass.restrict K)=0:=by
    rw [Measure.restrict_restrict hS.measurableSet]
    apply ext_inner_left ℝ
    intro v
    rw [←integral_inner ((polarGradient_integrable G).integrableOn) v,inner_zero_right]
    calc
      (∫ x in S∩K,@inner ℝ _ _ v (G.polar x) ∂G.mass) =
          ∫ x in S∩K,@inner ℝ _ _ (G.polar x) v ∂G.mass :=
        integral_congr_ae (Eventually.of_forall fun x=>(real_inner_comm v (G.polar x)).symm)
      _=0:=polar_integral_zero_on_compact_level hu G hA ha (hS.inter_right hK.isClosed) (inter_subset_right.trans hKA) v
  have H:=ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero ((polarGradient_integrable G).integrableOn (s:=K)) hAll
  letI:NeBot (ae (G.mass.restrict K)):=measure_restrict_neBot G.mass hKpos
  obtain ⟨x,hx,hxunit⟩:=(H.and (ae_restrict_of_ae G.polar_unit)).exists
  change G.polar x=0 at hx
  rw [hx,norm_zero] at hxunit
  norm_num at hxunit

end
end R136

end

/-! ## R136.SignedCcMeasure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma positive_rieszMeasure_univ_le {d:ℕ} (P:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ)
    (hP:∀ f,0≤ f→0≤ P f) {C:ℝ} (hBound:∀ f:C_c(BVSpace d,ℝ),(∀ x,0≤ f x ∧ f x≤1)→P f≤ C):
    RealRMK.rieszMeasure (PositiveLinearMap.mk₀ P hP) univ≤ ENNReal.ofReal C:=by
  let μ:=RealRMK.rieszMeasure (PositiveLinearMap.mk₀ P hP)
  change μ univ≤_
  haveI:Measure.Regular μ:=by unfold μ RealRMK.rieszMeasure;infer_instance
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le (fun K=>iSup_le (fun hKU=>iSup_le (fun hK=>?_)))
  obtain ⟨f,hf,hfc,hfs,hf01,hf1⟩:=compact_smooth_cutoff hK isOpen_univ hKU
  let g:C_c(BVSpace d,ℝ):=⟨⟨f,hf.continuous⟩,hfc⟩
  exact (RealRMK.rieszMeasure_le_of_eq_one (PositiveLinearMap.mk₀ P hP) (f:=g) (fun x=>(hf01 x).1) hK hf1).trans
    (ENNReal.ofReal_le_ofReal (hBound g hf01))

/-- A bounded signed compact-test functional is actually represented by the
difference of two finite positive regular Borel measures. -/
theorem signedCc_measure_representation {d:ℕ} (L:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ)
    {C:ℝ} (hC:0≤ C) (hL:CcSupBound L C):
    ∃ μp μm:Measure (BVSpace d),μp univ≤ ENNReal.ofReal C ∧ μm univ≤ ENNReal.ofReal (2*C) ∧
      ∀ f:C_c(BVSpace d,ℝ),L f=(∫ x,f x ∂μp)-(∫ x,f x ∂μm):=by
  let P:=CcPositivePart L hL
  let N:=P-L
  have hp:∀ f,0≤ f→0≤ P f:=CcPositivePart_pos L hL
  have hn:∀ f,0≤ f→0≤ N f:=CcNegativePart_pos L hL
  let μp:=RealRMK.rieszMeasure (PositiveLinearMap.mk₀ P hp)
  let μm:=RealRMK.rieszMeasure (PositiveLinearMap.mk₀ N hn)
  have hpb(f:C_c(BVSpace d,ℝ)) (h01:∀ x,0≤ f x ∧ f x≤1):P f≤ C:=by
    change CcPositivePart L hL f≤ C
    rw [CcPositivePart_eq_aux L hL (show 0≤ f from fun x=>(h01 x).1)]
    simpa only [mul_one] using CcPositiveAux_bound L hL (show 0≤ f from fun x=>(h01 x).1) zero_le_one (fun x=>(h01 x).2)
  have hnb(f:C_c(BVSpace d,ℝ)) (h01:∀ x,0≤ f x ∧ f x≤1):N f≤2*C:=by
    change P f-L f≤2*C
    have H:=hL f 1 zero_le_one (fun x=>by rw [abs_of_nonneg (h01 x).1];exact (h01 x).2)
    rw [mul_one] at H
    linarith [hpb f h01,neg_abs_le (L f)]
  refine ⟨μp,μm,positive_rieszMeasure_univ_le P hp hpb,positive_rieszMeasure_univ_le N hn hnb,?_⟩
  intro f
  rw [RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ P hp),RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ N hn)]
  change L f=P f-(P f-L f)
  ring

end
end R136

end

/-! ## R136.BVDensityPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def vectorDensity {d:ℕ} (μ:Measure (BVSpace d)) (F:BVSpace d→BVSpace d):Measure (BVSpace d):=
  μ.withDensity (fun x=>ENNReal.ofReal ‖F x‖)

def unitVectorOf {d:ℕ} (F:BVSpace d→BVSpace d) (x:BVSpace d):BVSpace d:=
  ‖F x‖⁻¹ • F x

lemma vectorDensity_finite {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Integrable F μ):vectorDensity μ F univ < ⊤:=by
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have H:=hF.2
  exact (hasFiniteIntegral_iff_norm F).mp H

lemma unitVectorOf_measurable {d:ℕ} {F:BVSpace d→BVSpace d} (hF:Measurable F):Measurable (unitVectorOf F):=
  hF.norm.inv.smul hF

lemma unitVectorOf_unit {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d} (hF:Measurable F):
    ∀ᵐ x ∂vectorDensity μ F,‖unitVectorOf F x‖=1:=by
  unfold vectorDensity
  rw [ae_withDensity_iff hF.norm.ennreal_ofReal]
  apply Eventually.of_forall
  intro x hx
  have hn:‖F x‖≠0:=by intro h;apply hx;simp [h]
  rw [unitVectorOf,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]

lemma norm_smul_unitVectorOf {d:ℕ} (F:BVSpace d→BVSpace d) (x:BVSpace d):
    ‖F x‖ • unitVectorOf F x=F x:=by
  by_cases hx:F x=0
  · simp [unitVectorOf,hx]
  · rw [unitVectorOf,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

lemma vectorDensity_test {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Measurable F) (φ:BVSpace d→ℝ) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (unitVectorOf F x) v ∂vectorDensity μ F) =
      ∫ x,φ x*@inner ℝ _ _ (F x) v ∂μ:=by
  unfold vectorDensity
  rw [integral_withDensity_eq_integral_toReal_smul hF.norm.ennreal_ofReal (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (ENNReal.ofReal ‖F x‖).toReal • (φ x*@inner ℝ _ _ (unitVectorOf F x) v)=φ x*@inner ℝ _ _ (F x) v
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,mul_left_comm,
    ←real_inner_smul_left,norm_smul_unitVectorOf]

/-- Convert an actual finite reference-measure vector density satisfying
the distributional test identity to the canonical unit polar certificate. -/
def densityPolar {d:ℕ} {u:BVSpace d→ℝ} (μ:Measure (BVSpace d))
    (F:BVSpace d→BVSpace d) (hF:Measurable F) (hI:Integrable F μ)
    (hIBP:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v ∂volume)=∫ x,φ x*@inner ℝ _ _ (F x) v ∂μ):
    PolarGradient univ u where
  mass:=vectorDensity μ F
  finite:=vectorDensity_finite hI
  supported:=by simp
  polar:=unitVectorOf F
  polar_measurable:=unitVectorOf_measurable hF
  polar_unit:=unitVectorOf_unit hF
  ibp:=by intro φ hφ hK hs v;rw [vectorDensity_test hF];exact hIBP φ hφ hK v

lemma vectorDensity_zero_ae {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Measurable F) {A:Set (BVSpace d)} (hA:MeasurableSet A)
    (h0:vectorDensity μ F A=0):∀ᵐ x ∂μ.restrict A,F x=0:=by
  rw [vectorDensity,withDensity_apply _ hA,lintegral_eq_zero_iff hF.norm.ennreal_ofReal] at h0
  filter_upwards [h0] with x hx
  have H:‖F x‖ ≤ 0:=ENNReal.ofReal_eq_zero.mp hx
  exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))

end
end R136

end

