module

public import R136.BVLipschitzPolar
public import R136.BVFiniteApproxReconstruct
public import R136.BVPolarLimit
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! ## R136.ActualLargeRadiusLipschitz -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ballAvg_translate {d:ℕ} [Nonempty (Fin d)] (g:BVSpace d→ℝ) (x v:BVSpace d)
    {s:ℝ} (hs:0< s):ballAvg g (x+v) s=ballAvg (fun y=>g (y+v)) x s:=by
  unfold ballAvg
  rw [volume_ball_scale (x+v) hs,volume_ball_scale x hs]
  congr 1
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball,
    ←integral_add_right_eq_self (μ:=(volume:Measure (BVSpace d))) ((ball (x+v) s).indicator g) v]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have H:y+v∈ball (x+v) s↔y∈ball x s:=by
    rw [mem_ball,mem_ball,dist_add_right]
  change (ball (x+v) s).indicator g (y+v)=(ball x s).indicator (fun q=>g (q+v)) y
  by_cases hy:y∈ball x s
  · rw [indicator_of_mem hy,indicator_of_mem (H.mpr hy)]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (H.mp h))]

lemma ballAvg_BV_translation {d:ℕ} [Nonempty (Fin d)] {g:BVSpace d→ℝ}
    (hg:Integrable g volume) (G:PolarGradient univ g) (x v:BVSpace d) {s:ℝ} (hs:0< s):
    |ballAvg g (x+v) s-ballAvg g x s|≤
      ((G.mass univ).toReal/(volume (ball x s)).toReal)*‖v‖:=by
  have hI:Integrable (fun y=>g (y+v)) volume:=hg.comp_add_right v
  rw [ballAvg_translate g x v hs]
  have h:=ballAvg_sub_abs_le hI.integrableOn hg.integrableOn (z:=x) (s:=s)
  have hErr:Integrable (fun y=>|g (y+v)-g y|) volume:=(hI.sub hg).abs
  have hT:=bv_translation_lintegral hg.locallyIntegrable G v
  have hRt:ENNReal.ofReal ‖v‖*G.mass univ≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
  rw [←ofReal_integral_eq_lintegral_ofReal hErr (Eventually.of_forall fun _=>abs_nonneg _)] at hT
  have hR:=ENNReal.toReal_mono hRt hT
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _)] at hR
  have hS: (∫ y in ball x s,|g (y+v)-g y|)≤∫ y,|g (y+v)-g y|:=
    setIntegral_le_integral hErr (Eventually.of_forall fun _=>abs_nonneg _)
  refine h.trans ((div_le_div_of_nonneg_right (hS.trans hR) ENNReal.toReal_nonneg).trans_eq ?_)
  ring

/-- The actual large-radius maximal average, with all real s≥ t and all
admissible centers, is a bounded supremum of real ball averages. -/
def largeMax {d:ℕ} (α t:ℝ) (g:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  sSup {a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤ s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}

lemma largeMax_nonempty {d:ℕ} {α t:ℝ} (hα:0≤α) (ht:0< t) (g:BVSpace d→ℝ)
    (x:BVSpace d):({a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤ s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}).Nonempty:=
  ⟨_,t,0,le_rfl,by simpa using mul_nonneg hα ht.le,rfl⟩

lemma volume_ball_radius_mono_real {d:ℕ} [Nonempty (Fin d)] (x z:BVSpace d) {t s:ℝ}
    (ht:0< t) (hs:t≤ s):(volume (ball x t)).toReal≤(volume (ball z s)).toReal:=by
  rw [volume_ball_scale x ht,volume_ball_scale z (ht.trans_le hs)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unitVolume_ne_top _))
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hs _)) _)

lemma largeMax_bdd {d:ℕ} [Nonempty (Fin d)] {t:ℝ} (ht:0< t) (α:ℝ)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (x:BVSpace d):
    BddAbove {a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤ s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}:=by
  refine ⟨(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal,?_⟩
  rintro a ⟨s,v,hs,_,rfl⟩
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have hI:(∫ y in ball (x+v) s,g y)≤∫ y,|g y|:=by
    calc
      _≤∫ y in ball (x+v) s,|g y|:=integral_mono hg.integrableOn hg.abs.integrableOn (fun _=>le_abs_self _)
      _≤_:=setIntegral_le_integral hg.abs (Eventually.of_forall fun _=>abs_nonneg _)
  unfold ballAvg
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hT (volume_ball_radius_mono_real 0 (x+v) ht hs))

lemma largeMax_ge_avg {d:ℕ} [Nonempty (Fin d)] {α t s:ℝ} (ht:0< t)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (x v:BVSpace d) (hs:t≤ s) (hv:‖v‖≤α*s):
    ballAvg g (x+v) s≤ largeMax α t g x:=
  le_csSup (largeMax_bdd ht α hg x) ⟨s,v,hs,hv,rfl⟩

lemma largeMax_nonneg {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y) (x:BVSpace d):
    0≤ largeMax α t g x:=
  (div_nonneg (integral_nonneg (fun y=>hn y)) ENNReal.toReal_nonneg).trans
    (largeMax_ge_avg ht hg x 0 le_rfl (by simpa using mul_nonneg hα ht.le))

/-- The actual H_t in the manuscript is globally Lipschitz, with exact
BV-translation-based constant |Dg|(R^d)/|B(0,t)|. -/
theorem largeMax_lipschitz {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (G:PolarGradient univ g):
    LipschitzWith ⟨(G.mass univ).toReal/(volume (ball (0:BVSpace d) t)).toReal,by positivity⟩
      (largeMax α t g):=by
  let C:ℝ:=(G.mass univ).toReal/(volume (ball (0:BVSpace d) t)).toReal
  have hC:0≤ C:=by unfold C;positivity
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have H(x y:BVSpace d):largeMax α t g x≤ largeMax α t g y+C*dist x y:=by
    unfold largeMax at ⊢
    apply csSup_le (largeMax_nonempty hα ht g x)
    rintro _ ⟨s,v,hs,hv,rfl⟩
    have hA:=ballAvg_BV_translation hg G (y+v) (x-y) (ht.trans_le hs)
    rw [show y+v+(x-y)=x+v by abel] at hA
    have hB: (G.mass univ).toReal/(volume (ball (y+v) s)).toReal≤ C:=
      div_le_div_of_nonneg_left ENNReal.toReal_nonneg hT (volume_ball_radius_mono_real 0 (y+v) ht hs)
    have hL:ballAvg g (y+v) s≤ largeMax α t g y:=largeMax_ge_avg ht hg y v hs hv
    rw [←dist_eq_norm] at hA
    have hh:=mul_le_mul_of_nonneg_right hB (dist_nonneg (x:=x) (y:=y))
    have hA':ballAvg g (x+v) s-ballAvg g (y+v) s≤ C*dist x y:=
      (le_abs_self _).trans (hA.trans hh)
    change ballAvg g (x+v) s≤ largeMax α t g y+C*dist x y
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  constructor
  · change largeMax α t g x - largeMax α t g y ≤ C*dist x y
    linarith [H x y]
  · rw [dist_comm x y]
    change largeMax α t g y - largeMax α t g x ≤ C*dist y x
    linarith [H y x]

end
end R136

end

/-! ## R136.ActualContinuousContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma posMax_ae_congr_all {d:ℕ} {f h:BVSpace d→ℝ≥0∞} (he:f=ᵐ[(volume:Measure (BVSpace d))]h) (α:ℝ):
    posMax α f=posMax α h:=by
  have HB(x:BVSpace d) (r:ℝ):posBallAvg f x r=posBallAvg h x r:=by
    unfold posBallAvg
    rw [lintegral_congr_ae (ae_restrict_of_ae he)]
  unfold posMax posApertureAvg
  simp_rw [HB]

lemma strongApproxValue_nonneg {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hn:∀y,0≤ u y) {x:BVSpace d} {L:ℝ} (hL:strongApproxValue u x L):0≤ L:=
  strongApproxValue_order (locallyIntegrable_const 0) hn (strongApproxValue_const x 0) hL

lemma strongApproxValue_continuous {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d}
    (hu:ContinuousAt u x):strongApproxValue u x (u x):=by
  unfold strongApproxValue
  rw [tendsto_order]
  refine ⟨fun a ha=>False.elim (not_lt_of_ge ((zero_le : 0≤ a)) ha),?_⟩
  intro a ha
  obtain ⟨b,hb,hba⟩:=exists_between ha
  have hfin:b≠⊤:=ne_top_of_lt hba
  have hT:0< b.toReal:=ENNReal.toReal_pos hb.ne' hfin
  have hE:∀ᶠ y in 𝓝 x,|u y-u x|< b.toReal:=by
    exact (hu.sub continuousAt_const).abs.eventually (Iio_mem_nhds (by simpa using hT))
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hE
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  apply lt_of_le_of_lt _ hba
  rw [←posAvg_const x hr.1 b]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply setLIntegral_mono' measurableSet_ball
  intro y hy
  rw [←ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (hE (ball_subset_ball hr.2.le hy)).le

lemma posMax_nonnegative_ae_finite {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y):
    ∀ᵐ y ∂volume,posMax α (fun y=>ENNReal.ofReal (g y)) y≠⊤:=by
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  apply apertureMax_ae_finite hd hα
  rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hn)]
  exact ENNReal.ofReal_ne_top

lemma indicator_posAvg_density {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) (r:ℝ):
    posBallAvg (fun y=>ENNReal.ofReal (setIndicator E y)) x r=volume (ball x r∩E)/volume (ball x r):=by
  unfold posBallAvg setIndicator
  have he:(fun y:BVSpace d=>ENNReal.ofReal (E.indicator (fun _=>(1:ℝ)) y))=E.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext y
    by_cases hy:y∈E <;> simp [hy]
  rw [he,lintegral_indicator hE,setLIntegral_one,Measure.restrict_apply hE,inter_comm]

lemma strong_superlevelOne_density {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u)
    {x:BVSpace d} {t:ℝ} (h:strongApproxValue (superlevelIndicator u t) x 1):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ t< u y}/volume (ball x r)) (𝓝[>] 0) (𝓝 1):=by
  let E:Set (BVSpace d):={y|t< u y}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hEq:superlevelIndicator u t=setIndicator E:=by
    funext y
    unfold superlevelIndicator setIndicator E
    by_cases hy:t< u y <;> simp [hy]
  have hL:strongApproxValue (setIndicator E) x 1:=by rwa [hEq] at h
  have hA:=indicator_mean_tends_one hE x hL
  have hA':=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA
  rw [ENNReal.ofReal_one] at hA'
  apply hA'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change ENNReal.ofReal (realBallMean (setIndicator E) x r)=volume (ball x r∩E)/volume (ball x r)
  rw [←posBallAvg_real_local (setIndicator_localIntegrable hE) (fun y=>(setIndicator_bounds E y).1) x hr,
    indicator_posAvg_density hE x r]

lemma strong_superlevelZero_density {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u)
    {x:BVSpace d} {t:ℝ} (h:strongApproxValue (superlevelIndicator u t) x 0):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ t< u y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  let E:Set (BVSpace d):={y|t< u y}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hEq:superlevelIndicator u t=setIndicator E:=by
    funext y
    unfold superlevelIndicator setIndicator E
    by_cases hy:t< u y <;> simp [hy]
  rw [hEq] at h
  unfold strongApproxValue at h
  simp_rw [sub_zero,abs_of_nonneg (setIndicator_bounds E _).1,indicator_posAvg_density hE] at h
  exact h

end
end R136

end

/-! ## R136.ActualStrictRadius -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma largeMax_le_posMax {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    (x:BVSpace d) (hU:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    largeMax α t g x≤(posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal:=by
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα ht g x)
  rintro _ ⟨s,v,hs,hv,rfl⟩
  have H:=posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) (ht.trans_le hs)
    (show dist (x+v) x≤α*s by simpa [dist_eq_norm] using hv)
  rw [posBallAvg_real hg hn (x+v) (ht.trans_le hs)] at H
  have hn':0≤ ballAvg g (x+v) s:=div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal hn'] using ENNReal.toReal_mono hU H

lemma strong_const_stepError {d:ℕ} {g:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (hL:strongApproxValue g x L) (e:BVSpace d):
    Tendsto (fun r:ℝ=>posBallAvg (stepError g L L x e) x r) (𝓝[>] 0) (𝓝 0):=by
  unfold stepError
  unfold strongApproxValue at hL
  simpa only [ite_self] using hL

lemma strong_input_max_finite {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L):
    posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤ ∧
      ENNReal.ofReal L≤ posMax α (fun y=>ENNReal.ofReal (g y)) x:=by
  let e:=EuclideanSpace.single (Classical.choice (inferInstance:Nonempty (Fin d))) (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hL
  refine ⟨step_model_finite_value hα hL0 le_rfl hm hg hn x e (strong_const_stepError hL e),?_⟩
  simpa only [tsub_self,zero_mul,add_zero] using
    step_model_contact_lower hα hL0 le_rfl hm hn x e he (strong_const_stepError hL e)

lemma small_radius_uniform_from_strong {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L) {η:ℝ≥0∞} (hη:0<η):
    ∃t:ℝ,0< t ∧ ∀ r : ℝ, 0 < r → r < t → ∀ z : BVSpace d, dist z x ≤ α*r →
      posBallAvg (fun y=>ENNReal.ofReal (g y)) z r≤ ENNReal.ofReal L+η:=by
  let E:=fun y=>ENNReal.ofReal |g y-L|
  let K:=ENNReal.ofReal ((1+α)^d)
  have hT:Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      (stepError_scaling_tends hL (by positivity:0<1+α))
  obtain ⟨t,ht,hB⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually (Iio_mem_nhds hη))
  refine ⟨t,ht,?_⟩
  intro r hr hrt z hz
  have hErr:=posBallAvg_shifted_error hα E x z hr hz
  have hErr':posBallAvg E z r≤η:=hErr.trans (hB ⟨hr,hrt⟩).le
  calc
    _≤ posBallAvg (fun y=>ENNReal.ofReal L+E y) z r:=by
      apply posBallAvg_mono
      intro y
      change ENNReal.ofReal (g y) ≤ ENNReal.ofReal L + ENNReal.ofReal |g y-L|
      rw [←ENNReal.ofReal_add (strongApproxValue_nonneg hg.locallyIntegrable hn hL) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (g y-L)])
    _=ENNReal.ofReal L+posBallAvg E z r:=by rw [posAvg_add aemeasurable_const,posAvg_const z hr]
    _≤_:=add_le_add_right hErr' _

/-- At an actual strong continuity point with strict maximal detachment, all
small radii can be discarded. There is a dyadic cutoff with exact equality
to the genuine large-radius maximal function. -/
theorem strict_contact_large_radius {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L)
    (hStrict:ENNReal.ofReal L< posMax α (fun y=>ENNReal.ofReal (g y)) x):
    ∃ k:ℕ,(posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal=largeMax α (dyadicRadius k) g x:=by
  let U:=posMax α (fun y=>ENNReal.ofReal (g y)) x
  have hFin:U≠⊤:=(strong_input_max_finite hα hm hg hn hL).1
  have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hL
  let η:ℝ≥0∞:=ENNReal.ofReal ((U.toReal-L)/2)
  have hLT:L< U.toReal:=by
    have h:=ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hFin |>.mpr hStrict
    simpa only [ENNReal.toReal_ofReal hL0] using h
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by linarith)
  have hgap:ENNReal.ofReal L+η< U:=by
    change ENNReal.ofReal L+ENNReal.ofReal ((U.toReal-L)/2)< U
    rw [←ENNReal.ofReal_add hL0 (by linarith:0≤(U.toReal-L)/2)]
    conv_rhs => rw [←ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_lt_ofReal_iff (by have := ENNReal.toReal_nonneg (a:=U);linarith) |>.mpr (by linarith)
  obtain ⟨t,ht,hsmall⟩:=small_radius_uniform_from_strong hα hm hg hn hL hη
  obtain ⟨k,hk⟩:=(dyadicRadius_tends.eventually (Iio_mem_nhds ht)).exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  refine ⟨k,le_antisymm ?_ (largeMax_le_posMax hs hα hg hn x hFin)⟩
  have H : U ≤ max (ENNReal.ofReal L+η) (ENNReal.ofReal (largeMax α s g x)):=by
    unfold U posMax posApertureAvg
    apply iSup_le;intro r;apply iSup_le;intro z
    split_ifs with hz
    · by_cases hh:r< s
      · exact (hsmall r hz.1 (hh.trans hk) z hz.2).trans (le_max_left _ _)
      · have hzr:‖z-x‖≤α*r:=by simpa [dist_eq_norm] using hz.2
        have HA:=largeMax_ge_avg hs hg x (z-x) (le_of_not_gt hh) hzr
        rw [show x+(z-x)=z by abel] at HA
        rw [posBallAvg_real hg hn z hz.1]
        exact (ENNReal.ofReal_le_ofReal HA).trans (le_max_right _ _)
    · exact bot_le
  have HB:U≤ ENNReal.ofReal (largeMax α s g x):=(le_max_iff.mp H).resolve_left (not_le_of_gt hgap)
  simpa only [ENNReal.toReal_ofReal (largeMax_nonneg hs hα hg hn x)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top HB

end
end R136

end

/-! ## R136.ActualOutputContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def actualMaxReal {d:ℕ} (α:ℝ) (g:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  (posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal

lemma actualMaxReal_measurable {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:BVSpace d→ℝ):
    Measurable (actualMaxReal α g):=(posMax_measurable hα _).ennreal_toReal

/-- The true maximal function's precise value agrees with its pointwise
value at simultaneous strong continuity points of input and output.
This uses the actual density trace estimate for a constant input model. -/
theorem strong_input_output_contact_value {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0<α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤ g y)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    {x:BVSpace d} {L V:ℝ} (hL:strongApproxValue g x L)
    (hV:strongApproxValue (actualMaxReal α g) x V):V=actualMaxReal α g x:=by
  classical
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  have hFin:M x≠⊤:=(strong_input_max_finite hα.le hm hg hn hL).1
  have hML:ENNReal.ofReal L≤ M x:=(strong_input_max_finite hα.le hm hg hn hL).2
  have hV0:0≤ V:=strongApproxValue_nonneg hUloc (fun _=>ENNReal.toReal_nonneg) hV
  have hM0:0≤(M x).toReal:=ENNReal.toReal_nonneg
  have hUm:Measurable U:=actualMaxReal_measurable hα.le _
  have hd:0< d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  change V=(M x).toReal
  apply le_antisymm
  · by_contra! h
    let t:ℝ:=(V+(M x).toReal)/2
    have ht0:0< t:=by unfold t;linarith
    have htV:t< V:=by unfold t;linarith
    have hMt:(M x).toReal< t:=by unfold t;linarith
    let η:ℝ≥0∞:=ENNReal.ofReal ((t-(M x).toReal)/2)
    have hη:0<η:=ENNReal.ofReal_pos.mpr (by linarith)
    have hηt:M x+η< ENNReal.ofReal t:=by
      unfold η
      conv_lhs => arg 1; rw [←ENNReal.ofReal_toReal hFin]
      rw [←ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
      exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by linarith)
    let e:=EuclideanSpace.single (Classical.choice (inferInstance:Nonempty (Fin d))) (1:ℝ)
    have he:‖e‖=1:=by simp [e]
    have H:=step_upper_trace_density hd hα (strongApproxValue_nonneg hg.locallyIntegrable hn hL)
      le_rfl hm hg hn x e he (strong_const_stepError hL e) hη ENNReal.ofReal_ne_top
    have hB:∀ y,upperTraceBound (M x) (ENNReal.ofReal L) x e y=M x:=by
      intro y
      unfold upperTraceBound
      split_ifs <;> simp [max_eq_left hML]
    change Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ upperTraceBound (M x) (ENNReal.ofReal L) x e y+η< M y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) at H
    simp_rw [hB] at H
    have hOne:=strong_superlevelOne_density hUm (strongApprox_superlevel_one hUloc hV htV)
    have hLe:∀ r : ℝ, volume {y:BVSpace d|y∈ball x r ∧ t< U y}/volume (ball x r)≤
      volume {y:BVSpace d|y∈ball x r ∧ M x+η< M y}/volume (ball x r):=by
      intro r
      apply ENNReal.div_le_div_right
      apply measure_mono
      intro y hy
      refine ⟨hy.1,?_⟩
      exact hηt.trans (((ENNReal.ofReal_lt_ofReal_iff (show 0< U y from ht0.trans hy.2)).mpr hy.2).trans_le ENNReal.ofReal_toReal_le)
    have HH: (1:ℝ≥0∞)≤0:=le_of_tendsto_of_tendsto hOne H (Eventually.of_forall hLe)
    norm_num at HH
  · by_contra! h
    let t:ℝ:=(V+(M x).toReal)/2
    have ht0:0< t:=by unfold t;linarith
    have hVt:V< t:=by unfold t;linarith
    have htM:t<(M x).toReal:=by unfold t;linarith
    have htM':ENNReal.ofReal t< M x:=by
      rw [←ENNReal.ofReal_toReal hFin]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htM)).mpr htM
    have hnbr:=posMax_lowerSemicontinuous hα.le (fun y=>ENNReal.ofReal (g y)) x (ENNReal.ofReal t) htM'
    obtain ⟨ε,hε,hN⟩:=Metric.mem_nhds_iff.mp hnbr
    have hZero:=strong_superlevelZero_density hUm (strongApprox_superlevel_zero hUloc hV hVt)
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),volume {y:BVSpace d|y∈ball x r ∧ t< U y}/volume (ball x r)=1:=by
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      have hAe:=posMax_nonnegative_ae_finite hα.le hg hn
      have hsub:ball x r≤ᵐ[(volume:Measure (BVSpace d))] {y:BVSpace d|y∈ball x r ∧ t< U y}:=by
        filter_upwards [hAe] with y hy hyB
        refine ⟨hyB,?_⟩
        have HY:ENNReal.ofReal t< M y:=hN (ball_subset_ball hr.2.le hyB)
        have HT:(ENNReal.ofReal t).toReal<(M y).toReal:= (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hy).mpr HY
        change t < (M y).toReal
        simpa only [ENNReal.toReal_ofReal ht0.le] using HT
      have hVol:volume {y:BVSpace d|y∈ball x r ∧ t< U y}=volume (ball x r):=
        le_antisymm (measure_mono (fun _ hy=>hy.1)) (measure_mono_ae hsub)
      rw [hVol,ENNReal.div_self (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne]
    have HH:=tendsto_nhds_unique hZero (tendsto_const_nhds.congr' (hEq.mono fun _ h=>h.symm))
    norm_num at HH

end
end R136

end

/-! ## R136.BVLipschitzCutoff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma lipschitz_product_bounded {d:ℕ} {f g:BVSpace d→ℝ} {C D:ℝ≥0}
    (hf:LipschitzWith C f) (hg:LipschitzWith D g)
    {A B:ℝ} (hA:0≤ A) (hB:0≤ B) (hfB:∀x,|f x|≤ A) (hgB:∀x,|g x|≤ B):
    LipschitzWith ⟨A*D+B*C,by positivity⟩ (fun x=>f x*g x):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (f x*g x) (f y*g y)≤(A*(D:ℝ)+B*(C:ℝ))*dist x y
  rw [Real.dist_eq]
  have hF:=hf.dist_le_mul x y
  have hG:=hg.dist_le_mul x y
  rw [Real.dist_eq] at hF hG
  calc
    _=|f x*(g x-g y)+(f x-f y)*g y|:=congrArg abs (by ring)
    _≤|f x*(g x-g y)|+|(f x-f y)*g y|:=abs_add_le _ _
    _≤ A*((D:ℝ)*dist x y)+((C:ℝ)*dist x y)*B:=by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hfB x) hG (abs_nonneg _) hA)
        (mul_le_mul hF (hgB y) (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg C) dist_nonneg))
    _=_:=by ring

lemma largeMax_uniform_bound {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0< t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y):
    ∀ x,|largeMax α t g x|≤(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal:=by
  intro x
  rw [abs_of_nonneg (largeMax_nonneg ht hα hg hn x)]
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα ht g x)
  rintro _ ⟨s,v,hs,hv,rfl⟩
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have hI:(∫ y in ball (x+v) s,g y)≤∫ y,|g y|:=by
    calc
      _≤∫ y in ball (x+v) s,|g y|:=integral_mono hg.integrableOn hg.abs.integrableOn (fun _=>le_abs_self _)
      _≤_:=setIntegral_le_integral hg.abs (Eventually.of_forall fun _=>abs_nonneg _)
  unfold ballAvg
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hT (volume_ball_radius_mono_real 0 (x+v) ht hs))

/-- Cut a bounded global Lipschitz large-radius maximal function off without
changing it on any prescribed compact ball. Actual resulting variation is
Lebesgue a.c., by Rademacher and the genuine derivative representation. -/
theorem largeMax_local_AC_comparator {d:ℕ} [Nonempty (Fin d)] {α t:ℝ}
    (ht:0< t) (hα:0≤α) {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (G:PolarGradient univ g) (k:ℕ):
    ∃ w:BVSpace d→ℝ,∃ H:PolarGradient univ w,
      Integrable w volume ∧ H.mass≪volume ∧
      ∀ x∈ball (0:BVSpace d) ((k:ℝ)+1),strongApproxValue w x (largeMax α t g x):=by
  obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
    (isCompact_closedBall (0:BVSpace d) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
  let f:=largeMax α t g
  have hf:=largeMax_lipschitz ht hα hg G
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  let B:ℝ:=(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal
  have hB:0≤ B:=div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg
  let w:=fun x=>φ x*f x
  have hW:=lipschitz_product_bounded hC hf zero_le_one hB
    (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2)
    (largeMax_uniform_bound ht hα hg hn)
  have hWK:HasCompactSupport w:=hK.mul_right
  have hWI:Integrable w volume:=hW.continuous.integrable_of_hasCompactSupport hWK
  refine ⟨w,compactLipschitzPolar hW hWK,hWI,compactLipschitzPolar_ac hW hWK,?_⟩
  intro x hx
  have hEq:w x=f x:=by unfold w;rw [hOne x (ball_subset_closedBall hx),one_mul]
  change strongApproxValue w x (f x)
  rw [←hEq]
  exact strongApproxValue_continuous hW.continuous.continuousAt

end
end R136

end
/-! ## R136.ActualNoCantorOutput -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma singular_submeasure_zero_on_equal_ac {d:ℕ} {ν μ ζ:Measure (BVSpace d)}
    (hν:ν≤μ) (hSing:ν⟂ₘ volume) (hζ:ζ≪volume) {A:Set (BVSpace d)} (hA:MeasurableSet A)
    (hEq:μ.restrict A=ζ.restrict A):ν A=0:=by
  obtain ⟨N,hN,hνN,hVol⟩:=hSing
  have hνR:ν.restrict Nᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hνN)
  apply le_antisymm ?_ (zero_le)
  calc
    ν A=(ν.restrict Nᶜ) A:=by rw [hνR]
    _=ν (A∩Nᶜ):=Measure.restrict_apply hA
    _≤μ (A∩Nᶜ):=hν _
    _=(μ.restrict A) Nᶜ:=by rw [Measure.restrict_apply hN.compl,inter_comm]
    _=(ζ.restrict A) Nᶜ:=by rw [hEq]
    _≤ζ Nᶜ:=Measure.restrict_le_self _
    _=0:=hζ hVol

/-- The true maximal-output Cantor variation vanishes once the output has
an actual finite gradient and is locally integrable. This proves the
Cantor-elimination argument of Theorem 1.2 from the actual contact theorem,
the actual constant-step trace inequality, and the actual large-radius
Lipschitz bound. The global output-BV existence theorem itself is a separate
preprint (2612.07139). -/
theorem actual_maximal_no_Cantor_of_actualBV {n:ℕ} {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (G:PolarGradient univ g)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    haveI:IsFiniteMeasure K.mass:=⟨K.finite⟩
    actualCantorMass K.mass n=0:=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let U:=actualMaxReal α g
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let ν:=actualCantorMass K.mass n
  have hν:ν≤ K.mass:=actualCantorMass_le _ _
  have hνH:=actualCantorMass_null K.mass n
  have hνS:=actualCantorMass_singular K.mass n
  let S:=strongContinuityLocus g∩strongContinuityLocus U
  have hS:MeasurableSet S:=(strongContinuityLocus_measurable hg).inter (strongContinuityLocus_local_measurable hUloc)
  have hνSfull:∀ᵐ x ∂ν,x∈S:=by
    filter_upwards [actualBV_diffuse_strongApprox_ae hg G ν hνH,
      actualBV_diffuse_local_strongApprox_ae hUloc K ν hνH] with x hx hy
    exact ⟨hx,hy⟩
  have hStrong (x:BVSpace (n+1)) (hx:x∈S):
      strongApproxValue g x (actualPreciseRep g x) ∧ strongApproxValue U x (U x) ∧ M x≠⊤ ∧
      actualPreciseRep g x≤ U x:=by
    have hL:=hx.1
    rw [strongContinuityLocus_canonical hg] at hL
    obtain ⟨V,hV⟩:=hx.2
    have hVal:=strong_input_output_contact_value hα hm hg hn hUloc hL hV
    have hFin: M x≠⊤:=(strong_input_max_finite hα.le hm hg hn hL).1
    have hVu:strongApproxValue U x (U x):=by
      rw [hVal] at hV
      exact hV
    refine ⟨hL,hVu,hFin,?_⟩
    have H:=ENNReal.toReal_mono hFin (strong_input_max_finite hα.le hm hg hn hL).2
    change actualPreciseRep g x ≤ (M x).toReal
    simpa only [ENNReal.toReal_ofReal (strongApproxValue_nonneg hg.locallyIntegrable hn hL)] using H
  let A:=S∩{x|U x=actualPreciseRep g x}
  have hA:MeasurableSet A:=hS.inter (measurableSet_eq_fun (actualMaxReal_measurable hα.le g) (actualPreciseRep_measurable hg))
  have hGA:G.mass A=0:=by
    have H:=actual_strongContinuity_strict_contact α hα hg hn G
    rw [ae_restrict_iff' (strongContinuityLocus_measurable hg)] at H
    have hAe:∀ᵐ x ∂G.mass,x∉A:=by
      filter_upwards [H] with x hx hxA
      have hs:=hStrong x hxA.1
      have hE:ENNReal.ofReal (actualPreciseRep g x)=M x:=by
        rw [←hxA.2]
        exact ENNReal.ofReal_toReal hs.2.2.1
      have hlt:=hx hxA.1.1
      rw [hE] at hlt
      exact lt_irrefl _ hlt
    rw [ae_iff] at hAe
    simpa using hAe
  have hKA:K.mass A=0:=by
    have H:=actualBV_mass_eq_on_strongContact hg.locallyIntegrable hUloc G K hA
      (fun x hx=>by
        have hs:=hStrong x hx.1
        exact ⟨actualPreciseRep g x,hs.1,hx.2 ▸ hs.2.1⟩)
    have H' := congrArg (fun μ:Measure (BVSpace (n+1))=>μ univ) H
    simpa [hGA] using H'.symm
  have hνA:ν A=0:=le_antisymm ((hν A).trans_eq hKA) (zero_le)
  let B(k:ℕ):Set (BVSpace (n+1)):=S∩{x|U x=largeMax α (dyadicRadius k) g x}
  have hB(k:ℕ):MeasurableSet (B k):=hS.inter (measurableSet_eq_fun (actualMaxReal_measurable hα.le g)
    (largeMax_lipschitz (dyadicRadius_pos k) hα.le hg G).continuous.measurable)
  have hνB(k:ℕ):ν (B k)=0:=by
    have hPart(j:ℕ):ν (B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1))=0:=by
      let C:=B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1)
      have hC:MeasurableSet C:=(hB k).inter measurableSet_ball
      obtain ⟨w,H,hw,hH,hApprox⟩:=largeMax_local_AC_comparator (dyadicRadius_pos k) hα.le hg hn G j
      have hEq:=actualBV_mass_eq_on_strongContact hUloc hw.locallyIntegrable K H hC
        (fun x hx=>by
          have hs:=hStrong x hx.1.1
          refine ⟨U x,hs.2.1,?_⟩
          rw [hx.1.2]
          exact hApprox x hx.2)
      exact singular_submeasure_zero_on_equal_ac hν hνS hH hC hEq
    have hCover:B k⊆⋃j:ℕ,B k∩ball (0:BVSpace (n+1)) ((j:ℝ)+1):=by
      intro x hx
      obtain ⟨j,hj⟩:=exists_nat_gt ‖x‖
      refine mem_iUnion.mpr ⟨j,hx,?_⟩
      simp only [mem_ball,dist_zero_right]
      linarith
    exact le_antisymm ((measure_mono hCover).trans (measure_iUnion_null hPart).le) (zero_le)
  have hCover:S⊆A∪⋃k,B k:=by
    intro x hx
    have hs:=hStrong x hx
    by_cases h:U x=actualPreciseRep g x
    · exact Or.inl ⟨hx,h⟩
    · have hLt:actualPreciseRep g x< U x:=lt_of_le_of_ne hs.2.2.2 (Ne.symm h)
      have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hs.1
      have hStrict:ENNReal.ofReal (actualPreciseRep g x)< M x:=by
        rw [←ENNReal.ofReal_toReal hs.2.2.1]
        exact (ENNReal.ofReal_lt_ofReal_iff (hL0.trans_lt hLt)).mpr hLt
      obtain ⟨k,hk⟩:=strict_contact_large_radius hα.le hm hg hn hs.1 hStrict
      exact Or.inr (mem_iUnion.mpr ⟨k,hx,hk⟩)
  have hSzero:ν S=0:=le_antisymm ((measure_mono hCover).trans (measure_union_null hνA (measure_iUnion_null hνB)).le) (zero_le)
  have hR:ν.restrict S=ν:=Measure.restrict_eq_self_of_ae_mem hνSfull
  have hνzero:ν=0:=hR.symm.trans (Measure.restrict_eq_zero.mpr hSzero)
  exact hνzero

/-- Invariance by equality a.e. removes the measurable-representative
restriction in the no-Cantor theorem. -/
theorem actual_maximal_no_Cantor {n:ℕ} {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ} (hg:Integrable g volume) (hn:∀y,0≤ g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    haveI:IsFiniteMeasure K.mass:=⟨K.finite⟩
    actualCantorMass K.mass n=0:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hn y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  have H:=actual_maximal_no_Cantor_of_actualBV hα hm' hi' (fun _=>abs_nonneg _) (polarGradient_ae_congr G he)
    (hU ▸ hUloc) (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))
  exact H

end
end R136

end

/-! ## R136.BVUpperDensityReverse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- On any positive upper density stratum, a null set of the actual finite
measure is Hausdorff-null. Localized outer regularity and the already proved
vanishing-density Vitali budget give the reverse absolute continuity, not
just a global density estimate. -/
theorem hausdorff_null_of_measure_null_on_density {d:ℕ} (μ:Measure (X d))
    [IsFiniteMeasure μ] {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤) (n:ℕ)
    {S:Set (X d)} (hS:S⊆codimUpperDensitySet μ c n) (hN:μ S=0):μH[(n:ℝ)] S=0:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hr(k:ℕ):0< r k:=by unfold r;positivity
  have H(k:ℕ):∃ O:Set (X d),S⊆O ∧ IsOpen O ∧ μ O< ENNReal.ofReal (r k):=by
    obtain ⟨O,hSO,hO,hμO⟩:=S.exists_isOpen_lt_of_lt (μ:=μ) (ENNReal.ofReal (r k))
      (show μ S< ENNReal.ofReal (r k) by rw [hN];exact ENNReal.ofReal_pos.mpr (hr k))
    exact ⟨O,hSO,hO,hμO⟩
  choose O hSO hO hμO using H
  let μ'(k:ℕ):Measure (X d):=μ.restrict (O k)
  have hM:Tendsto (fun k=>(μ' k) univ) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun k=>ENNReal.ofReal (r k)) ?_ (fun _=>zero_le) 
      (fun k=>by unfold μ';rw [Measure.restrict_apply_univ];exact (hμO k).le)
    simpa [r,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  apply hausdorff_null_of_vanishing_density_budget μ' hM r hr tendsto_one_div_add_atTop_nhds_zero_nat S hc hct n
  intro k x hx
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.mp ((hO k).mem_nhds (hSO k hx))
  obtain ⟨s,hs,hsR,hsD⟩:=hS hx (min ε (r k)) (lt_min hε (hr k))
  refine ⟨s,hs,hsR.trans (min_le_right _ _),?_⟩
  unfold μ'
  rw [Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr ((ball_subset_ball (hsR.trans (min_le_left _ _))).trans hB)]
  exact hsD

end
end R136

end

/-! ## R136.ActualBoxBV -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def bvBox {d:ℕ} (a b:Fin d→ℝ):Set (BVSpace d):=
  {x|∀ i:Fin d,a i< x i ∧ x i< b i}

def boxIndicator {d:ℕ} (a b:Fin d→ℝ):BVSpace d→ℝ:=
  (bvBox a b).indicator (fun _=>1)

lemma bvBox_measurable {d:ℕ} (a b:Fin d→ℝ):MeasurableSet (bvBox a b):=by
  let e:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have hEq:bvBox a b=e ⁻¹' (Set.pi univ (fun i=>Ioo (a i) (b i))):=by
    ext x
    change (∀i,a i< x i ∧ x i< b i) ↔ ∀i∈(univ:Set (Fin d)),a i< x i ∧ x i< b i
    simp
  rw [hEq]
  exact e.measurable (MeasurableSet.univ_pi fun _=>measurableSet_Ioo)

lemma bvBox_volume {d:ℕ} (a b:Fin d→ℝ):
    volume (bvBox a b)=∏ i:Fin d,ENNReal.ofReal (b i-a i):=by
  classical
  let e:=(MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm
  have hEq:bvBox a b=e ⁻¹' (Set.pi univ (fun i=>Ioo (a i) (b i))):=by
    ext x
    change (∀i,a i< x i ∧ x i< b i) ↔ ∀i∈(univ:Set (Fin d)),a i< x i ∧ x i< b i
    simp
  rw [hEq,(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
     (MeasurableSet.univ_pi (fun i=>measurableSet_Ioo)).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]
  
lemma boxIndicator_measurable {d:ℕ} (a b:Fin d→ℝ):Measurable (boxIndicator a b):=
  measurable_const.indicator (bvBox_measurable a b)

lemma boxIndicator_integrable {d:ℕ} (a b:Fin d→ℝ):Integrable (boxIndicator a b) volume:=by
  have hV:volume (bvBox a b)<⊤:=by
    rw [bvBox_volume]
    exact ENNReal.prod_lt_top (fun i _=>ENNReal.ofReal_lt_top)
  exact (integrable_indicator_iff (bvBox_measurable a b)).mpr
    (integrableOn_const (hC:=by simp) (hs:=hV.ne))

lemma bvBox_nonneg {d:ℕ} (a b:Fin d→ℝ) (x:BVSpace d):0≤ boxIndicator a b x:=by
  unfold boxIndicator
  by_cases hx:x∈bvBox a b <;> simp [hx]

lemma boxIndicator_le_one {d:ℕ} (a b:Fin d→ℝ) (x:BVSpace d):boxIndicator a b x≤1:=by
  unfold boxIndicator
  by_cases hx:x∈bvBox a b <;> simp [hx]

def transverseBox {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):Set (Fin n→ℝ):=
  Set.pi univ (fun j=>Ioo (a (i.succAbove j)) (b (i.succAbove j)))

lemma transverseBox_measurable {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):
    MeasurableSet (transverseBox i a b):=
  MeasurableSet.univ_pi (fun _=>measurableSet_Ioo)

lemma transverseBox_finite {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ):
    volume (transverseBox i a b)<⊤:=by
  unfold transverseBox
  rw [MeasureTheory.volume_pi_pi]
  exact ENNReal.prod_lt_top (fun _ _=>by rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top)

lemma box_slice {n:ℕ} (i:Fin (n+1)) (a b:Fin (n+1)→ℝ) (z:Fin n→ℝ) (t:ℝ):
    boxIndicator a b (coordinateLine i z t)=
      (transverseBox i a b).indicator (fun _=>(1:ℝ)) z*(Ioo (a i) (b i)).indicator (fun _=>(1:ℝ)) t:=by
  have H:coordinateLine i z t∈bvBox a b↔z∈transverseBox i a b ∧ t∈Ioo (a i) (b i):=by
    constructor
    · intro hx
      refine ⟨?_,?_⟩
      · intro j _
        change a (i.succAbove j)< z j ∧ z j< b (i.succAbove j)
        rw [←coordinateLine_other i z t j]
        exact hx _
      · change a i< t ∧ t< b i
        rw [←coordinateLine_same i z t]
        exact hx i
    · rintro ⟨hz,ht⟩ j
      refine Fin.succAboveCases i ?_ (fun k=>?_) j
      · simpa only [coordinateLine_same,mem_Ioo] using ht
      · simpa only [coordinateLine_other,mem_Ioo] using hz k (mem_univ k)
  unfold boxIndicator
  by_cases hz:z∈transverseBox i a b <;> by_cases ht:t∈Ioo (a i) (b i) <;> simp [H,hz,ht]

/-- Directional test action of a genuine axis-parallel box is bounded by
twice the transverse Euclidean volume times the test sup norm; exact line
FTC and Fubini, including the open interval boundary. -/
lemma box_action_bound {n:ℕ} {a b:Fin (n+1)→ℝ} (hab:∀i,a i≤ b i)
    (i:Fin (n+1)) (φ:BVTestSpace (n+1)) {B:ℝ} (hB:0≤ B) (hBd:∀x,|φ.1 x|≤ B):
    |∫ x,boxIndicator a b x*fderiv ℝ φ.1 x (EuclideanSpace.single i 1)|≤
      (2*(volume (transverseBox i a b)).toReal)*B:=by
  let v:=EuclideanSpace.single i (1:ℝ)
  let F:=fun x:BVSpace (n+1)=>boxIndicator a b x*fderiv ℝ φ.1 x v
  have hI:Integrable F volume:=local_test_product_integrable (boxIndicator_integrable a b).locallyIntegrable
    φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v
  have hMP:MeasurePreserving (coordSplit i).symm:= (coordSplit_preserving i).symm _
  have hInt:Integrable (fun p:ℝ×(Fin n→ℝ)=>F ((coordSplit i).symm p)) (volume:Measure (ℝ×(Fin n→ℝ))):=
    (hMP.integrable_comp_emb (coordSplit i).symm.measurableEmbedding).mpr hI
  have hInt':Integrable (fun p:ℝ×(Fin n→ℝ)=>F ((coordSplit i).symm p))
      ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))):=hInt
  have hEq:∫ x,F x=∫ z:Fin n→ℝ,∫ t:ℝ,F (coordinateLine i z t):=by
    rw [←hMP.integral_comp' F]
    change (∫ p:ℝ×(Fin n→ℝ),F ((coordSplit i).symm p) ∂((volume:Measure ℝ).prod volume))=_
    rw [integral_prod_symm _ hInt']
    rfl
  have lineEq(z:Fin n→ℝ):(∫ t:ℝ,F (coordinateLine i z t))=
      (transverseBox i a b).indicator (fun _=>(1:ℝ)) z*
      (φ.1 (coordinateLine i z (b i))-φ.1 (coordinateLine i z (a i))):=by
    unfold F
    simp_rw [box_slice,mul_assoc]
    rw [integral_const_mul]
    congr 1
    rw [←coordinateLine_test_FTC i z (φ.2.1.of_le (by norm_num)) (hab i),←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht:t∈Ioo (a i) (b i) <;> simp [ht,v]
  change |∫ x,F x|≤_
  rw [hEq]
  simp_rw [lineEq]
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hC:Integrable ((transverseBox i a b).indicator (fun _=>(2*B))) volume:=
    (integrable_indicator_iff (transverseBox_measurable i a b)).mpr
      (integrableOn_const (hC:=by finiteness) (hs:=(transverseBox_finite i a b).ne))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) hC
    (Eventually.of_forall fun z=>?_)).trans_eq ?_
  · change ‖(transverseBox i a b).indicator (fun _=>(1:ℝ)) z*(φ.1 (coordinateLine i z (b i))-φ.1 (coordinateLine i z (a i)))‖≤(transverseBox i a b).indicator (fun _=>2*B) z
    by_cases hz:z∈transverseBox i a b
    · rw [indicator_of_mem hz,indicator_of_mem hz,one_mul,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hBd (coordinateLine i z (b i)),hBd (coordinateLine i z (a i))])
    · simp [hz]
  · rw [integral_indicator (transverseBox_measurable i a b),integral_const,smul_eq_mul,Measure.real_def,
      Measure.restrict_apply_univ]
    ring

/-- Genuine BV certificate for every bounded axis-parallel open box. -/
theorem actual_box_BV {n:ℕ} (a b:Fin (n+1)→ℝ) (hab:∀i,a i≤ b i):
    ActualBV (boxIndicator a b):=by
  have hI:=boxIndicator_integrable a b
  refine ⟨hI,?_⟩
  obtain ⟨G,_⟩:=actualGradient_of_sup_actions (boxIndicator a b) hI.locallyIntegrable
    (fun i=>2*(volume (transverseBox i a b)).toReal) (fun _=>by positivity)
    (fun i φ B hB hb=>by
      change ‖-(∫ x,boxIndicator a b x*fderiv ℝ φ.1 x (EuclideanSpace.single i 1))‖≤_
      rw [norm_neg,Real.norm_eq_abs]
      exact box_action_bound hab i φ hB hb)
  exact ⟨G⟩

end
end R136

end

/-! ## R136.ActualBVSobolev -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def bvSobolevExponent (d:ℕ):ℝ:=Real.conjExponent (d:ℝ)

lemma bvSobolevExponent_pos {d:ℕ} (hd:2≤ d):0< bvSobolevExponent d:=by
  have h:Real.HolderConjugate (d:ℝ) (bvSobolevExponent d):=
    .conjExponent (by exact_mod_cast (show 1< d by omega))
  exact h.symm.pos

lemma bvSobolevExponent_eq {d:ℕ} (hd:2≤ d):bvSobolevExponent d=(d:ℝ)/(d-1):=by
  exact (Real.HolderConjugate.conjExponent (show 1<(d:ℝ) by exact_mod_cast (show 1< d by omega))).conjugate_eq

def bvSobolevConstant (d:ℕ):ℝ≥0∞:=
  max 1 (lintegralPowLePowLIntegralFDerivConst (volume:Measure (BVSpace d)) (bvSobolevExponent d))

lemma bvSobolevConstant_pos (d:ℕ):0< bvSobolevConstant d:=
  zero_lt_one.trans_le (le_max_left _ _)
lemma bvSobolevConstant_finite (d:ℕ):bvSobolevConstant d≠⊤:=by
  unfold bvSobolevConstant
  exact max_ne_top ENNReal.one_ne_top ENNReal.coe_ne_top

/-- Actual BV Sobolev inequality for a compactly supported locally
integrable datum with a genuine finite polar gradient. It follows by
kernel-verified smooth Gagliardo-Nirenberg, BV mollification, and Fatou. -/
theorem actualBV_compact_sobolev {d:ℕ} (hd:2≤ d)
    {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hK:HasCompactSupport u)
    (G:PolarGradient univ u):
    (∫⁻ x,ENNReal.ofReal |u x| ^ bvSobolevExponent d)≤
      bvSobolevConstant d*(G.mass univ)^bvSobolevExponent d:=by
  let p:=bvSobolevExponent d
  have hp:0< p:=bvSobolevExponent_pos hd
  have hpC:Real.HolderConjugate (Module.finrank ℝ (BVSpace d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1< d by omega))
  let F:=fun j x=>ENNReal.ofReal |mollification u j x| ^ p
  have hSmooth(j:ℕ):ContDiff ℝ 1 (mollification u j):=
    (shrinkingBump d j).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu (shrinkingBump d j).contDiff_normed
  have hCompact(j:ℕ):HasCompactSupport (mollification u j):=
    hK.convolution (lsmul ℝ ℝ) (shrinkingBump d j).hasCompactSupport_normed
  have hMeas(j:ℕ):Measurable (F j):=(hSmooth j).continuous.abs.measurable.ennreal_ofReal.pow_const p
  have hLimit:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal |u x| ^ p:=by
    filter_upwards [mollification_ae_tends hu] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.abs))
    exact H.liminf_eq
  have hUpper(j:ℕ):(∫⁻ x,F j x)≤ bvSobolevConstant d*(G.mass univ)^p:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (BVSpace d)) (hSmooth j) (hCompact j) hpC
    simp only [←ofReal_norm,Real.norm_eq_abs] at H
    refine H.trans ?_
    apply mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow (mollification_total_energy hu G j) hp.le) (zero_le) (zero_le)
  calc
    _ = ∫⁻ x,liminf (fun j=>F j x) atTop:=lintegral_congr_ae (hLimit.mono fun _ h=>h.symm)
    _ ≤ liminf (fun j=>∫⁻ x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤_:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hUpper j))

/-- The global compact-set isoperimetric estimate for actual indicator BV. -/
theorem actual_compact_isoperimetric {d:ℕ} (hd:2≤ d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (hK:HasCompactSupport (setIndicator E))
    (G:PolarGradient univ (setIndicator E)):
    (volume E)^(1/bvSobolevExponent d)≤
      (bvSobolevConstant d)^(1/bvSobolevExponent d)*G.mass univ:=by
  have H:=actualBV_compact_sobolev hd (setIndicator_localIntegrable hE) hK G
  let p:=bvSobolevExponent d
  have hp:0< p:=bvSobolevExponent_pos hd
  have hEq:(fun x=>ENNReal.ofReal |setIndicator E x| ^ p)=E.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext x
    unfold setIndicator
    by_cases hx:x∈E <;> simp [hx,ENNReal.zero_rpow_of_pos hp]
  change (∫⁻ x,ENNReal.ofReal |setIndicator E x| ^ p)≤ bvSobolevConstant d*(G.mass univ)^p at H
  rw [hEq,lintegral_indicator hE,setLIntegral_one] at H
  have HH:=ENNReal.rpow_le_rpow H (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [hp.ne'],ENNReal.rpow_one] at HH
  exact HH

end
end R136

end

/-! ## R136.SmoothAnnularCutoff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def radialStepBump:ContDiffBump (0:ℝ):=⟨1/4,1,by norm_num,by norm_num⟩
def radialStep (t:ℝ):ℝ:=radialStepBump (max t 0)

lemma radialStep_range (t:ℝ):0≤ radialStep t ∧ radialStep t≤1:=
  ⟨radialStepBump.nonneg,radialStepBump.le_one⟩
lemma radialStep_one {t:ℝ} (ht:t≤1/4):radialStep t=1:=by
  apply radialStepBump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  change max t 0≤(1/4:ℝ)
  exact max_le ht (by norm_num)
lemma radialStep_zero {t:ℝ} (ht:1≤ t):radialStep t=0:=by
  apply radialStepBump.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact ht.trans (le_max_left _ _)

lemma radialStep_smooth:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) radialStep:=by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht:0< t
  · apply (radialStepBump.contDiffAt (x:=t)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold radialStep
    rw [max_eq_left hs.le]
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    have h: t<(1/4:ℝ):=(le_of_not_gt ht).trans_lt (by norm_num)
    filter_upwards [Iio_mem_nhds h] with s hs
    exact radialStep_one hs.le

lemma max_zero_lipschitz:LipschitzWith 1 (fun t:ℝ=>max t 0):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

def radialStepC:ℝ≥0:=Classical.choose
  (ContDiff.lipschitzWith_of_hasCompactSupport radialStepBump.hasCompactSupport
    (radialStepBump.contDiff (n:=1)) (by norm_num))

lemma radialStep_lipschitz:LipschitzWith radialStepC radialStep:=by
  have h:LipschitzWith radialStepC radialStepBump:=Classical.choose_spec
    (ContDiff.lipschitzWith_of_hasCompactSupport radialStepBump.hasCompactSupport
      (radialStepBump.contDiff (n:=1)) (by norm_num))
  have he : radialStep = (fun t : ℝ => radialStepBump (max t 0)) := by funext t; unfold radialStep; rfl
  rw [he]
  simpa only [mul_one,Function.comp_def] using h.comp max_zero_lipschitz

def annularCutoff {d:ℕ} (x:BVSpace d) (r h:ℝ) (y:BVSpace d):ℝ:=
  radialStep ((‖y-x‖^2-r^2)/((r+h)^2-r^2))

def annularCutoffC:ℝ:=2*(radialStepC:ℝ)+1
lemma annularCutoffC_pos:0< annularCutoffC:=by unfold annularCutoffC;positivity

lemma annularCutoff_smooth {d:ℕ} (x:BVSpace d) (r h:ℝ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (annularCutoff x r h):=by
  have hSq:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun y:BVSpace d=>‖y-x‖^2):=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact radialStep_smooth.comp ((hSq.sub contDiff_const).div_const _)

lemma annularCutoff_range {d:ℕ} (x:BVSpace d) (r h:ℝ) (y:BVSpace d):
    0≤ annularCutoff x r h y ∧ annularCutoff x r h y≤1:=radialStep_range _

lemma annularCutoff_one {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h)
    {y:BVSpace d} (hy:y∈closedBall x r):annularCutoff x r h y=1:=by
  have hD:0<(r+h)^2-r^2:=by nlinarith
  apply radialStep_one
  have hY:‖y-x‖≤ r:=by simpa [mem_closedBall,dist_eq_norm] using hy
  have hsq:‖y-x‖^2≤ r^2:=pow_le_pow_left₀ (norm_nonneg _) hY _
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hD.le).trans (by norm_num)

lemma annularCutoff_zero {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h)
    {y:BVSpace d} (hy:y∉ball x (r+h)):annularCutoff x r h y=0:=by
  have hD:0<(r+h)^2-r^2:=by nlinarith
  apply radialStep_zero
  have hY:r+h≤‖y-x‖:=by simpa [mem_ball,dist_eq_norm,not_lt] using hy
  apply (le_div_iff₀ hD).mpr
  rw [one_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ (by positivity:r+h≥0) hY _) _

lemma annularCutoff_support {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h):
    tsupport (annularCutoff x r h)⊆closedBall x (r+h):=by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  apply ball_subset_closedBall
  by_contra hn
  exact hy (annularCutoff_zero x hr hh hn)

lemma annularCutoff_compact {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0< r) (hh:0< h):
    HasCompactSupport (annularCutoff x r h):=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (annularCutoff_support x hr hh)

lemma annularCutoff_deriv_zero_inside {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) {y:BVSpace d} (hy:y∈ball x r):
    fderiv ℝ (annularCutoff x r h) y=0:=by
  have H:HasFDerivAt (fun _:BVSpace d=>(1:ℝ)) (0:BVSpace d→L[ℝ]ℝ) y:=hasFDerivAt_const (1:ℝ) y
  apply HasFDerivAt.fderiv
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact annularCutoff_one x hr hh (ball_subset_closedBall hz)

lemma annularCutoff_deriv_zero_outside {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) {y:BVSpace d} (hy:y∉closedBall x (r+h)):
    fderiv ℝ (annularCutoff x r h) y=0:=by
  have H:HasFDerivAt (fun _:BVSpace d=>(0:ℝ)) (0:BVSpace d→L[ℝ]ℝ) y:=hasFDerivAt_const (0:ℝ) y
  apply HasFDerivAt.fderiv
  apply H.congr_of_eventuallyEq
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
  exact annularCutoff_zero x hr hh (fun H=>hz (ball_subset_closedBall H))

lemma annularCutoff_deriv_bound {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0< r) (hh:0< h) (y v:BVSpace d):
    |fderiv ℝ (annularCutoff x r h) y v|≤ annularCutoffC/h*‖v‖:=by
  have hC:0≤ annularCutoffC:=annularCutoffC_pos.le
  by_cases hy:y∈closedBall x (r+h)
  · let D:ℝ:=(r+h)^2-r^2
    have hD:0< D:=by unfold D;nlinarith
    let A:=fun z:BVSpace d=>(‖z-x‖^2-r^2)/D
    have hA:HasFDerivAt A (D⁻¹ • (2 • innerSL ℝ (y-x))) y:=by
      have H:=(((hasFDerivAt_id y).sub_const x).norm_sq.sub_const (r^2)).const_mul D⁻¹
      convert H using 1
      · funext z;unfold A;simp only [id_eq];ring
      · simp only [id_eq,ContinuousLinearMap.comp_id]
    have hφ:=((radialStep_smooth.differentiable (by norm_num) (A y)).hasFDerivAt.comp y hA)
    change |fderiv ℝ (radialStep ∘ A) y v|≤_
    rw [hφ.fderiv]
    have H1:‖fderiv ℝ radialStep (A y)‖≤ radialStepC:=norm_fderiv_le_of_lipschitz ℝ radialStep_lipschitz
    have hY:‖y-x‖≤ r+h:=by simpa [mem_closedBall,dist_eq_norm] using hy
    have H2:‖(D⁻¹ • (2 • innerSL ℝ (y-x))) v‖≤(2/h)*‖v‖:=by
      simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg hD.le,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      rw [two_smul,←two_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have HH:=abs_real_inner_le_norm (y-x) v
      have Hdiv:(r+h)/D≤1/h:=by
        apply (div_le_div_iff₀ hD hh).mpr
        unfold D;nlinarith
      calc
        _≤ D⁻¹*(2*(‖y-x‖*‖v‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left HH (by norm_num)) (inv_nonneg.mpr hD.le)
        _≤ D⁻¹*(2*((r+h)*‖v‖)):=by gcongr
        _=2*((r+h)/D)*‖v‖:=by ring
        _≤_:=by
          have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hdiv (by norm_num:0≤(2:ℝ))) (norm_nonneg v)
          simpa only [div_eq_mul_inv,one_mul] using H
    rw [←Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul H1 H2 (norm_nonneg _) (NNReal.coe_nonneg _))).trans ?_
    unfold annularCutoffC
    calc
      _=(2*(radialStepC:ℝ))*(‖v‖/h):=by ring
      _≤(2*(radialStepC:ℝ)+1)*(‖v‖/h):=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) hh.le)
      _=_:=by ring
  · rw [annularCutoff_deriv_zero_outside x hr hh hy,_root_.zero_apply,abs_zero]
    exact mul_nonneg (div_nonneg hC hh.le) (norm_nonneg _)

end
end R136

end

