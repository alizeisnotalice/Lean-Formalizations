module

public import R17.GeneralSingleScaleAllRadii
public import R136.ActualMaxJumpFormula
public import R136.BVAbsoluteValueBudget
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import R17.ActualWeakGradient
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import R17.BVOpenLocality
public import R136.SmoothAnnularCutoff

/-! ## R17.ActualBallSingularSobolev -/

@[expose] public section
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000

/-- Genuine sharper full-ball singular bound obtained from the actual
normalized Hausdorff jump identity of R136. At every actual jump step
the maximal value is at least its low trace, hence its surviving jump
is never higher than the input jump. Only full radii for Euclidean
balls are covered here, not arbitrary restricted bands or kernels. -/
theorem actual_ball_singular_domination_measurable {n:ℕ}(hn:1≤ n){α:ℝ}(hα:0<α)
    {g:X (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass.singularPart volume≤ G.mass.singularPart volume:=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let J:=actualJumpCore g
  let surf:=surfaceMeasure n
  have hJm:MeasurableSet J:=(strongContinuityLocus_local_measurable hg.locallyIntegrable).compl
  have hJv:volume J=0:=actualJumpCore_volume_null hn hm hg.locallyIntegrable hN G
  have hJAe:(actualJumpSet g) =ᵐ[surf] J:=
    (surfaceMeasure_ac_hausdorff n).ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G)
  have hU:= (actual_maximal_jump_formula hn hα hg hN G hUloc K).1
  have hG:=actual_jump_measure_exact hn hm hg.locallyIntegrable hN G
  have hWeights: (maximalJumpWeight α g)≤ᵐ[surf.restrict J] BVJumpHeight G.mass:=by
    have hSAC:(surf.restrict J)≪(μH[(n:ℝ)]:Measure (X (n+1))):=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (surfaceMeasure_ac_hausdorff n)
    filter_upwards [ae_restrict_mem (μ:=surf) hJm,
      hSAC.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G),
      hSAC.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hg.locallyIntegrable G)] with x hx hxJ hD
    have hJump:x∈actualJumpSet g:=hxJ.mpr hx
    obtain ⟨a,b,e,he,hab,hE⟩:=hJump
    have ha:=step_trace_nonneg hm hN x e he hab.le hE
    have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
      step_model_finite_value hα.le ha hab.le hm hg hN x e hE
    have hLow:ENNReal.ofReal a≤ posMax α (fun y=>ENNReal.ofReal (g y)) x:=
      (le_add_of_nonneg_right (zero_le)).trans (step_model_contact_lower hα.le ha hab.le hm hN x e he hE)
    have hUlow:a≤ actualMaxReal α g x:=by
      have H:ENNReal.ofReal a≤ ENNReal.ofReal (actualMaxReal α g x):=by
        unfold actualMaxReal
        rw [ENNReal.ofReal_toReal hFin]
        exact hLow
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H
    have hTrace:=actualApproxUpper_eq_step_upper hm x e he hab.le hE
    have H:=hD a b e he hab hE
    have hHeight:=BVJumpHeight_eq_of_density G.mass x (sub_nonneg.mpr hab.le) H.2
    unfold maximalJumpWeight
    rw [hTrace,EReal.toReal_coe,hHeight]
    apply ENNReal.ofReal_le_ofReal
    exact max_le (by linarith) (sub_nonneg.mpr hab.le)
  have hRestr:G.mass.restrict J≤ G.mass.singularPart volume:=by
    have hAC:actualACMass G.mass J=0:=actualACMass_ac G.mass hJv
    have he:=G.mass.rnDeriv_add_singularPart volume
    change actualACMass G.mass+G.mass.singularPart volume=G.mass at he
    calc
      _=(actualACMass G.mass+G.mass.singularPart volume).restrict J:=congrArg (fun ρ:Measure (X (n+1))=>ρ.restrict J) he.symm
      _=(G.mass.singularPart volume).restrict J:=by rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hAC,zero_add]
      _≤ _:=Measure.restrict_le_self
  calc
    _=((surf.restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)):=hU
    _=(surf.restrict J).withDensity (maximalJumpWeight α g):=congrArg (fun ρ=>ρ.withDensity (maximalJumpWeight α g)) (Measure.restrict_congr_set hJAe)
    _≤(surf.restrict J).withDensity (BVJumpHeight G.mass):=withDensity_mono hWeights
    _=G.mass.restrict J:=hG.symm
    _≤ _:=hRestr

/-- Removes measurable representative restriction while retaining all
actual full-ball positive-aperture quantifiers. -/
theorem actual_ball_singular_domination {n:ℕ}(hn:1≤ n){α:ℝ}(hα:0<α)
    {g:X (n+1)→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass.singularPart volume≤ G.mass.singularPart volume:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (X (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have h:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun h x)
  exact actual_ball_singular_domination_measurable hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))

/-- Actual full-ball maximal derivative is absolutely continuous if
the genuine nonnegative input derivative is absolutely continuous. -/
theorem actual_ball_output_ac {n:ℕ}(hn:1≤ n){α:ℝ}(hα:0<α)
    {g:X (n+1)→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    (G:PolarGradient univ g)(hG:G.mass≪volume)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass≪volume:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  have HS:=actual_ball_singular_domination hn hα hg hN G hUloc K
  have hS:G.mass.singularPart volume=0:=Measure.singularPart_eq_zero_of_ac hG
  rw [hS] at HS
  have he:K.mass.singularPart volume=0:=le_antisymm HS bot_le
  have hDec:=K.mass.rnDeriv_add_singularPart volume
  rw [he,add_zero] at hDec
  rw [←hDec]
  exact withDensity_absolutelyContinuous _ _

/-- True finite signed/input BV bound with additional preservation
of absolute continuity. Uniform over every compact positive aperture
range; no assumed weak Sobolev chain rule for the absolute value. -/
theorem actual_ball_BV_with_ac (n:ℕ)(hn:1≤ n)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃ C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤ A→∀u:X (n+1)→ℝ,Integrable u volume→
      ∀G:PolarGradient univ u,
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧ ∃ K:PolarGradient univ U,
        K.mass univ≤ ENNReal.ofReal C*G.mass univ ∧ (G.mass≪volume→K.mass≪volume):=by
  obtain ⟨C,hC,H⟩:=actual_positive_aperture_BV (n+1) (by omega) a A ha hA
  refine ⟨C*(6*((n+1:ℕ):ℝ)),by positivity,?_⟩
  intro α hαa hαA u hu G
  obtain ⟨G',hG'⟩:=actualBV_absolute_polar_budget hu.locallyIntegrable G
  obtain ⟨hLoc,K,hK⟩:=H α hαa hαA _ hu.abs G' (fun _=>abs_nonneg _)
  refine ⟨hLoc,K,?_,?_⟩
  · exact hK.trans (by rw [ENNReal.ofReal_mul hC.le,mul_assoc];exact mul_le_mul_right hG' _)
  · intro hAC
    obtain ⟨G'',hG''⟩:=actualBV_absolute_polar hu.locallyIntegrable G
    have he:=polarGradient_mass_unique G' G''
    have hAC':G'.mass≪volume:=by rw [he];exact hG''.trans hAC
    exact actual_ball_output_ac hn (ha.trans_le hαa) hu.abs (fun _=>abs_nonneg _) G' hAC' hLoc K

/-- Actual integration-by-parts W11 input certifies an absolutely
continuous polar derivative with total variation exactly its gradient
L¹ norm. -/
lemma actual_W11_input_polar {d:ℕ}{u:X d→ℝ}(F:X d→X d)(hFi:Integrable F volume)
    (hIBP:∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀v:X d,-(∫x,u x*fderiv ℝ φ x v)=∫x,φ x*@inner ℝ _ _ (F x) v):
    ∃ G:PolarGradient univ u,G.mass≪volume∧(G.mass univ).toReal=∫x,‖F x‖:=by
  let V:=hFi.1.mk F
  have hVm:Measurable V:=hFi.1.stronglyMeasurable_mk.measurable
  have he:F=ᵐ[(volume:Measure (X d))]V:=hFi.1.ae_eq_mk
  have hVi:Integrable V volume:=hFi.congr he
  let G:=densityPolar volume V hVm hVi (fun φ hφ hK v=>by
    rw [hIBP φ hφ hK v]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx])
  refine ⟨G,withDensity_absolutelyContinuous _ _,?_⟩
  change (vectorDensity volume V univ).toReal=_
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hVi.norm (Eventually.of_forall fun _=>norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

/-- Original R17 Theorem 1.1 W11 endpoint part: all d≥2, compact
positive aperture ranges, real signed integrable input and actual
integrable weak gradient. The output is actually locally W11 with
global integrable gradient and uniform exact-form L¹ bound. -/
theorem actual_ball_W11_endpoint (n:ℕ)(hn:1≤ n)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃ C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤ A→∀u:X (n+1)→ℝ,Integrable u volume→
      ∀F:X (n+1)→X (n+1),Integrable F volume→
      (∀(φ:X (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
        ∀v:X (n+1),-(∫x,u x*fderiv ℝ φ x v)=∫x,φ x*@inner ℝ _ _ (F x) v)→
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧ ∃ H:X (n+1)→X (n+1),Integrable H volume ∧
        (∫x,‖H x‖)≤ C*(∫x,‖F x‖) ∧
        (∀(φ:X (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
          ∀v:X (n+1),-(∫x,U x*fderiv ℝ φ x v)=∫x,φ x*@inner ℝ _ _ (H x) v):=by
  obtain ⟨C,hC,H⟩:=actual_ball_BV_with_ac n hn a A ha hA
  refine ⟨C,hC,?_⟩
  intro α ha' hA' u hu F hFi hIBP
  obtain ⟨G,hG,hNorm⟩:=actual_W11_input_polar F hFi hIBP
  obtain ⟨hLoc,K,hK,hKAC⟩:=H α ha' hA' u hu G
  obtain ⟨_,V,hVi,hVnorm,hVibp⟩:=actualW11_of_ac_polar hLoc K (hKAC hG)
  refine ⟨hLoc,V,hVi,?_,hVibp⟩
  have ht:ENNReal.ofReal C*G.mass univ≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
  have HH:=ENNReal.toReal_mono ht hK
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,hNorm,←hVnorm] at HH

end
end R17

end

/-! ## R17.OptimalRadiusTailPoint -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136 ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

/-- The true differential of a ball average written as its center
gradient p and its fixed-center radial derivative q. -/
def avgDifferential (p:X d)(q:ℝ):(X d×ℝ)→L[ℝ]ℝ:=
  ((InnerProductSpace.toDual ℝ (X d)) p).comp (ContinuousLinearMap.fst ℝ (X d) ℝ)+
    q • ContinuousLinearMap.snd ℝ (X d) ℝ
lemma avgDifferential_apply (p:X d)(q:ℝ)(v:X d×ℝ):
    avgDifferential p q v=@inner ℝ _ _ p v.1+q*v.2:=by
  simp [avgDifferential,InnerProductSpace.toDual_apply_apply]

/-- Maximizing a true positive-radius average with respect to center
and radius implies radial gain alpha*||p||. This is a calculus receiver:
the actual joint derivative of the specific average is separate. -/
theorem optimal_aperture_radial_relation (A:X d×ℝ→ℝ)
    (x z p:X d){α r q:ℝ}(hα:0<α)(hr:0<r)(hz:‖z‖≤1)
    (hOpt:∀s:ℝ,0<s→∀w:X d,‖w‖≤1→A (x+(α*s) • w,s)≤ A (x+(α*r) • z,r))
    (hDiff:HasFDerivAt A (avgDifferential p q) (x+(α*r) • z,r)):
    q+α*‖p‖=0:=by
  let c:=x+(α*r) • z
  have hRad:HasDerivAt (fun s:ℝ=>A (x+(α*s) • z,s)) (α*@inner ℝ _ _ p z+q) r:=by
    have h1:HasDerivAt (fun s:ℝ=>x+(α*s) • z) (α • z) r:=by
      simpa using ((hasDerivAt_id r).const_mul α |>.smul_const z).const_add x
    have h2:HasDerivAt (fun s:ℝ=>(x+(α*s) • z,s)) (α • z,1) r:=h1.prodMk (hasDerivAt_id r)
    have hh:HasFDerivAt A (avgDifferential p q) ((fun s:ℝ=>(x+(α*s) • z,s)) r):=hDiff
    have H:=hh.comp_hasDerivAt (f:=fun s:ℝ=>(x+(α*s) • z,s)) r h2
    rw [avgDifferential_apply,real_inner_smul_right,mul_one] at H
    exact H
  have hLoc:IsLocalMax (fun s:ℝ=>A (x+(α*s) • z,s)) r:=by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hOpt s hs z hz
  have hRadZero:=hLoc.hasDerivAt_eq_zero hRad
  by_cases hp:p=0
  · simpa [hp] using hRadZero
  · let b:=‖p‖⁻¹ • p
    have hp0:0<‖p‖:=norm_pos_iff.mpr hp
    have hb:‖b‖=1:=by unfold b;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp0),inv_mul_cancel₀ hp0.ne']
    have hZ: z∈closedBall (0:X d) 1:=by simpa using hz
    have hB: b∈closedBall (0:X d) 1:=by simpa [hb]
    let L:X d→L[ℝ](X d×ℝ):=
      ((α*r) • ContinuousLinearMap.id ℝ (X d)).prod (0:X d→L[ℝ]ℝ)
    have hAff:HasFDerivAt (fun w:X d=>(x+(α*r) • w,r)) L z:=by
      have H:HasFDerivAt (fun w:X d=>x+(α*r) • w) ((α*r) • ContinuousLinearMap.id ℝ (X d)) z:=
        ((hasFDerivAt_id z).const_smul (α*r)).const_add x
      exact H.prodMk (hasFDerivAt_const r z)
    have hD:HasFDerivAt (fun w:X d=>A (x+(α*r) • w,r)) ((avgDifferential p q).comp L) z:=
      hDiff.comp z hAff
    have hMax:IsLocalMaxOn (fun w:X d=>A (x+(α*r) • w,r)) (closedBall (0:X d) 1) z:=
      (show IsMaxOn (fun w:X d=>A (x+(α*r) • w,r)) (closedBall (0:X d) 1) z from
        fun w hw=>hOpt r hr w (by simpa using hw)).localize
    have hCone:b-z∈posTangentConeAt (closedBall (0:X d) 1) z:=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall _ _).segment_subset hZ hB)
    have H:=hMax.hasFDerivWithinAt_nonpos hD.hasFDerivWithinAt hCone
    change avgDifferential p q ((α*r) • (b-z),0)≤0 at H
    rw [avgDifferential_apply,real_inner_smul_right,inner_sub_right,mul_zero,add_zero] at H
    have hInner:@inner ℝ _ _ p b=‖p‖:=by
      unfold b
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
      <;> ring
    have h1:@inner ℝ _ _ p b≤@inner ℝ _ _ p z:=by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H (mul_pos hα hr))
    have h2:@inner ℝ _ _ p z≤‖p‖:= (le_abs_self _).trans
      ((abs_real_inner_le_norm p z).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_one _)))
    rw [hInner] at h1
    have he:=le_antisymm h2 h1
    rw [he] at hRadZero
    linarith

/-- The actual unnormalized integral of a nonnegative ball datum is
monotone in radius at each fixed center. -/
lemma actual_ballAvg_mass_monotone {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤ g x)(c:X d):
    MonotoneOn (fun r:ℝ=>r^d*ballAvg g c r) (Ioi 0):=by
  intro r hr s hs hrs
  have hr':0<r:=hr
  have hs':0<s:=hs
  have hω:0<(volume (ball (0:X d) 1)).toReal:=unitVolume_real_pos d
  have he(t:ℝ)(ht:0<t):t^d*ballAvg g c t=(∫y in ball c t,g y)/(volume (ball (0:X d) 1)).toReal:=by
    unfold ballAvg
    rw [volume_ball_scale c ht,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
    field_simp [hω.ne',ht.ne']
    <;> ring
  change r^d*ballAvg g c r≤ s^d*ballAvg g c s
  rw [he r hr',he s hs']
  exact div_le_div_of_nonneg_right (setIntegral_mono_set hg.integrableOn (Eventually.of_forall hN) (Eventually.of_forall (ball_subset_ball hrs))) hω.le

/-- Exact source pointwise tail bound at every actual maximizing
positive-radius pair whose average has the true joint differential.
No stationary radius or direction assumption is made: both follow
from maximization, nonnegativity and monotone ball mass. -/
theorem actual_optimal_radius_gradient_bound {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤ g x)
    (x z p:X d){α r q:ℝ}(hα:0<α)(hr:0<r)(hz:‖z‖≤1)
    (hOpt:∀s:ℝ,0<s→∀w:X d,‖w‖≤1→ballAvg g (x+(α*s) • w) s≤ ballAvg g (x+(α*r) • z) r)
    (hDiff:HasFDerivAt (fun v:X d×ℝ=>ballAvg g v.1 v.2) (avgDifferential p q) (x+(α*r) • z,r)):
    ‖p‖≤(d:ℝ)/(α*r)*ballAvg g (x+(α*r) • z) r:=by
  let c:=x+(α*r) • z
  have hR:=optimal_aperture_radial_relation (fun v:X d×ℝ=>ballAvg g v.1 v.2) x z p hα hr hz hOpt hDiff
  have hD:HasDerivAt (fun s:ℝ=>ballAvg g c s) q r:=by
    have hh:HasDerivAt (fun s:ℝ=>(c,s)) (0,1) r:=(hasDerivAt_const r c).prodMk (hasDerivAt_id r)
    have H:=hDiff.comp_hasDerivAt r hh
    simpa [avgDifferential_apply,c,Function.comp_def] using H
  have hPow:HasDerivAt (fun s:ℝ=>s^d*ballAvg g c s)
      ((d:ℝ)*r^(d-1)*ballAvg g c r+r^d*q) r:=by
    convert ((hasDerivAt_id r).pow d).mul hD using 1
    · funext s
      rfl
    · have hp : ((id : ℝ→ℝ)^d) r = r^d := rfl
      simp only [id_eq,hp,mul_one]
  have hMin:IsLocalMinOn (fun s:ℝ=>s^d*ballAvg g c s) (Ici r) r:=
    (show IsMinOn (fun s:ℝ=>s^d*ballAvg g c s) (Ici r) r from fun s hs=>
      actual_ballAvg_mass_monotone hg hN c hr (hr.trans_le hs) hs).localize
  have hCone:(1:ℝ)∈posTangentConeAt (Ici r) r:=by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_Ici r).segment_subset (show r∈Ici r by simp) (by simp)
  have H:=hMin.hasFDerivWithinAt_nonneg hPow.hasFDerivAt.hasFDerivWithinAt hCone
  have HH:0≤(d:ℝ)*r^(d-1)*ballAvg g c r+r^d*q:=by simpa using H
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have he:r^d=r^(d-1)*r:=by conv_lhs=>rw [show d=(d-1)+1 by omega,pow_succ]
  rw [he] at HH
  have Hfact:0≤ r^(d-1)*((d:ℝ)*ballAvg g c r+r*q):=by linarith
  have Hsign:=nonneg_of_mul_nonneg_right Hfact (pow_pos hr _)
  have Hmul:‖p‖*(α*r)≤(d:ℝ)*ballAvg g c r:=by
    nlinarith [hR,Hsign]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos hα hr)).mpr Hmul

end
end R17

end

/-! ## R17.JointBallDerivative -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 2700000
variable {d:ℕ} [Nonempty (Fin d)]

def vectorBallAvg (F:X d→X d) (c:X d) (r:ℝ):X d:=
  ((volume (ball (0:X d) 1)).toReal)⁻¹ • ∫u in ball (0:X d) 1,F (c+r • u) ∂volume

def radialBallAvg (F:X d→X d) (c:X d) (r:ℝ):ℝ:=
  ((volume (ball (0:X d) 1)).toReal)⁻¹ * ∫u in ball (0:X d) 1,@inner ℝ _ _ (F (c+r • u)) u ∂volume

def jointAvgDerivative (F:X d→X d) (z:X d×ℝ):(X d×ℝ)→L[ℝ]ℝ:=
  avgDifferential (vectorBallAvg F z.1 z.2) (radialBallAvg F z.1 z.2)

def paramVelocity (u:X d):(X d×ℝ)→L[ℝ](X d):=
  ContinuousLinearMap.fst ℝ (X d) ℝ+(ContinuousLinearMap.snd ℝ (X d) ℝ).smulRight u

@[simp] lemma paramVelocity_apply (u:X d) (v:X d×ℝ):paramVelocity u v=v.1+v.2 • u:=by
  simp [paramVelocity]

lemma paramVelocity_norm {u:X d} (hu:‖u‖≤1):‖paramVelocity u‖≤2:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [paramVelocity_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h1:‖v.1‖≤‖v‖:=norm_fst_le v
  have h2:‖v.2‖≤‖v‖:=norm_snd_le v
  have h3:‖v.2‖*‖u‖≤‖v‖:=by simpa using mul_le_mul h2 hu (norm_nonneg _) (norm_nonneg _)
  linarith

lemma paramVelocity_continuous:Continuous (paramVelocity (d:=d)):=by
  unfold paramVelocity
  exact continuous_const.add (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (X d×ℝ) (X d) (ContinuousLinearMap.snd ℝ _ _)).continuous

lemma paramVelocity_deriv (u:X d)(z:X d×ℝ):
    HasFDerivAt (fun z:X d×ℝ=>z.1+z.2 • u) (paramVelocity u) z:=
  (paramVelocity u).hasFDerivAt

lemma actual_gradient_inner (g:X d→ℝ)(x v:X d):
    @inner ℝ _ _ (gradient g x) v=fderiv ℝ g x v:=by
  rw [←InnerProductSpace.toDual_apply_apply,gradient,LinearIsometryEquiv.apply_symm_apply]

/-- Literal smooth joint parametric derivative on center and radius.
Only local boundedness on the compact parameter-by-unit-ball region
is used; no compact support assumption on the smooth input. -/
lemma smooth_joint_unitAvg_hasFDerivAt {g:X d→ℝ}(hg:ContDiff ℝ 1 g) (z:X d×ℝ):
    HasFDerivAt (fun z:X d×ℝ=>unitAvg g z.1 z.2)
      (jointAvgDerivative (gradient g) z) z:=by
  let μ:Measure (X d):=volume.restrict (ball 0 1)
  let f:=fun (z:X d×ℝ) (u:X d)=>g (z.1+z.2 • u)
  let f':=fun (z:X d×ℝ) (u:X d)=>(fderiv ℝ g (z.1+z.2 • u)).comp (paramVelocity u)
  have hf':Continuous (Function.uncurry f'):=by
    unfold f' Function.uncurry
    exact ((hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_comp (paramVelocity_continuous.comp continuous_snd)
  have hk:IsCompact ((closedBall z 1)×ˢclosedBall (0:X d) 1):=isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩:=hk.bddAbove_image hf'.norm.continuousOn
  have hbound:∀p∈closedBall z 1,∀u∈closedBall (0:X d) 1,‖f' p u‖≤ B:=
    fun p hp u hu=>hB ⟨(p,u),⟨hp,hu⟩,rfl⟩
  have hD:∀p u,HasFDerivAt (fun z=>f z u) (f' p u) p:=fun p u=>
    ((hg.differentiable (by norm_num) (p.1+p.2 • u)).hasFDerivAt.comp p (paramVelocity_deriv u p))
  have H:HasFDerivAt (fun z=>∫u,f z u ∂μ) (∫u,f' z u ∂μ) z:=by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F':=f') (s:=ball z 1) (bound:=fun _=>B) (ball_mem_nhds z one_pos)
    · exact Eventually.of_forall fun p=>(hg.continuous.comp (by fun_prop : Continuous (fun u:X d=>p.1+p.2 • u))).aestronglyMeasurable
    · exact ((hg.continuous.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    · exact (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with u hu p hp
      exact hbound p (ball_subset_closedBall hp) u (ball_subset_closedBall hu)
    · exact integrableOn_const measure_ball_lt_top.ne
    · exact Eventually.of_forall fun u p _=>hD p u
  have H':=H.const_smul ((volume (ball (0:X d) 1)).toReal)⁻¹
  have heq:jointAvgDerivative (gradient g) z=((volume (ball (0:X d) 1)).toReal)⁻¹ • ∫u,f' z u ∂μ:=by
    apply ContinuousLinearMap.ext
    intro v
    have hI:Integrable (f' z) μ:=(hf'.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    have hG:Continuous (gradient g):=(InnerProductSpace.toDual ℝ (X d)).symm.continuous.comp (hg.continuous_fderiv (by norm_num))
    have hGI:Integrable (fun u=>gradient g (z.1+z.2 • u)) μ:=
      (hG.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    have hRadI:Integrable (fun u=>@inner ℝ _ _ (gradient g (z.1+z.2 • u)) u) μ:=
      ((hG.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).inner continuous_id).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    simp only [jointAvgDerivative,avgDifferential_apply,vectorBallAvg,radialBallAvg,
      _root_.smul_apply,smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hI,real_inner_smul_left]
    have he:@inner ℝ _ _ (∫u,gradient g (z.1+z.2 • u) ∂μ) v.1=
        ∫u,@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1 ∂μ:=by
      rw [real_inner_comm]
      have H:=(innerSL ℝ v.1).integral_comp_comm hGI
      refine H.symm.trans (integral_congr_ae (Eventually.of_forall ?_))
      intro u
      change @inner ℝ _ _ v.1 (gradient g (z.1+z.2 • u))= @inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1
      exact real_inner_comm _ _
    change _=((volume (ball (0:X d) 1)).toReal)⁻¹*∫u,f' z u v ∂μ
    rw [he]
    have hh : (fun u=>f' z u v)=(fun u=>@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1+
        v.2*@inner ℝ _ _ (gradient g (z.1+z.2 • u)) u):=by
      funext u
      change fderiv ℝ g (z.1+z.2 • u) (paramVelocity u v)=@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1+v.2*@inner ℝ _ _ (gradient g (z.1+z.2 • u)) u
      rw [paramVelocity_apply,←actual_gradient_inner,
        inner_add_right,real_inner_smul_right]
    have hI1:Integrable (fun u=>@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1) μ:=
      ((hG.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).inner (continuous_const (y:=v.1))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    rw [hh,integral_add hI1 (hRadI.const_mul _),integral_const_mul]
    ring
  have hfun:(fun p:X d×ℝ=>unitAvg g p.1 p.2)=(fun p=>((volume (ball (0:X d) 1)).toReal)⁻¹ • ∫u,f p u ∂μ):=by
    funext p
    simp only [unitAvg,R136.ballAvg,μ,f,div_eq_inv_mul,smul_eq_mul]
  rw [hfun,heq]
  exact H'

end
end R17

end

/-! ## R17.JointAverageStability -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)]

lemma affine_integrable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:X d→E}(hF:Integrable F volume)(c:X d){r:ℝ}(hr:0<r):
    Integrable (fun u=>F (c+r • u)) volume:=by
  have H:=hF.comp_add_left c
  exact (integrable_comp_smul_iff volume (fun y=>F (c+y)) hr.ne').mpr H

lemma affine_norm_average_le {F:X d→X d}(hF:Integrable F volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤ r):
    (volume (ball (0:X d) 1)).toReal⁻¹ * ∫u in ball (0:X d) 1,‖F (c+r • u)‖ ∂volume≤
      (∫y,‖F y‖ ∂volume)/(volume (ball (0:X d) t)).toReal:=by
  have hr:=ht.trans_le htr
  rw [←div_eq_inv_mul]
  change unitAvg (fun y=>‖F y‖) c r≤ _
  rw [unitAvg_eq_ballAvg _ _ hr]
  unfold R136.ballAvg
  have H: (∫y in ball c r,‖F y‖ ∂volume)≤∫y,‖F y‖ ∂volume:=
    setIntegral_le_integral hF.norm (Eventually.of_forall fun _=>norm_nonneg _)
  exact (div_le_div_of_nonneg_right H ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>norm_nonneg _)
      (ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne)
      (volume_ball_radius_mono_real 0 c ht htr))

lemma vectorBallAvg_L1_bound {F H:X d→X d} (hF:Integrable F volume)(hH:Integrable H volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤ r):
    ‖vectorBallAvg F c r-vectorBallAvg H c r‖≤
      (∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal:=by
  have hr:=ht.trans_le htr
  have hFI:IntegrableOn (fun u=>F (c+r • u)) (ball 0 1) volume:=(affine_integrable hF c hr).integrableOn
  have hHI:IntegrableOn (fun u=>H (c+r • u)) (ball 0 1) volume:=(affine_integrable hH c hr).integrableOn
  unfold vectorBallAvg
  rw [←smul_sub,←integral_sub hFI hHI,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans
    (affine_norm_average_le (hF.sub hH) c ht htr)

lemma radialBallAvg_integrable {F:X d→X d} (hF:Integrable F volume) (c:X d){r:ℝ}(hr:0<r):
    IntegrableOn (fun u=>@inner ℝ _ _ (F (c+r • u)) u) (ball 0 1) volume:=by
  have hFI:=affine_integrable hF c hr
  apply hFI.norm.integrableOn.mono'
  · exact (hFI.aestronglyMeasurable.inner continuous_id.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (show ‖u‖≤1 from (show ‖u‖<1 by simpa using hu).le) (norm_nonneg _)).trans_eq (mul_one _))

lemma radialBallAvg_L1_bound {F H:X d→X d} (hF:Integrable F volume)(hH:Integrable H volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤ r):
    |radialBallAvg F c r-radialBallAvg H c r|≤
      (∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal:=by
  have hr:=ht.trans_le htr
  unfold radialBallAvg
  rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ←integral_sub (radialBallAvg_integrable hF c hr) (radialBallAvg_integrable hH c hr)]
  refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans
    (affine_norm_average_le (hF.sub hH) c ht htr)
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae ((radialBallAvg_integrable hF c hr).sub (radialBallAvg_integrable hH c hr)).norm
    (affine_integrable (hF.sub hH) c hr).norm.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  change ‖@inner ℝ _ _ (F (c+r • u)) u-@inner ℝ _ _ (H (c+r • u)) u‖≤‖F (c+r • u)-H (c+r • u)‖
  rw [←inner_sub_left,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (show ‖u‖≤1 from (show ‖u‖<1 by simpa using hu).le) (norm_nonneg _)).trans_eq (mul_one _))

lemma jointAvgDerivative_L1_bound {F H:X d→X d}(hF:Integrable F volume)(hH:Integrable H volume)
    (z:X d×ℝ){t:ℝ}(ht:0<t)(htr:t≤ z.2):
    ‖jointAvgDerivative F z-jointAvgDerivative H z‖≤
      2*((∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal):=by
  let B:ℝ:=(∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal
  have hB:0≤ B:=div_nonneg (integral_nonneg fun _=>norm_nonneg _) ENNReal.toReal_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [_root_.sub_apply]
  unfold jointAvgDerivative
  simp only [avgDifferential_apply]
  let V:=vectorBallAvg F z.1 z.2-vectorBallAvg H z.1 z.2
  let q:=radialBallAvg F z.1 z.2-radialBallAvg H z.1 z.2
  have he:(@inner ℝ _ _ (vectorBallAvg F z.1 z.2) v.1+radialBallAvg F z.1 z.2*v.2)-
      (@inner ℝ _ _ (vectorBallAvg H z.1 z.2) v.1+radialBallAvg H z.1 z.2*v.2)=
      @inner ℝ _ _ V v.1+q*v.2:=by unfold V q;rw [inner_sub_left];ring
  rw [he,Real.norm_eq_abs]
  have hV:‖V‖≤ B:=vectorBallAvg_L1_bound hF hH z.1 ht htr
  have hq:|q|≤ B:=radialBallAvg_L1_bound hF hH z.1 ht htr
  have h1:|@inner ℝ _ _ V v.1|≤ B*‖v‖:=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hV (norm_fst_le _) (norm_nonneg _) hB)
  have h2:|q*v.2|≤ B*‖v‖:=by
    rw [abs_mul]
    exact mul_le_mul hq (by simpa [Real.norm_eq_abs] using norm_snd_le v) (abs_nonneg _) hB
  exact (abs_add_le _ _).trans (by change _≤2*B*‖v‖;linarith)

/-- The actual weak input gradient gives the genuine center and
radius differential of every positive-radius ball average. The proof
passes true W11 mollifications using uniform L1 sample bounds. -/
theorem actual_ballAvg_joint_derivative {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hW:WeakGradient g F)
    (z:X d×ℝ)(hr:0<z.2):
    HasFDerivAt (fun z:X d×ℝ=>R136.ballAvg g z.1 z.2) (jointAvgDerivative F z) z:=by
  obtain ⟨hs,hi,hFi,hT,hFT⟩:=actual_W11_smooth_L1_approx hg hW
  let t:=z.2/2
  have ht:0<t:=by positivity
  let U:Set (X d×ℝ):={p|t<p.2}
  have hU:IsOpen U:=isOpen_lt continuous_const continuous_snd
  have hz:z∈U:=by change t<z.2;dsimp [t];linarith
  have hder:TendstoUniformlyOn (fun n p=>jointAvgDerivative (gradient (mollification g n)) p)
      (jointAvgDerivative F) atTop U:=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hT':Tendsto (fun n=>2*((∫x,‖gradient (mollification g n) x-F x‖ ∂volume)/
        (volume (ball (0:X d) t)).toReal)) atTop (𝓝 0):=by
      simpa using (hFT.div_const (volume (ball (0:X d) t)).toReal).const_mul 2
    filter_upwards [hT'.eventually (Iio_mem_nhds hε)] with n hn p hp
    rw [dist_eq_norm,norm_sub_rev]
    exact (jointAvgDerivative_L1_bound (hFi n) hW.1 p ht (le_of_lt hp)).trans_lt hn
  have hval:∀p∈U,Tendsto (fun n=>unitAvg (mollification g n) p.1 p.2) atTop (𝓝 (unitAvg g p.1 p.2)):=by
    intro p hp
    have hp':0<p.2:=ht.trans hp
    simp_rw [unitAvg_eq_ballAvg _ _ hp']
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hT':Tendsto (fun n=>(∫x,|mollification g n x-g x| ∂volume)/(volume (ball (0:X d) t)).toReal)
        atTop (𝓝 0):=by simpa using hT.div_const (volume (ball (0:X d) t)).toReal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT'
    · exact fun _=>norm_nonneg _
    · intro n
      have H:=actual_bandValue_L1_bound (hi n) hg ht (J:=Set.Ici t) (fun r hr=>hr) 0 p.1
        (z:=(p.2,0)) ⟨(show t≤ p.2 from (show t<p.2 from hp).le),by simp⟩
      simp only [bandValue,smul_zero,sub_zero,unitAvg_eq_ballAvg _ _ hp'] at H
      simpa only [Real.norm_eq_abs] using H
  have hd:=hasFDerivAt_of_tendstoUniformlyOn hU hder (fun n p _=>smooth_joint_unitAvg_hasFDerivAt (hs n) p) hval hz
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hU.mem_nhds hz)] with p hp
  exact (unitAvg_eq_ballAvg g p.1 (ht.trans hp)).symm

end
end R17

end

/-! ## R17.BVContactMassAC -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Actual output mass which is Lebesgue absolutely continuous can
be paid by any other true BV mass on a measurable region of a.e.
pointwise contact. The comparator itself need not be absolutely
continuous. This is the measure form of the endpoint locality step. -/
theorem actualBV_ac_contact_mass_le {u w:X d→ℝ}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w)(hG:G.mass≪volume)
    {A:Set (X d)}(hA:MeasurableSet A)
    (hContact:∀ᵐ x ∂(volume:Measure (X d)).restrict A,u x=w x):
    G.mass A≤ H.mass A:=by
  let Bad:Set (X d):={x|x∈A ∧ ¬∃ L:ℝ,strongApproxValue u x L∧strongApproxValue w x L}
  have hb:volume Bad=0:=by
    have hNull:(volume:Measure (X d)).restrict A Bad=0:=by
      have hAll:∀ᵐ x ∂(volume:Measure (X d)).restrict A,x∉Bad:=by
        filter_upwards [ae_restrict_of_ae (actualStrongApprox_lebesgue_ae hu),
          ae_restrict_of_ae (actualStrongApprox_lebesgue_ae hw),hContact] with x hx hy he
        intro hb
        exact hb.2 ⟨u x,hx,he.symm ▸ hy⟩
      rw [ae_iff] at hAll
      simpa [Bad] using hAll
    have hE: (volume:Measure (X d)).restrict A Bad=volume Bad:=by
      rw [Measure.restrict_apply' hA,inter_eq_left.mpr (show Bad⊆A from fun _ h=>h.1)]
    rwa [hE] at hNull
  let Z:=toMeasurable volume Bad
  have hZ:MeasurableSet Z:=measurableSet_toMeasurable _ _
  have hZ0:volume Z=0:=by rw [measure_toMeasurable];exact hb
  let C:=A\Z
  have hC:MeasurableSet C:=hA.diff hZ
  have hCG: G.mass.restrict C=H.mass.restrict C:=actualBV_mass_eq_on_strongContact hu hw G H hC (fun x hx=>by
    by_cases h:∃L:ℝ,strongApproxValue u x L∧strongApproxValue w x L
    · exact h
    · exact (hx.2 (subset_toMeasurable volume Bad ⟨hx.1,h⟩)).elim)
  have hGC:G.mass A=G.mass C:=by
    have he:A=ᵐ[G.mass]C:=by
      have hz:∀ᵐ x ∂G.mass,x∉Z:=by
        rw [ae_iff]
        change G.mass {x | ¬ x ∉ Z} = 0
        simpa only [not_not,Set.setOf_mem_eq] using hG hZ0
      filter_upwards [hz] with x hx
      change x∈A ↔ x∈C
      simp [C,hx]
    exact measure_congr he
  have hH:G.mass C=H.mass C:=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hCG
  exact hGC.le.trans (hH.le.trans (measure_mono diff_subset))

end
end R17

end

/-! ## R17.WeakGradientLocality -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

lemma WeakGradient.sub {u w:X d→ℝ}{F H:X d→X d}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (hF:WeakGradient u F)(hH:WeakGradient w H):
    WeakGradient (fun x=>u x-w x) (fun x=>F x-H x):=by
  refine ⟨hF.1.sub hH.1,?_⟩
  intro φ hφ hK v
  have hφ1:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  have hIu:=local_test_product_integrable hu φ hφ1 hK v
  have hIw:=local_test_product_integrable hw φ hφ1 hK v
  have haveF:Integrable (fun x=>@inner ℝ _ _ (F x) v) volume:=by
    have H:Integrable (fun x=>(innerSL ℝ v) (F x)) volume:=(innerSL ℝ v).integrable_comp hF.1
    simpa only [innerSL_apply_apply,real_inner_comm v] using H
  have haveH:Integrable (fun x=>@inner ℝ _ _ (H x) v) volume:=by
    have H':Integrable (fun x=>(innerSL ℝ v) (H x)) volume:=(innerSL ℝ v).integrable_comp hH.1
    simpa only [innerSL_apply_apply,real_inner_comm v] using H'
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hIF:=haveF.bdd_mul (c:=C) hφ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hIH:=haveH.bdd_mul (c:=C) hφ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  change -(∫x,(u x-w x)*fderiv ℝ φ x v ∂volume)=∫x,φ x*@inner ℝ _ _ (F x-H x) v ∂volume
  simp_rw [sub_mul,inner_sub_left,mul_sub]
  rw [integral_sub hIu hIw,integral_sub hIF hIH]
  linarith [hF.2 φ hφ hK v,hH.2 φ hφ hK v]

lemma weakGradient_compact_lipschitz {f:X d→ℝ}{K:ℝ≥0}
    (hf:LipschitzWith K f)(hS:HasCompactSupport f):
    WeakGradient f (gradient f):=by
  have hM:Measurable (gradient f):=(InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  refine ⟨⟨hM.aestronglyMeasurable,(hasFiniteIntegral_norm_iff _).mp (lipschitz_compact_gradient_norm_integrable hf hS).2⟩,?_⟩
  intro φ hφ hK v
  have hφ1:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ1 (by norm_num)
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hf.continuous
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ.continuous
  let B':ℝ≥0:=⟨max B 0,le_max_right _ _⟩
  let C':ℝ≥0:=⟨max C 0,le_max_right _ _⟩
  have hB':∀x,‖f x‖≤ B':=fun x=>(hB x).trans (le_max_left _ _)
  have hC':∀x,‖φ x‖≤ C':=fun x=>(hC x).trans (le_max_left _ _)
  rw [lipschitz_product_IBP hf hL hB' hC' hK v,neg_neg]
  simp_rw [actual_gradient_inner]

/-- Genuine distributional gradient locality on arbitrary measurable
pointwise contact sets, taking the Lebesgue-a.e. meaning of all data. -/
theorem weakGradient_eq_on_contact {u w:X d→ℝ}{F H:X d→X d}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (hF:WeakGradient u F)(hH:WeakGradient w H)
    (hmF:Measurable F)(hmH:Measurable H)
    {A:Set (X d)}(hA:MeasurableSet A)(hContact:∀ᵐ x∂(volume:Measure (X d)).restrict A,u x=w x):
    ∀ᵐ x∂(volume:Measure (X d)).restrict A,F x=H x:=by
  let D:=densityPolar volume (fun x=>F x-H x) (hmF.sub hmH) (hF.sub hu hw hH).1 (hF.sub hu hw hH).2
  have hAC:D.mass≪volume:=withDensity_absolutelyContinuous _ _
  let Z:PolarGradient univ (fun _:X d=>(0:ℝ)):=densityPolar volume (fun _:X d=>0) measurable_const
    (integrable_zero _ _ _) (by intro φ hφ hK v;simp)
  have hC:∀ᵐ x∂(volume:Measure (X d)).restrict A,u x-w x=0:=hContact.mono fun _ hx=>sub_eq_zero.mpr hx
  have H0:=actualBV_ac_contact_mass_le (hu.sub hw) (locallyIntegrable_const 0) D Z hAC hA hC
  have hZ:Z.mass A=0:=by
    change vectorDensity volume (fun _:X d=>(0:X d)) A=0
    simp [vectorDensity]
  rw [hZ] at H0
  have h0:vectorDensity volume (fun x=>F x-H x) A=0:=le_antisymm H0 (zero_le)
  filter_upwards [vectorDensity_zero_ae (hmF.sub hmH) hA h0] with x hx
  exact sub_eq_zero.mp hx

end
end R17

end

/-! ## R17.ActualMaxContactZero -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- True contact gradient zero: the strict-detachment theorem already
proves this for absolutely continuous input variation, avoiding a new
assumed pointwise first-order differentiability theorem. -/
theorem actual_max_contact_gradient_zero {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀x,0≤ g x)
    (hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂volume,actualMaxReal α g x=g x→F x=0∧H x=0:=by
  let U:=actualMaxReal α g
  let G:=densityPolar volume F hmF hF.1 hF.2
  have hGAC:G.mass≪volume:=withDensity_absolutelyContinuous _ _
  let S:=strongContinuityLocus g
  have hS:MeasurableSet S:=strongContinuityLocus_measurable hg
  have hL:∀ᵐ x∂G.mass,strongApproxValue g x (g x):=hGAC.ae_le (actualStrongApprox_lebesgue_ae hg.locallyIntegrable)
  have hSG:∀ᵐ x∂G.mass,x∈S:=hL.mono fun x hx=>⟨g x,hx⟩
  have hR:G.mass.restrict S=G.mass:=Measure.restrict_eq_self_of_ae_mem hSG
  have hStrict:=actual_strongContinuity_strict_contact α hα hg hN G
  rw [show strongContinuityLocus g=S from rfl,hR] at hStrict
  have hGStrict:∀ᵐ x∂G.mass,g x<U x:=by
    filter_upwards [hL,hStrict,hGAC.ae_le (posMax_nonnegative_ae_finite hα.le hg hN)] with x hx hxs hfin
    have he:g x=actualPreciseRep g x:=(strongApproxValue_eq_preciseRep hg x hx).symm
    rw [←he] at hxs
    exact (ENNReal.ofReal_lt_iff_lt_toReal (hN x) hfin).mp hxs
  let A:Set (X d):={x|U x=g x}
  have hA:MeasurableSet A:=measurableSet_eq_fun (actualMaxReal_measurable hα.le g) hm
  have h0:G.mass A=0:=by
    have h:∀ᵐ x∂G.mass,x∉A:=hGStrict.mono fun x hx hy=>(lt_irrefl (g x)) (hy ▸ hx)
    rw [ae_iff] at h
    simp only [not_not,Set.setOf_mem_eq] at h
    exact h
  have hF0:∀ᵐ x∂(volume:Measure (X d)).restrict A,F x=0:=vectorDensity_zero_ae hmF hA h0
  have hFH:=weakGradient_eq_on_contact hUloc hg.locallyIntegrable hH hF hmH hmF hA
    (ae_restrict_of_forall_mem hA (fun x hx=>hx))
  have H':∀ᵐ x∂(volume:Measure (X d)).restrict A,F x=0∧H x=0:=by
    filter_upwards [hF0,hFH] with x hx he
    exact ⟨hx,he.trans hx⟩
  exact (ae_restrict_iff' hA).mp H'

end
end R17

end

/-! ## R17.ActualSmallCubeLocal -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- If the radius does not exceed r/(1+α), every ball sampled
from an interior point of Q(c,r) stays inside 2Q. -/
lemma smallBand_cube_sample_subset {c x:X d}{r t α:ℝ}(hα:0≤α)
    (ht:(1+α)*t≤ r)(hx:x∈openCube c r)
    {z:ℝ×X d}(hz:z∈bandParam (Ioc 0 t) α):
    ball (x-z.1 • z.2) z.1⊆closedCube c (2*r):=by
  intro y hy
  have hs:0<z.1:=hz.1.1
  have hs':z.1≤ t:=hz.1.2
  have hb:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
  have hc:dist (x-z.1 • z.2) x≤α*z.1:=by
    rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hs.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hb hs.le
  intro i
  have h1:‖y-(x-z.1 • z.2)‖<z.1:=by
    change dist y (x-z.1 • z.2) < z.1 at hy
    simpa only [dist_eq_norm] using hy
  have h2:‖(x-z.1 • z.2)-x‖≤α*z.1:=by simpa only [dist_eq_norm] using hc
  have h3:|y i-(x-z.1 • z.2) i|≤‖y-(x-z.1 • z.2)‖:=by
    simpa [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-(x-z.1 • z.2)) i
  have h4:|(x-z.1 • z.2) i-x i|≤‖(x-z.1 • z.2)-x‖:=by
    simpa [PiLp.sub_apply,Real.norm_eq_abs,abs_mul] using PiLp.norm_apply_le ((x-z.1 • z.2)-x) i
  have h5:=hx i
  have H:=abs_add_le (y i-(x-z.1 • z.2) i) ((x-z.1 • z.2) i-x i+(x i-c i))
  have HH:=abs_add_le ((x-z.1 • z.2) i-x i) (x i-c i)
  rw [show y i-(x-z.1 • z.2) i+((x-z.1 • z.2) i-x i+(x i-c i))=y i-c i by ring] at H
  have h6:(1+α)*z.1≤(1+α)*t:=mul_le_mul_of_nonneg_left hs' (by linarith)
  linarith

/-- Local signed suprema agree up to the subtracted mean, whenever their
true absolute maximal functions are finite. All allowed balls are kept. -/
theorem actual_smallBand_cube_cutoff_eq {g:X d→ℝ}(hg:Integrable g volume)
    (c:X d){r t α:ℝ}(hr:0<r)(ht:0<t)(hα:0≤α)(htr:(1+α)*t≤ r)
    (m:ℝ):
    let w:=fun x=>cubeCutoff c r x*(g x-m)
    ∀ᵐ x ∂(volume:Measure (X d)).restrict (openCube c r),
      signedBand (Ioc 0 t) α g x-signedBand (Ioc 0 t) α w x=m:=by
  let v:=fun x=>g x-m
  let φ:=cubeCutoff c r
  let w:=fun x=>φ x*v x
  let I:=Ioc (0:ℝ) t
  have hv:LocallyIntegrable v volume:=datum_sub_const_locallyIntegrable hg.locallyIntegrable m
  have hw:Integrable w volume:=compact_cutoff_integrable hv (cubeCutoff_smooth c r).continuous
    (cubeCutoff_compact c hr)
  have hFinite(q:X d→ℝ)(hq:Integrable q volume):
      ∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal |q y|) x≠⊤:=
    R136.apertureMax_ae_finite (by
      have H:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
      omega) hα _ (by
        rw [←ofReal_integral_eq_lintegral_ofReal hq.abs (Eventually.of_forall fun _=>abs_nonneg _)]
        exact ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem (μ:=volume) (openCube_measurable c r),
    ae_restrict_of_ae (hFinite g hg),ae_restrict_of_ae (hFinite w hw)] with x hx hMg hMw
  have hV(z:ℝ×X d)(hz:z∈bandParam I α):bandValue g x z=bandValue w x z+m:=by
    have hs:0<z.1:=hz.1.1
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ hs,unitAvg_eq_ballAvg _ _ hs]
    have he:R136.ballAvg w (x-z.1 • z.2) z.1=R136.ballAvg v (x-z.1 • z.2) z.1:=by
      unfold R136.ballAvg
      congr 1
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      unfold w φ
      rw [cubeCutoff_one c hr (smallBand_cube_sample_subset hα htr hx hz hy),one_mul]
    rw [he,ballAvg_sub_const hg.locallyIntegrable _ hs m]
    ring
  have hB(q:X d→ℝ)(hq:Integrable q volume)(hMq:R136.posMax α (fun y=>ENNReal.ofReal |q y|) x≠⊤):
      BddAbove (bandValue q x '' bandParam I α):=by
    refine ⟨maxReal α (fun y=>|q y|) x,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (signed_bandValue_abs_le_posMax (I:=I) hq (fun r hr=>hr.1) x hz hMq)).2
  have hIn:I.Nonempty:=⟨t,ht,le_rfl⟩
  have hSup: signedBand I α g x=signedBand I α w x+m:=by
    unfold signedBand
    apply le_antisymm
    · apply csSup_le ((bandParam_nonempty (d:=d) hIn hα).image _)
      rintro _ ⟨z,hz,rfl⟩
      rw [hV z hz]
      exact add_le_add_left (le_csSup (hB w hw hMw) ⟨z,hz,rfl⟩) m
    · apply (le_sub_iff_add_le).mp
      apply csSup_le ((bandParam_nonempty (d:=d) hIn hα).image _)
      rintro _ ⟨z,hz,rfl⟩
      apply (le_sub_iff_add_le).mpr
      rw [←hV z hz]
      exact le_csSup (hB g hg hMg) ⟨z,hz,rfl⟩
  linarith

/-- True localized ball estimate for every sufficiently small cutoff t.
The coefficient is uniform in t, the ball and the datum. The outer
cube is exactly 3Q, so this is not a global mass estimate. -/
theorem actual_smallBand_cube_local_BV (hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃C:ℝ,0<C ∧∀α:ℝ,a≤α→α≤ A→∀t:ℝ,0<t→∀g:X d→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,∀K:PolarGradient univ (signedBand (Ioc 0 t) α g),
    ∀c:X d,∀r:ℝ,0<r→(1+A)*t≤ r→
      K.mass (openCube c r)≤ ENNReal.ofReal C*G.mass (openCube c (3*r)):=by
  obtain ⟨C,hC,HC⟩:=actual_signed_halfBands_BV d hd a A ha hA
  let D:=3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)
  have hCut:=annularCutoffC_pos
  have hD:0<D:=by unfold D;positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro α haα hαA t ht g hg G K c r hr htr
  have hα:0≤α:=ha.le.trans haα
  obtain ⟨hUloc,U,hU⟩:=HC α haα hαA t ht g hg G _ (Or.inl rfl)
  have hUeq:K.mass=U.mass:=polarGradient_mass_unique K U
  let m:=realCubeMean g c ((11/4)*r)
  let w:=fun x=>cubeCutoff c r x*(g x-m)
  obtain ⟨hw,W,hW⟩:=actual_mean_cube_cutoff_budget hg.locallyIntegrable G c hr
  obtain ⟨hVloc,V,hV⟩:=HC α haα hαA t ht w hw W _ (Or.inl rfl)
  have htr':(1+α)*t≤ r:= (mul_le_mul_of_nonneg_right (by linarith:1+α≤1+A) ht.le).trans htr
  have he:=actual_smallBand_cube_cutoff_eq hg c hr ht hα htr' m
  have hMass:=actualBV_mass_eq_on_open_const_difference hUloc hVloc K V (openCube_isOpen c r) he
  have hM:K.mass (openCube c r)=V.mass (openCube c r):=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hMass
  calc
    _=V.mass (openCube c r):=hM
    _≤ V.mass univ:=measure_mono (subset_univ _)
    _≤ ENNReal.ofReal C*W.mass univ:=hV
    _≤ ENNReal.ofReal C*(ENNReal.ofReal D*G.mass (openCube c (3*r))):=mul_le_mul_right hW _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]

/-- Exact source small-radius threshold and triple-cube variation.
Here openCube c r has side length 2r, so the upper-radius hypothesis is
t≤ c₀ℓ(Q), c₀=(4 max(1,A))⁻¹, with no dimension-dependent shrinkage. -/
theorem actual_smallBand_source_local_BV (hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃C:ℝ,0<C ∧∀α:ℝ,a≤α→α≤ A→∀t:ℝ,0<t→∀g:X d→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,∀K:PolarGradient univ (signedBand (Ioc 0 t) α g),
    ∀c:X d,∀r:ℝ,0<r→t≤(4*max 1 A)⁻¹*(2*r)→
      K.mass (openCube c r)≤ ENNReal.ofReal C*G.mass (openCube c (3*r)):=by
  obtain ⟨C,hC,H⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  refine ⟨C,hC,?_⟩
  intro α hα hαA t ht g hg G K c r hr htr
  apply H α hα hαA t ht g hg G K c r hr
  have hM:0< max 1 A:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1:(1+A)*t≤2*max 1 A*t:=mul_le_mul_of_nonneg_right (by linarith [le_max_left (1:ℝ) A,le_max_right (1:ℝ) A]) ht.le
  have h2:4*max 1 A*t≤2*r:=by
    have HH:=mul_le_mul_of_nonneg_left htr (show 0≤4*max 1 A by positivity)
    convert HH using 1
    field_simp
  linarith
end
end R17

end

/-! ## R17.ActualTailBandContact -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

/-- A genuine maximizing small ball is still available in the signed
small-radius supremum. Equality holds at any finite maximal point,
with the exact same radius and center, no limiting selection. -/
lemma actual_max_smallBand_contact {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤ g x)
    {α t r:ℝ}(hα:0≤α)(ht:0<t)(hr:0<r)(hrt:r≤ t)(x z:X d)(hz:‖z‖≤1)
    (hFin:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)
    (hMax:ballAvg g (x+(α*r) • z) r=actualMaxReal α g x):
    signedBand (Ioc 0 t) α g x=actualMaxReal α g x:=by
  have hF:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤:=by
    simpa only [abs_of_nonneg (hN _)] using hFin
  have habs:=signedBand_abs_le_max (I:=Ioc 0 t) hg (fun r hr=>hr.1) (show (Ioc (0:ℝ) t).Nonempty from ⟨t,ht,le_rfl⟩) hα x hF
  have hAbsEq:maxReal α (fun y=>|g y|) x=actualMaxReal α g x:=by
    unfold maxReal actualMaxReal
    simp only [abs_of_nonneg (hN _)]
  rw [hAbsEq] at habs
  apply le_antisymm ((le_abs_self _).trans habs)
  let p:ℝ×X d:=(r,-(α • z))
  have hp:p∈bandParam (Ioc 0 t) α:=by
    refine ⟨⟨hr,hrt⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖-(α • z)‖≤α
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hz hα).trans_eq (mul_one _)
  have hB:BddAbove (bandValue g x '' bandParam (Ioc 0 t) α):=by
    refine ⟨actualMaxReal α g x,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    have H:=signed_bandValue_abs_le_posMax (I:=Ioc 0 t) hg (fun r hr=>hr.1) x hq hF
    rw [hAbsEq] at H
    exact (le_abs_self _).trans H
  have he:bandValue g x p=actualMaxReal α g x:=by
    unfold bandValue p
    rw [unitAvg_eq_ballAvg _ _ hr]
    -- rewrite exactly the chosen ball
    change ballAvg g (x-r • -(α • z)) r=actualMaxReal α g x
    rw [show x-r • -(α • z)=x+(α*r) • z by rw [smul_neg,sub_neg_eq_add,smul_smul,mul_comm]]
    exact hMax
  unfold signedBand
  rw [←he]
  exact le_csSup hB ⟨p,hp,rfl⟩

lemma actual_ballAvg_input_L1_bound {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤ g x)
    (c:X d){r:ℝ}(hr:0<r):
    ballAvg g c r≤(∫x,g x)/((volume (ball (0:X d) 1)).toReal*r^d):=by
  unfold ballAvg
  rw [volume_ball_scale c hr,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _),mul_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact setIntegral_le_integral hg (Eventually.of_forall hN)

/-- Intermediary a.e. data supplied by the actual maximizing-sample
derivative theorem. It records a real maximizing ball and its
differential, not the desired tail inequality. -/
def ActualTailMaximizerData (α:ℝ)(g:X d→ℝ)(H:X d→X d):Prop:=
  ∀ᵐ x ∂(volume:Measure (X d)),
    H x=0 ∨ ∃r:ℝ,0<r ∧∃z:X d,‖z‖≤1 ∧
      (ballAvg g (x+(α*r) • z) r=actualMaxReal α g x) ∧
      (∀s:ℝ,0<s→∀w:X d,‖w‖≤1→ballAvg g (x+(α*s) • w) s≤ ballAvg g (x+(α*r) • z) r) ∧
      ∃q:ℝ,HasFDerivAt (fun v:X d×ℝ=>ballAvg g v.1 v.2) (avgDifferential (H x) q) (x+(α*r) • z,r)

lemma actual_tail_large_pair_bound {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤ g x)
    {a α r t:ℝ}(ha:0<a)(hα:a≤α)(ht:0<t)(hr:t≤ r)
    (x z p:X d)(hB:‖p‖≤(d:ℝ)/(α*r)*ballAvg g (x+(α*r) • z) r):
    ‖p‖≤((d:ℝ)/(a*(volume (ball (0:X d) 1)).toReal))*(∫x,g x)/t^(d+1):=by
  have hα':0<α:=ha.trans_le hα
  have hr':0<r:=ht.trans_le hr
  have hω:=unitVolume_real_pos d
  have hI:0≤∫x,g x:=integral_nonneg hN
  refine hB.trans ?_
  calc
    _≤(d:ℝ)/(α*r)*((∫x,g x)/((volume (ball (0:X d) 1)).toReal*r^d)):=
      mul_le_mul_of_nonneg_left (actual_ballAvg_input_L1_bound hg hN _ hr') (by positivity)
    _=((d:ℝ)/(α*(volume (ball (0:X d) 1)).toReal))*(∫x,g x)/r^(d+1):=by
      rw [pow_succ]
      field_simp [hω.ne',hα'.ne',hr'.ne']
      <;> ring <;> simp
    _≤((d:ℝ)/(a*(volume (ball (0:X d) 1)).toReal))*(∫x,g x)/t^(d+1):=by
      have H:(d:ℝ)/(α*(volume (ball (0:X d) 1)).toReal)≤(d:ℝ)/(a*(volume (ball (0:X d) 1)).toReal):=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha hω) (mul_le_mul_of_nonneg_right hα hω.le)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H hI) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht.le hr _))

end
end R17

end

/-! ## R17.ActualMaximizingPair -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

lemma offset_admissible {α r:ℝ}(hα:0≤α)(hr:0<r){z:X d}(hz:‖z‖≤1):
    ‖(α*r) • z‖≤α*r:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα hr.le)]
  simpa using mul_le_mul_of_nonneg_left hz (mul_nonneg hα hr.le)

lemma offset_unit_repr {α r:ℝ}(hα:0<α)(hr:0<r){v:X d}(hv:‖v‖≤α*r):
    ∃z:X d,‖z‖≤1 ∧ (α*r) • z=v:=by
  have hP:=mul_pos hα hr
  refine ⟨(α*r)⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hP]
    exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hP.le)).trans_eq (inv_mul_cancel₀ hP.ne')
  · rw [smul_smul,mul_inv_cancel₀ hP.ne',one_smul]

lemma actual_sample_le_max {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α r:ℝ}(hα:0≤α)(hr:0<r)(x z:X d)(hz:‖z‖≤1)
    (hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    ballAvg g (x+(α*r) • z) r≤ actualMaxReal α g x:=by
  have H:=posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) hr
    (show dist (x+(α*r) • z) x≤α*r from by rw [dist_eq_norm,add_sub_cancel_left];exact offset_admissible hα hr hz)
  rw [posBallAvg_real hg hN _ hr] at H
  have h0:0≤ ballAvg g (x+(α*r) • z) r:=div_nonneg (integral_nonneg hN) ENNReal.toReal_nonneg
  simpa only [actualMaxReal,ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono hFin H

theorem strict_actual_maximizing_pair {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀y,0≤ g y)(hF:WeakGradient g F)
    {α:ℝ}(hα:0<α)(x:X d)(hL:strongApproxValue g x (g x))
    (hStrict:g x<actualMaxReal α g x):
    ∃r:ℝ,0<r ∧∃z:X d,‖z‖≤1 ∧
      ballAvg g (x+(α*r) • z) r=actualMaxReal α g x:=by
  let U:=actualMaxReal α g x
  have hU:0<U:=(hN x).trans_lt hStrict
  have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=(strong_input_max_finite hα.le hm hg hN hL).1
  have hStrict':ENNReal.ofReal (g x)<posMax α (fun y=>ENNReal.ofReal (g y)) x:=
    (ENNReal.ofReal_lt_iff_lt_toReal (hN x) hFin).mpr hStrict
  obtain ⟨k,hk⟩:=strict_contact_large_radius hα.le hm hg hN hL hStrict'
  let t:=R136.dyadicRadius k
  have ht:0<t:=R136.dyadicRadius_pos k
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  let M:ℝ:=∫y,g y
  have hM:0≤ M:=integral_nonneg hN
  let R:=max (max t 1) (M/(ω*(U/2))+1)
  have htR:t≤ R:=(le_max_left _ _).trans (le_max_left _ _)
  have hR1:1≤ R:=(le_max_right _ _).trans (le_max_left _ _)
  have hRpos:0<R:=ht.trans_le htR
  have hRtail:M/(ω*(U/2))<R:=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hTail(s:ℝ)(hs:R<s)(v:X d):ballAvg g (x+v) s<U/2:=by
    have hs':0<s:=hRpos.trans hs
    have hd:0<d:=by simpa using Fintype.card_pos (α:=Fin d)
    have hpow:s≤ s^d:=by
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ']
      exact le_mul_of_one_le_right hs'.le (one_le_pow₀ (hR1.trans hs.le))
    have hB:=actual_ballAvg_input_L1_bound hg hN (x+v) hs'
    refine hB.trans_lt ?_
    change M/(ω*s^d)<U/2
    apply (div_lt_iff₀ (mul_pos hω (pow_pos hs' _))).mpr
    have h:= (div_lt_iff₀ (mul_pos hω (half_pos hU))).mp (hRtail.trans hs)
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hω.le (half_pos hU).le)]
  let K:Set (ℝ×X d):=Icc t R ×ˢ closedBall 0 1
  have hK:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKn:K.Nonempty:=⟨(t,0),⟨⟨le_rfl,htR⟩,by simp⟩⟩
  let f:ℝ×X d→ℝ:=fun p=>ballAvg g (x+(α*p.1) • p.2) p.1
  have hC:ContinuousOn f K:=by
    intro p hp
    have hpR:0<p.1:=ht.trans_le hp.1.1
    have hc:Continuous (fun p:ℝ×X d=>(x+(α*p.1) • p.2,p.1)):=(continuous_const.add ((continuous_const.mul continuous_fst).smul continuous_snd)).prodMk continuous_fst
    have HF:ContinuousAt (fun z:X d×ℝ=>ballAvg g z.1 z.2) (x+(α*p.1) • p.2,p.1):=(actual_ballAvg_joint_derivative hg hF _ hpR).continuousAt
    change ContinuousWithinAt ((fun z:X d×ℝ=>ballAvg g z.1 z.2) ∘ (fun p:ℝ×X d=>(x+(α*p.1) • p.2,p.1))) K p
    exact (ContinuousAt.comp_of_eq (f:=fun p:ℝ×X d=>(x+(α*p.1) • p.2,p.1)) (x:=p) HF hc.continuousAt rfl).continuousWithinAt
  obtain ⟨p,hp,hpMax⟩:=hK.exists_isMaxOn hKn hC
  have hpr:0<p.1:=ht.trans_le hp.1.1
  have hpz:‖p.2‖≤1:=by simpa using hp.2
  have hLmax:largeMax α t g x≤ max (f p) (U/2):=by
    unfold largeMax
    apply csSup_le (largeMax_nonempty hα.le ht g x)
    rintro _ ⟨s,v,hs,hv,rfl⟩
    have hs':0<s:=ht.trans_le hs
    by_cases hsr:s≤ R
    · obtain ⟨z,hz,he⟩:=offset_unit_repr hα hs' hv
      have hP:(s,z)∈K:=⟨⟨hs,hsr⟩,by simpa using hz⟩
      have H:=hpMax hP
      change ballAvg g (x+(α*s) • z) s≤ f p at H
      rw [he] at H
      exact H.trans (le_max_left _ _)
    · exact (hTail s (lt_of_not_ge hsr) v).le.trans (le_max_right _ _)
  have hUP:U≤ f p:=(le_max_iff.mp (show U≤ max (f p) (U/2) from hk.trans_le hLmax)).resolve_right (by linarith)
  refine ⟨p.1,hpr,p.2,hpz,le_antisymm ?_ hUP⟩
  exact actual_sample_le_max hg hN hα.le hpr x p.2 hpz hFin

end
end R17

end

/-! ## R17.ActualLargeContactGradient -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

lemma large_contact_gradient {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hN:∀y,0≤ g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂(volume:Measure (X d)),∀ k:ℕ,
      actualMaxReal α g x=largeMax α (R136.dyadicRadius k) g x →
      DifferentiableAt ℝ (largeMax α (R136.dyadicRadius k) g) x ∧
      H x=gradient (largeMax α (R136.dyadicRadius k) g) x:=by
  let G:=densityPolar volume F hmF hF.1 hF.2
  apply ae_all_iff.mpr
  intro k
  let t:=R136.dyadicRadius k
  let L:=largeMax α t g
  have ht:0<t:=R136.dyadicRadius_pos _
  have hL:=largeMax_lipschitz ht hα.le hg G
  have hOne(m:ℕ):∀ᵐx∂(volume:Measure (X d)),x∈ball (0:X d) ((m:ℝ)+1)→
      actualMaxReal α g x=L x→H x=gradient L x:=by
    obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:X d) ((m:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
    let B:ℝ:=(∫y,|g y|)/(volume (ball (0:X d) t)).toReal
    have hB:0≤ B:=by positivity
    let w:=fun x=>φ x*L x
    have hw:=lipschitz_product_bounded hC hL zero_le_one hB
      (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2)
      (largeMax_uniform_bound ht hα.le hg hN)
    have hwK:HasCompactSupport w:=hK.mul_right
    have hwW:=weakGradient_compact_lipschitz hw hwK
    let A:Set (X d):={x|actualMaxReal α g x=L x} ∩ ball 0 ((m:ℝ)+1)
    have hA:MeasurableSet A:=(measurableSet_eq_fun (actualMaxReal_measurable hα.le g) hL.continuous.measurable).inter measurableSet_ball
    have he(x:X d)(hx:x∈ball (0:X d) ((m:ℝ)+1)):w x=L x:=by
      unfold w
      rw [hOne x (ball_subset_closedBall hx),one_mul]
    have HC:=weakGradient_eq_on_contact hUloc (hw.continuous.integrable_of_hasCompactSupport hwK).locallyIntegrable
      hH hwW hmH (show Measurable (gradient w) from (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ w)) hA
      (ae_restrict_of_forall_mem hA fun x hx=>hx.1.trans (he x hx.2).symm)
    filter_upwards [(ae_restrict_iff' hA).mp HC] with x hx hxB hxC
    have hF:=hx ⟨hxC,hxB⟩
    have hEq:w=ᶠ[𝓝 x] L:=Filter.Eventually.mono (isOpen_ball.mem_nhds hxB) (fun y hy=>he y hy)
    have hg':gradient w x=gradient L x:=by
      unfold gradient
      rw [hEq.fderiv_eq]
    exact hF.trans hg'
  filter_upwards [ae_all_iff.mpr hOne,hL.ae_differentiableAt (μ:=volume)] with x hx hD hEq
  refine ⟨hD,?_⟩
  obtain ⟨m,hm⟩:=exists_nat_gt ‖x‖
  exact hx m (by rw [mem_ball,dist_zero_right];linarith) hEq

lemma largeMax_mono_threshold {α s t:ℝ}(hα:0≤α)(ht:0<t)(hts:t≤ s)
    {g:X d→ℝ}(hg:Integrable g volume)(x:X d):largeMax α s g x≤ largeMax α t g x:=by
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα (ht.trans_le hts) g x)
  rintro _ ⟨r,v,hr,hv,rfl⟩
  exact le_csSup (largeMax_bdd ht α hg x) ⟨r,v,hts.trans hr,hv,rfl⟩

lemma fderiv_sample_eq_of_largeContact {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)
    {α t r:ℝ}(ht:0<t)(htr:t≤ r)(x z:X d)
    (hz:‖(α*r) • z‖≤α*r)
    (hd:DifferentiableAt ℝ (largeMax α t g) x)
    (hE:largeMax α t g x=ballAvg g (x+(α*r) • z) r):
    gradient (largeMax α t g) x=vectorBallAvg F (x+(α*r) • z) r:=by
  let c:=(α*r) • z
  let w:X d→ℝ:=fun y=>ballAvg g (y+c) r
  let L:=largeMax α t g
  let v:=vectorBallAvg F (x+c) r
  let e:X d→L[ℝ](X d×ℝ):=(ContinuousLinearMap.id ℝ (X d)).prod (0:X d→L[ℝ]ℝ)
  have hA:HasFDerivAt (fun y:X d=>(y+c,r)) e x:=by
    have h1 : HasFDerivAt (fun y:X d => y+c) (ContinuousLinearMap.id ℝ (X d)) x := (hasFDerivAt_id x).add_const c
    have h2 : HasFDerivAt (fun _ : X d => r) (0:X d→L[ℝ]ℝ) x := hasFDerivAt_const r x
    have H := h1.prodMk h2
    change HasFDerivAt (fun y:X d => (y+c,r)) e x at H
    exact H
  have hW:HasFDerivAt w ((jointAvgDerivative F (x+c,r)).comp e) x:=by
    have H:=actual_ballAvg_joint_derivative hg hF (x+c,r) (ht.trans_le htr)
    exact H.comp x hA
  have hL:HasFDerivAt L (fderiv ℝ L x) x:=hd.hasFDerivAt
  have hMin:IsLocalMin (fun y=>L y-w y) x:=by
    apply Filter.Eventually.of_forall
    intro y
    change L x-w x≤ L y-w y
    have hE':L x=w x:=hE
    have hB:w y≤ L y:=largeMax_ge_avg ht hg y c htr hz
    rw [hE',sub_self]
    exact sub_nonneg.mpr hB
  have h0:=hMin.hasFDerivAt_eq_zero (hL.sub hW)
  have hEq:fderiv ℝ L x=(jointAvgDerivative F (x+c,r)).comp e:=sub_eq_zero.mp h0
  apply (InnerProductSpace.toDual ℝ (X d)).injective
  rw [gradient,LinearIsometryEquiv.apply_symm_apply,hEq]
  ext u
  change (jointAvgDerivative F (x+c,r)) (u,0)=@inner ℝ _ _ v u
  simp [jointAvgDerivative,avgDifferential_apply,v]

end
end R17

end

/-! ## R17.ActualMaxDerivativeSelection -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Genuine pointwise maximizing-sample theorem, simultaneously for EVERY
maximizing positive ball. No measurable optimizer or uniqueness required. -/
theorem actual_max_every_pair_gradient {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hN:∀y,0≤ g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂(volume:Measure (X d)),∀ r:ℝ,0<r→∀ z:X d,‖z‖≤1→
      ballAvg g (x+(α*r) • z) r=actualMaxReal α g x→
      H x=vectorBallAvg F (x+(α*r) • z) r:=by
  filter_upwards [large_contact_gradient hg hN hF hmF hα hUloc hH hmH,
    posMax_nonnegative_ae_finite hα.le hg hN] with x hx hFin r hr z hz hMax
  obtain ⟨k,hk⟩:=(R136.dyadicRadius_tends.eventually (Iio_mem_nhds hr)).exists
  have ht:=R136.dyadicRadius_pos k
  have hZ:=offset_admissible hα.le hr hz
  have hL:actualMaxReal α g x=largeMax α (R136.dyadicRadius k) g x:=by
    apply le_antisymm
    · rw [←hMax];exact largeMax_ge_avg ht hg x _ hk.le hZ
    · exact largeMax_le_posMax ht hα.le hg hN x hFin
  exact (hx k hL).2.trans (fderiv_sample_eq_of_largeContact hg hF ht hk.le x z hZ
    (hx k hL).1 (hL.symm.trans hMax.symm))

theorem actual_max_gradient_selection {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀y,0≤ g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ActualTailMaximizerData α g H:=by
  filter_upwards [actual_max_every_pair_gradient hg hN hF hmF hα hUloc hH hmH,
    actual_max_contact_gradient_zero hg hm hN hF hmF hα hUloc hH hmH,
    actualStrongApprox_lebesgue_ae hg.locallyIntegrable,
    posMax_nonnegative_ae_finite hα.le hg hN,posMax_ge_input_ae hg hN hα.le] with x hPair hZero hStrong hFin hLower
  by_cases he:actualMaxReal α g x=g x
  · exact Or.inl (hZero he).2
  · have hLower':g x≤ actualMaxReal α g x:=by
      simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN x)] using ENNReal.toReal_mono hFin hLower
    obtain ⟨r,hr,z,hz,hMax⟩:=strict_actual_maximizing_pair hg hm hN hF hα x hStrong
      (hLower'.lt_of_ne (Ne.symm he))
    have hVec:=hPair r hr z hz hMax
    refine Or.inr ⟨r,hr,z,hz,hMax,?_,radialBallAvg F (x+(α*r) • z) r,?_⟩
    · intro s hs w hw
      rw [hMax]
      exact actual_sample_le_max hg hN hα.le hs x w hw hFin
    · rw [hVec]
      change HasFDerivAt (fun v:X d×ℝ=>ballAvg g v.1 v.2) (jointAvgDerivative F (x+(α*r) • z,r)) (x+(α*r) • z,r)
      exact actual_ballAvg_joint_derivative hg hF (x+(α*r) • z,r) hr

end
end R17

end

/-! ## R17.TailAnnuliGeometry -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}[Nonempty (Fin d)]

def dyadicTailRadius (R:ℝ)(m:ℕ):ℝ:=(2:ℝ)^m*R
def tailAnnulus (R:ℝ)(m:ℕ):Set (X d):={x|dyadicTailRadius R m≤‖x‖ ∧ ‖x‖≤2*dyadicTailRadius R m}
def tailOuterAnnulus (R:ℝ)(m:ℕ):Set (X d):={x|dyadicTailRadius R m/2<‖x‖ ∧ ‖x‖<4*dyadicTailRadius R m}

lemma tailAnnulus_compact (R:ℝ)(m:ℕ):IsCompact (tailAnnulus (d:=d) R m):=by
  have hC:IsClosed (tailAnnulus (d:=d) R m):=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0:X d) (2*dyadicTailRadius R m)).of_isClosed_subset hC
    (fun x hx=>by simpa [mem_closedBall,dist_zero_right] using hx.2)

lemma tailOuterAnnulus_open (R:ℝ)(m:ℕ):IsOpen (tailOuterAnnulus (d:=d) R m):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma dyadicTailRadius_pos {R:ℝ}(hR:0<R)(m:ℕ):0<dyadicTailRadius R m:=by unfold dyadicTailRadius;positivity

lemma tailAnnulus_covers {R:ℝ}(hR:0<R):{x:X d|R<‖x‖}⊆⋃m:ℕ,tailAnnulus R m:=by
  intro x hx
  change R<‖x‖ at hx
  have hT:Tendsto (fun m:ℕ=>dyadicTailRadius R m) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).atTop_mul_const hR
  have hExists:∃m:ℕ,‖x‖≤ dyadicTailRadius R m:=(hT.eventually_ge_atTop ‖x‖).exists
  let k:=Nat.find hExists
  have hk:‖x‖≤ dyadicTailRadius R k:=Nat.find_spec hExists
  have hkpos:0<k:=by
    by_contra hn
    have hz:k=0:=by omega
    have H:=hx
    rw [hz,dyadicTailRadius,pow_zero,one_mul] at hk
    linarith
  let m:=k-1
  have hm:m<k:=by unfold m;omega
  have h1:dyadicTailRadius R m≤‖x‖:=le_of_lt (lt_of_not_ge (Nat.find_min hExists hm))
  have h2:dyadicTailRadius R k=2*dyadicTailRadius R m:=by
    unfold dyadicTailRadius
    rw [show k=m+1 by unfold m;omega,pow_succ]
    ring
  exact mem_iUnion.mpr ⟨m,h1,hk.trans_eq h2⟩

/-- The actual compact annulus mesh triple neighborhoods stay in one
slightly larger annulus, with a strictly positive margin. -/
lemma tailAnnulus_buffer {R:ℝ}(hR:0<R)(m:ℕ):
    cthickening (dyadicTailRadius R m/4) (tailAnnulus (d:=d) R m)⊆tailOuterAnnulus R m:=by
  let r:=dyadicTailRadius R m
  have hr:0<r:=dyadicTailRadius_pos hR m
  intro x hx
  have hNear:x∈thickening (r/3) (tailAnnulus (d:=d) R m):=
    cthickening_subset_thickening' (by positivity:0<r/3) (by linarith:r/4<r/3) _ hx
  obtain ⟨y,hy,hd⟩:=mem_thickening_iff.mp hNear
  have hN1:‖x‖≤‖y‖+dist x y:=by
    rw [dist_eq_norm]
    have H:=norm_add_le (x-y) y
    rw [sub_add_cancel] at H
    linarith
  have hN2:‖y‖≤‖x‖+dist x y:=by
    rw [dist_comm,dist_eq_norm]
    have H:=norm_add_le (y-x) x
    rw [sub_add_cancel] at H
    linarith
  change r≤‖y‖∧‖y‖≤2*r at hy
  change r/2<‖x‖∧‖x‖<4*r
  exact ⟨by linarith [hy.1,hd],by linarith [hy.2,hd]⟩

lemma tailOuterAnnulus_subset {R:ℝ}(hR:0<R)(m:ℕ):tailOuterAnnulus (d:=d) R m⊆{x|R/2<‖x‖}:=by
  intro x hx
  have H:R≤ dyadicTailRadius R m:=by unfold dyadicTailRadius;exact le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num:1≤(2:ℝ)))
  change R/2<‖x‖
  linarith [hx.1]

lemma tailOuterAnnulus_overlap_order {R:ℝ}(hR:0<R){m n:ℕ}{x:X d}
    (hm:x∈tailOuterAnnulus R m)(hn:x∈tailOuterAnnulus R n)(hmn:m≤ n):n < m+3:=by
  by_contra h
  push_neg at h
  have H:dyadicTailRadius R (m+3)≤ dyadicTailRadius R n:=by
    unfold dyadicTailRadius
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) h) hR.le
  have he:dyadicTailRadius R (m+3)=8*dyadicTailRadius R m:=by unfold dyadicTailRadius;rw [pow_add];norm_num;ring
  rw [he] at H
  linarith [hm.2,hn.1]

/-- Bounded overlap over all dyadic annuli: at each point at most
three of the enlarged annuli are present, all outside radius R/2. -/
theorem tailOuterAnnuli_measure_sum (μ:Measure (X d)){R:ℝ}(hR:0<R):
    ∑'m:ℕ,μ (tailOuterAnnulus R m)≤(3:ℝ≥0∞)*μ {x|R/2<‖x‖}:=by
  let f:=fun m:ℕ=>(tailOuterAnnulus (d:=d) R m).indicator (fun _=>(1:ℝ≥0∞))
  have hM(m:ℕ):Measurable (f m):=measurable_const.indicator (tailOuterAnnulus_open R m).measurableSet
  have he(m:ℕ):μ (tailOuterAnnulus R m)=∫⁻x,f m x ∂μ:=by
    unfold f
    rw [lintegral_indicator (tailOuterAnnulus_open R m).measurableSet,setLIntegral_const,one_mul]
  simp_rw [he]
  rw [←lintegral_tsum (fun m=>(hM m).aemeasurable)]
  let O:Set (X d):={x|R/2<‖x‖}
  have hO:MeasurableSet O:=(isOpen_lt continuous_const continuous_norm).measurableSet
  calc
    _≤∫⁻ x,O.indicator (fun _=>(3:ℝ≥0∞)) x ∂μ:=by
      apply lintegral_mono
      intro x
      change (∑'m:ℕ,f m x)≤ _
      by_cases hE:∃m:ℕ,x∈tailOuterAnnulus R m
      · let m:=Nat.find hE
        have hm:=Nat.find_spec hE
        have hxO:x∈O:=tailOuterAnnulus_subset hR m hm
        rw [indicator_of_mem hxO]
        have hS:∀n:ℕ,n∉Finset.Ico m (m+3)→f n x=0:=by
          intro n hn
          apply indicator_of_notMem
          intro h
          apply hn
          apply Finset.mem_Ico.mpr
          have hmn:m≤ n:=Nat.find_min' hE h
          exact ⟨hmn,tailOuterAnnulus_overlap_order hR hm h hmn⟩
        rw [tsum_eq_sum hS]
        have H:(∑n∈Finset.Ico m (m+3),f n x)≤∑n∈Finset.Ico m (m+3),(1:ℝ≥0∞):=by
          apply Finset.sum_le_sum
          intro n hn
          unfold f
          by_cases h:x∈tailOuterAnnulus R n <;> simp [h]
        exact H.trans_eq (by simp)
      · have H:∀m:ℕ,f m x=0:=fun m=>indicator_of_notMem (fun h=>hE ⟨m,h⟩) _
        simp [H]
    _=_:=by rw [lintegral_indicator hO,setLIntegral_const]

end
end R17

end

/-! ## R17.WhitneyDistanceLayers -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}[Nonempty (Fin d)]

def whitneyRadius (R:ℝ)(m:ℕ):ℝ:=R/(2:ℝ)^m
def whitneyLayer (O K:Set (X d))(R:ℝ)(m:ℕ):Set (X d):=
  K∩{x|whitneyRadius R m/2≤ infDist x Oᶜ ∧ infDist x Oᶜ ≤ whitneyRadius R m}
def whitneyOuterLayer (O:Set (X d))(c:X d)(R:ℝ)(m:ℕ):Set (X d):=
  openCube c (3*R)∩{x|whitneyRadius R m/4< infDist x Oᶜ∧infDist x Oᶜ < 2*whitneyRadius R m}

lemma whitneyRadius_pos {R:ℝ}(hR:0<R)(m:ℕ):0<whitneyRadius R m:=by unfold whitneyRadius;positivity
lemma whitneyRadius_le {R:ℝ}(hR:0<R)(m:ℕ):whitneyRadius R m≤ R:=by
  unfold whitneyRadius
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^m)).mpr
    (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num:1≤(2:ℝ))))
lemma whitneyRadius_half (R:ℝ)(m:ℕ):whitneyRadius R (m+1)=whitneyRadius R m/2:=by
  unfold whitneyRadius
  rw [pow_succ,div_mul_eq_div_div]

lemma whitneyLayer_compact {O K:Set (X d)}(hK:IsCompact K)(R:ℝ)(m:ℕ):IsCompact (whitneyLayer O K R m):=
  hK.inter_right ((isClosed_le continuous_const (continuous_infDist_pt _)).inter (isClosed_le (continuous_infDist_pt _) continuous_const))
lemma whitneyOuterLayer_open (O:Set (X d))(c:X d)(R:ℝ)(m:ℕ):IsOpen (whitneyOuterLayer O c R m):=
  (openCube_isOpen c (3*R)).inter
    ((isOpen_lt continuous_const (continuous_infDist_pt _)).inter (isOpen_lt (continuous_infDist_pt _) continuous_const))

/-- Closed distance layers cover every point of the open set with
positive distance to its complement and distance at most R. -/
lemma whitneyLayer_covers (O K:Set (X d)){R:ℝ}(hR:0<R):
    K∩{x|0< infDist x Oᶜ∧infDist x Oᶜ ≤ R}⊆⋃m:ℕ,whitneyLayer O K R m:=by
  intro x hx
  let D:=infDist x Oᶜ
  have hDp:0<D:=hx.2.1
  have hDR:D≤ R:=hx.2.2
  have hT:Tendsto (whitneyRadius R) atTop (𝓝 0):=by
    unfold whitneyRadius
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ)))).const_mul R
  have hEx:∃m:ℕ,whitneyRadius R m<D:=(hT.eventually (Iio_mem_nhds hDp)).exists
  let k:=Nat.find hEx
  have hk:whitneyRadius R k<D:=Nat.find_spec hEx
  have hkpos:0<k:=by
    by_contra hn
    have hz:k=0:=by omega
    rw [hz,whitneyRadius,pow_zero,div_one] at hk
    linarith
  let m:=k-1
  have hm:m<k:=by unfold m;omega
  have H:D≤ whitneyRadius R m:=le_of_not_gt (Nat.find_min hEx hm)
  have he:whitneyRadius R k=whitneyRadius R m/2:=by
    rw [show k=m+1 by unfold m;omega,whitneyRadius_half]
  exact mem_iUnion.mpr ⟨m,hx.1,(he ▸ hk.le),H⟩

/-- Genuine buffer geometry: triples of mesh cubes meeting a distance
layer remain well inside O and the original triple cube. -/
lemma whitney_layer_buffer (O:Set (X d))(c:X d){R:ℝ}(hR:0<R)(m:ℕ):
    cthickening (whitneyRadius R m/8) (whitneyLayer O (closedCube c R) R m)⊆whitneyOuterLayer O c R m:=by
  let s:=whitneyRadius R m
  have hs:0<s:=whitneyRadius_pos hR m
  have hsR:s≤ R:=whitneyRadius_le hR m
  intro x hx
  have hNear:x∈thickening (s/4) (whitneyLayer O (closedCube c R) R m):=
    cthickening_subset_thickening' (by positivity:0<s/4) (by linarith:s/8<s/4) _ hx
  obtain ⟨y,hy,hd⟩:=mem_thickening_iff.mp hNear
  have h1:=infDist_le_infDist_add_dist (x:=x) (y:=y) (s:=Oᶜ)
  have h2:=infDist_le_infDist_add_dist (x:=y) (y:=x) (s:=Oᶜ)
  rw [dist_comm y x] at h2
  have hd1:s/2≤ infDist y Oᶜ:=hy.2.1
  have hd2:infDist y Oᶜ ≤ s:=hy.2.2
  change x∈openCube c (3*R) ∧ s/4< infDist x Oᶜ∧infDist x Oᶜ < 2*s
  refine ⟨?_,by linarith,by linarith⟩
  intro i
  have hd':‖x-y‖<s/4:=by simpa only [dist_eq_norm] using hd
  have hn:|x i-y i|≤‖x-y‖:=by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i
  have H:=abs_add_le (x i-y i) (y i-c i)
  rw [show x i-y i+(y i-c i)=x i-c i by ring] at H
  linarith [hy.1 i]

lemma whitney_outer_subset (O:Set (X d))(c:X d){R:ℝ}(hR:0<R)(m:ℕ):
    whitneyOuterLayer O c R m⊆O∩openCube c (3*R):=by
  intro x hx
  refine ⟨?_,hx.1⟩
  by_contra hn
  have he:infDist x Oᶜ=0:=infDist_zero_of_mem hn
  have H:0<whitneyRadius R m/4:=by have:=whitneyRadius_pos hR m;positivity
  linarith [hx.2.1]

lemma whitney_overlap_order {O:Set (X d)}{c:X d}{R:ℝ}(hR:0<R){m n:ℕ}{x:X d}
    (hm:x∈whitneyOuterLayer O c R m)(hn:x∈whitneyOuterLayer O c R n):n < m+3:=by
  by_contra h
  push_neg at h
  have H:whitneyRadius R n≤ whitneyRadius R (m+3):=by
    unfold whitneyRadius
    exact div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) h)
  have he:whitneyRadius R (m+3)=whitneyRadius R m/8:=by
    unfold whitneyRadius
    rw [pow_add,div_mul_eq_div_div]
    norm_num
  rw [he] at H
  linarith [hm.2.1,hn.2.2]

/-- At each point at most three outer distance layers can overlap.
All the enlarged layers lie in the open exceptional set intersected
with the original triple cube. -/
theorem whitney_outer_measure_sum (μ:Measure (X d))(O:Set (X d))(c:X d){R:ℝ}(hR:0<R)(hO:IsOpen O):
    ∑'m:ℕ,μ (whitneyOuterLayer O c R m)≤(3:ℝ≥0∞)*μ (O∩openCube c (3*R)):=by
  let f:=fun m:ℕ=>(whitneyOuterLayer O c R m).indicator (fun _=>(1:ℝ≥0∞))
  have hM(m:ℕ):Measurable (f m):=measurable_const.indicator (whitneyOuterLayer_open O c R m).measurableSet
  have he(m:ℕ):μ (whitneyOuterLayer O c R m)=∫⁻x,f m x ∂μ:=by
    unfold f
    rw [lintegral_indicator (whitneyOuterLayer_open _ _ _ _).measurableSet,setLIntegral_const,one_mul]
  simp_rw [he]
  rw [←lintegral_tsum (fun m=>(hM m).aemeasurable)]
  let O':=O∩openCube c (3*R)
  have hO':MeasurableSet O':=hO.measurableSet.inter (openCube_measurable _ _)
  calc
    _≤∫⁻ x,O'.indicator (fun _=>(3:ℝ≥0∞)) x ∂μ:=by
      apply lintegral_mono
      intro x
      change (∑'m:ℕ,f m x)≤ _
      by_cases hE:∃m:ℕ,x∈whitneyOuterLayer O c R m
      · let m:=Nat.find hE
        have hm:=Nat.find_spec hE
        have hxO:x∈O':=whitney_outer_subset O c hR m hm
        rw [indicator_of_mem hxO]
        have hS:∀n:ℕ,n∉Finset.Ico m (m+3)→f n x=0:=by
          intro n hn
          apply indicator_of_notMem
          intro h
          apply hn
          apply Finset.mem_Ico.mpr
          exact ⟨Nat.find_min' hE h,whitney_overlap_order hR hm h⟩
        rw [tsum_eq_sum hS]
        have H:(∑n∈Finset.Ico m (m+3),f n x)≤∑n∈Finset.Ico m (m+3),(1:ℝ≥0∞):=by
          apply Finset.sum_le_sum
          intro n hn
          unfold f
          by_cases h:x∈whitneyOuterLayer O c R n <;>simp [h]
        exact H.trans_eq (by simp)
      · have H:∀m:ℕ,f m x=0:=fun m=>indicator_of_notMem (fun h=>hE ⟨m,h⟩) _
        simp [H]
    _=_:=by rw [lintegral_indicator hO',setLIntegral_const]

end
end R17

end

/-! ## R17.ActualTailGradientEstimate -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Pointwise gradient selection from the actual optimal samples implies
the full source tail estimate. The local small-band variation is fully
proved, and dyadic outer annuli have true uniformly bounded overlap.
Only the separately proved maximizing-sample derivative theorem supplies
the selection premise. -/
theorem actual_tail_gradient_estimate (hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃ C:ℝ,0<C ∧∀α:ℝ,a≤α→α≤ A→∀g:X d→ℝ,Integrable g volume→(∀x,0≤ g x)→
      ∀G:PolarGradient univ g,∀H:X d→X d,Measurable H→
      ∀U:PolarGradient univ (actualMaxReal α g),
      LocallyIntegrable (actualMaxReal α g) volume→
      (∀E:Set (X d),MeasurableSet E→U.mass E=∫⁻x in E,ENNReal.ofReal ‖H x‖)→
      ActualTailMaximizerData α g H→∀R:ℝ,0<R→
      U.mass {x|R<‖x‖}≤
        ENNReal.ofReal C*(ENNReal.ofReal ((∫x,g x)/R)+G.mass {x|R/2<‖x‖}):=by
  obtain ⟨C0,hC0,HL⟩:=actual_signed_halfBands_BV d hd a A ha hA
  obtain ⟨C1,hC1,HC⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAp:0<A:=ha.trans_le hA
  have hOneA:0<1+A:=by linarith
  let ξ:=16*(d:ℝ)*(1+A)
  have hξ:0<ξ:=by unfold ξ;positivity
  let B0:ℝ:=(d:ℝ)/a*(2:ℝ)^d*ξ^(d+1)
  let B1:ℝ:=C1*(9:ℝ)^d
  have hB0:0<B0:=by unfold B0;positivity
  have hB1:0<B1:=by unfold B1;positivity
  let C:=2*B0+3*B1
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro α hα hαA g hg hN G H hHm U hUloc hUden hSel R hR
  have hα0:0≤α:=ha.le.trans hα
  have hαp:0<α:=ha.trans_le hα
  have hUac:U.mass≪volume:=by
    intro E he
    let E':=toMeasurable volume E
    have hE':MeasurableSet E':=measurableSet_toMeasurable _ _
    have he':volume E'=0:=by rw [measure_toMeasurable,he]
    apply measure_mono_null (subset_toMeasurable _ _)
    rw [hUden E' hE',Measure.restrict_eq_zero.mpr he',lintegral_zero_measure]
  have hFin:∀ᵐx ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    apertureMax_ae_finite (by omega) hα0 _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  let I:ℝ:=∫x,g x
  have hI:0≤ I:=integral_nonneg hN
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  have hAnn(m:ℕ):U.mass (tailAnnulus R m)≤
      ENNReal.ofReal (B0*I/dyadicTailRadius R m)+ENNReal.ofReal B1*G.mass (tailOuterAnnulus R m):=by
    let r:=dyadicTailRadius R m
    have hr:0<r:=dyadicTailRadius_pos hR m
    let s:=r/(16*(d:ℝ))
    have hs:0<s:=by unfold s;positivity
    let t:=s/(1+A)
    have ht:0<t:=by unfold t;positivity
    have ht':t=r/ξ:=by unfold t s ξ;field_simp <;> ring
    let Q:=tailAnnulus (d:=d) R m
    let O:=tailOuterAnnulus (d:=d) R m
    have hQ:IsCompact Q:=tailAnnulus_compact R m
    have hO:IsOpen O:=tailOuterAnnulus_open R m
    have hthick:cthickening (4*(d:ℝ)*s) Q⊆O:=by
      have he:4*(d:ℝ)*s=r/4:=by unfold s;field_simp <;> ring
      rw [he]
      exact tailAnnulus_buffer hR m
    obtain ⟨hSloc,S,hS⟩:=HL α hα hαA t ht g hg G _ (Or.inl rfl)
    have hSbound:S.mass Q≤ ENNReal.ofReal B1*G.mass O:=
      measure_small_cover_estimate S.mass G.mass hC1.le hs hQ hO hthick
        (fun c=>HC α hα hαA t ht g hg G S c s hs (by unfold t;rw [mul_div_cancel₀ _ hOneA.ne']))
    let M:=((d:ℝ)/(a*ω))*I/t^(d+1)
    have hM:0≤ M:=by unfold M;positivity
    let E:Set (X d):=Q∩{x|‖H x‖≤ M}
    let T:Set (X d):=Q\E
    have hE:MeasurableSet E:=hQ.measurableSet.inter (measurableSet_le hHm.norm measurable_const)
    have hT:MeasurableSet T:=hQ.measurableSet.diff hE
    have hEl:U.mass E≤ ENNReal.ofReal M*volume Q:=by
      rw [hUden E hE]
      calc
        _≤∫⁻ x in E,ENNReal.ofReal M ∂volume:=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) hE] with x hx
          exact ENNReal.ofReal_le_ofReal hx.2
        _=ENNReal.ofReal M*volume E:=setLIntegral_const _ _
        _≤ _:=mul_le_mul_right (measure_mono inter_subset_left) _
    have hContact:∀ᵐx ∂(volume:Measure (X d)).restrict T,
        actualMaxReal α g x=signedBand (Ioc 0 t) α g x:=by
      filter_upwards [ae_restrict_of_ae hSel,ae_restrict_of_ae hFin,ae_restrict_mem (μ:=volume) hT] with x hx hF hTx
      have hBad:M<‖H x‖:=by
        have hh:¬‖H x‖≤ M:=fun hh=>hTx.2 ⟨hTx.1,hh⟩
        exact lt_of_not_ge hh
      obtain hz|⟨rr,hrr,z,hz,hMax,hOpt,q,hDiff⟩:=hx
      · rw [hz,norm_zero] at hBad
        linarith
      have hGrad:=actual_optimal_radius_gradient_bound hg hN x z (H x) hαp hrr hz hOpt hDiff
      have hSmall:rr≤ t:=by
        apply le_of_not_gt
        intro hn
        have hB:=actual_tail_large_pair_bound hg hN ha hα ht hn.le x z (H x) hGrad
        change ‖H x‖≤ M at hB
        exact (not_le_of_gt hBad) hB
      exact (actual_max_smallBand_contact hg hN hα0 ht hrr hSmall x z hz hF hMax).symm
    have hTL:U.mass T≤ S.mass T:=actualBV_ac_contact_mass_le hUloc hSloc U S hUac hT hContact
    have hMass:U.mass Q≤ ENNReal.ofReal M*volume Q+ENNReal.ofReal B1*G.mass O:=by
      have hEq:Q=E∪T:=by
        ext x
        constructor
        · intro hx
          by_cases hxE:x∈E
          · exact Or.inl hxE
          · exact Or.inr ⟨hx,hxE⟩
        · intro hx
          exact hx.elim And.left And.left
      calc
        _=U.mass (E∪T):=congrArg U.mass hEq
        _≤ U.mass E+U.mass T:=measure_union_le _ _
        _≤ _:=add_le_add hEl (hTL.trans ((measure_mono diff_subset).trans hSbound))
    have hVol:volume Q≤ ENNReal.ofReal ((2*r)^d)*ENNReal.ofReal ω:=by
      have hSub:Q⊆closedBall (0:X d) (2*r):=fun x hx=>by simpa [mem_closedBall,dist_zero_right] using hx.2
      refine (measure_mono hSub).trans_eq ?_
      rw [Measure.addHaar_closedBall_eq_addHaar_ball,volume_ball_scale (0:X d) (by positivity:0<2*r),unitVolume]
      unfold ω
      rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hMbound:ENNReal.ofReal M*volume Q≤ ENNReal.ofReal (B0*I/r):=by
      refine (mul_le_mul_right hVol _).trans_eq ?_
      rw [←mul_assoc,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold M B0
      rw [ht',div_pow,mul_pow]
      simp only [pow_succ]
      field_simp [hω.ne',hξ.ne',ha.ne',hr.ne']
      <;> ring <;> simp
    exact hMass.trans (add_le_add hMbound le_rfl)
  have hGeo:∑'m:ℕ,ENNReal.ofReal (B0*I/dyadicTailRadius R m)=ENNReal.ofReal (2*B0*I/R):=by
    have he(m:ℕ):B0*I/dyadicTailRadius R m=(B0*I/R)*(1/2:ℝ)^m:=by
      unfold dyadicTailRadius
      rw [div_pow,one_pow]
      field_simp [hR.ne']
      <;> ring <;> simp
    simp_rw [he,ENNReal.ofReal_mul (by positivity:0≤ B0*I/R),ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    rw [show (1-ENNReal.ofReal (1/2))⁻¹=(2:ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))];norm_num]
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    _≤ U.mass (⋃m:ℕ,tailAnnulus R m):=measure_mono (tailAnnulus_covers hR)
    _≤∑'m:ℕ,U.mass (tailAnnulus R m):=measure_iUnion_le _
    _≤∑'m:ℕ,(ENNReal.ofReal (B0*I/dyadicTailRadius R m)+ENNReal.ofReal B1*G.mass (tailOuterAnnulus R m)):=
      ENNReal.tsum_le_tsum hAnn
    _=ENNReal.ofReal (2*B0*I/R)+ENNReal.ofReal B1*(∑'m:ℕ,G.mass (tailOuterAnnulus R m)):=by
      rw [ENNReal.tsum_add,hGeo,ENNReal.tsum_mul_left]
    _≤ ENNReal.ofReal (2*B0*I/R)+ENNReal.ofReal B1*((3:ℝ≥0∞)*G.mass {x|R/2<‖x‖}):=
      add_le_add_right (mul_le_mul_right (tailOuterAnnuli_measure_sum G.mass hR) _) _
    _≤ ENNReal.ofReal C*(ENNReal.ofReal (I/R)+G.mass {x|R/2<‖x‖}):=by
      rw [mul_add,←ENNReal.ofReal_mul hC.le]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
      · unfold C
        have h:=mul_le_mul_of_nonneg_right (show 2*B0≤2*B0+3*B1 by linarith) (div_nonneg hI hR.le)
        simpa only [mul_div_assoc] using h
      · rw [←mul_assoc,←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul hB1.le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _

end
end R17

end

/-! ## R17.ActualWhitneyLocalCharge -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

def whitneyMeshRadius (d:ℕ)(R:ℝ)(m:ℕ):ℝ:=whitneyRadius R m/(32*(d:ℝ))
def whitneyBandRadius (d:ℕ)(A R:ℝ)(m:ℕ):ℝ:=whitneyMeshRadius d R m/(1+A)

/-- Actual local-TV charge on a possibly arbitrarily complicated open
exceptional set. A countable family of distance layers and the true
compact cube meshes replace a tacit Whitney decomposition. If the
output agrees with its actual local small band on each layer, its
Lebesgue-a.c. variation there is paid by input variation on the
exceptional set within the original triple cube. -/
theorem actual_whitney_contact_charge (hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃C:ℝ,0<C∧∀α:ℝ,a≤α→α≤ A→∀g:X d→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,∀U:PolarGradient univ (actualMaxReal α g),
    LocallyIntegrable (actualMaxReal α g) volume→U.mass≪volume→
    ∀O E:Set (X d),IsOpen O→MeasurableSet E→∀c:X d,∀R:ℝ,0<R→
      E⊆closedCube c R∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}→
      (∀m:ℕ,∀ᵐx ∂(volume:Measure (X d)).restrict (E∩whitneyLayer O (closedCube c R) R m),
        actualMaxReal α g x=signedBand (Ioc 0 (whitneyBandRadius d A R m)) α g x)→
      U.mass E≤ ENNReal.ofReal C*G.mass (O∩openCube c (3*R)):=by
  obtain ⟨C0,hC0,HL⟩:=actual_signed_halfBands_BV d hd a A ha hA
  obtain ⟨C1,hC1,HC⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  let D:=C1*(9:ℝ)^d
  have hD:0<D:=by unfold D;positivity
  let C:=D*3
  have hC:0<C:=by unfold C;positivity
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hA0:0<A:=ha.trans_le hA
  refine ⟨C,hC,?_⟩
  intro α hα hαA g hg G U hUloc hUac O E hO hE c R hR hSub hContact
  have hK:IsCompact (closedCube c R):=closedCube_isCompact c hR.le
  have hCov:E⊆⋃m:ℕ,E∩whitneyLayer O (closedCube c R) R m:=by
    intro x hx
    obtain ⟨m,hm⟩:=mem_iUnion.mp (whitneyLayer_covers O (closedCube c R) hR (hSub hx))
    exact mem_iUnion.mpr ⟨m,hx,hm⟩
  have hL(m:ℕ):U.mass (E∩whitneyLayer O (closedCube c R) R m)≤
      ENNReal.ofReal D*G.mass (whitneyOuterLayer O c R m):=by
    let s:=whitneyMeshRadius d R m
    let t:=whitneyBandRadius d A R m
    have hs:0<s:=by unfold s whitneyMeshRadius;have:=whitneyRadius_pos hR m;positivity
    have ht:0<t:=by unfold t whitneyBandRadius;change 0<s/(1+A);positivity
    have hthick:cthickening (4*(d:ℝ)*s) (whitneyLayer O (closedCube c R) R m)⊆whitneyOuterLayer O c R m:=by
      have he:4*(d:ℝ)*s=whitneyRadius R m/8:=by unfold s whitneyMeshRadius;field_simp <;> ring
      rw [he]
      exact whitney_layer_buffer O c hR m
    obtain ⟨hSloc,S,hS⟩:=HL α hα hαA t ht g hg G _ (Or.inl rfl)
    have hKc:=whitneyLayer_compact (O:=O) hK R m
    have hMass:=measure_small_cover_estimate S.mass G.mass hC1.le hs hKc
      (whitneyOuterLayer_open O c R m) hthick (fun z=>
        HC α hα hαA t ht g hg G S z s hs (by
          change (1+A)*(s/(1+A))≤ s
          rw [mul_div_cancel₀ _ (by linarith:1+A≠0)]))
    have hU:=actualBV_ac_contact_mass_le hUloc hSloc U S hUac (hE.inter hKc.measurableSet) (hContact m)
    exact hU.trans ((measure_mono inter_subset_right).trans hMass)
  calc
    _≤ U.mass (⋃m:ℕ,E∩whitneyLayer O (closedCube c R) R m):=measure_mono hCov
    _≤∑'m:ℕ,U.mass (E∩whitneyLayer O (closedCube c R) R m):=measure_iUnion_le _
    _≤∑'m:ℕ,ENNReal.ofReal D*G.mass (whitneyOuterLayer O c R m):=ENNReal.tsum_le_tsum hL
    _=ENNReal.ofReal D*(∑'m:ℕ,G.mass (whitneyOuterLayer O c R m)):=by rw [ENNReal.tsum_mul_left]
    _≤ ENNReal.ofReal D*((3:ℝ≥0∞)*G.mass (O∩openCube c (3*R))):=
      mul_le_mul_right (whitney_outer_measure_sum G.mass O c hR hO) _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul hD.le]

end
end R17

end

/-! ## R17.WhitneyDeepBall -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}[Nonempty (Fin d)]

def whitneyError (g:X d→ℝ)(c:X d)(R m:ℝ):X d→ℝ:=
  (openCube c (3*R)).indicator (fun x=>|g x-m|)
def whitneyExceptional (g:X d→ℝ)(c:X d)(R m ε L A:ℝ):Set (X d):=
  {x|ENNReal.ofReal (ε/((L+A+2)^d))<R136.posMax 0 (fun y=>ENNReal.ofReal (whitneyError g c R m y)) x}

lemma whitneyError_nonneg (g:X d→ℝ)(c:X d)(R m:ℝ)(x:X d):0≤ whitneyError g c R m x:=by
  unfold whitneyError
  exact indicator_nonneg (fun _ _=>abs_nonneg _) _
lemma whitneyError_integrable {g:X d→ℝ}(hg:LocallyIntegrable g volume)(c:X d)(R m:ℝ):
    Integrable (whitneyError g c R m) volume:=
  (integrable_indicator_iff (openCube_measurable _ _)).mpr
    (localIntegrable_cube (datum_sub_const_locallyIntegrable hg m) c (3*R)).abs
lemma whitneyExceptional_open (g:X d→ℝ)(c:X d)(R m ε L A:ℝ):
    IsOpen (whitneyExceptional g c R m ε L A):=
  (posMax_lowerSemicontinuous (α:=0) (by norm_num) _).isOpen_preimage _

/-- The precise exceptional open set is small by the actual centered
weak (1,1) estimate, with the source L-dependent threshold. -/
lemma whitneyExceptional_volume_bound {g:X d→ℝ}(hg:LocallyIntegrable g volume)(c:X d)(R m:ℝ)
    {ε L A:ℝ}(hε:0<ε)(hL:0<L)(hA:0≤ A):
    volume (whitneyExceptional g c R m ε L A)≤
    ENNReal.ofReal (((3:ℝ)^d*(L+A+2)^d)/ε)*
      ENNReal.ofReal (∫y in openCube c (3*R),|g y-m|):=by
  let b:=whitneyError g c R m
  have hb:=whitneyError_integrable hg c R m
  have hB:∀x,0≤ b x:=whitneyError_nonneg g c R m
  let T:=ε/(L+A+2)^d
  have hT:0<T:=by unfold T;positivity
  have hLAP:0<L+A+2:=by positivity
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have H:=R136.aperture_weak_11 hd (α:=0) (by norm_num) (fun x=>ENNReal.ofReal (b x))
    (by rw [←ofReal_integral_eq_lintegral_ofReal hb (Eventually.of_forall hB)];exact ENNReal.ofReal_ne_top)
    (c:=ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top
  rw [←ofReal_integral_eq_lintegral_ofReal hb (Eventually.of_forall hB),show (1+(0:ℝ))^d=1 by simp,ENNReal.ofReal_one,one_mul] at H
  change volume (whitneyExceptional g c R m ε L A)≤ _ at H
  have hI:(∫x,b x)=∫x in openCube c (3*R),|g x-m|:=integral_indicator (openCube_measurable _ _)
  rw [hI] at H
  refine H.trans_eq ?_
  rw [←show ENNReal.ofReal ((3:ℝ)^d)=(3:ℝ≥0∞)^d by rw [ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat],
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_div_of_pos hT,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold T
  field_simp [hLAP.ne',hε.ne']
  <;> ring <;> simp

/-- If a sufficiently small actual admissible average is above m+ε,
the ball of radius L times its radius lies entirely in the centered
exceptional open set. This is the actual support/volume argument in
the manuscript, not an assumed depth property. -/
theorem actual_whitney_deep_ball {g:X d→ℝ}(hg:LocallyIntegrable g volume)(c x z:X d)
    {R t s m ε L A α:ℝ}(hR:0<R)(hs:0<s)(hst:s≤ t)(htr:(1+A)*t≤ R)
    (hε:0<ε)(hL:0<L)(hα:0≤α)(hαA:α≤ A)
    (hx:x∈openCube c R)(hz:‖z‖≤1)
    (hAvg:m+ε<ballAvg g (x+(α*s) • z) s):
    ball x (L*s)⊆whitneyExceptional g c R m ε L A:=by
  let y:=x+(α*s) • z
  let b:=whitneyError g c R m
  let D:ℝ:=L+A+2
  have hA0:0≤ A:=hα.trans hαA
  have ht:0<t:=hs.trans_le hst
  have hD:0<D:=by unfold D;positivity
  have hb:=whitneyError_integrable hg c R m
  have hbn:∀x,0≤ b x:=whitneyError_nonneg g c R m
  let p:ℝ×X d:=(s,-(α • z))
  have hp:p∈bandParam (Ioc 0 t) α:=by
    refine ⟨⟨hs,hst⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖-(α • z)‖≤α
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hz hα).trans_eq (mul_one _)
  have hy:x-p.1 • p.2=y:=by
    unfold p y
    simp only [smul_neg,sub_neg_eq_add,smul_smul]
    rw [mul_comm s α]
  have hSub:ball y s⊆openCube c (3*R):=by
    have H:=smallBand_cube_sample_subset hα ((mul_le_mul_of_nonneg_right (by linarith:1+α≤1+A) ht.le).trans htr) hx hp
    rw [hy] at H
    exact H.trans (closedCube_subset_openCube c (by linarith))
  have hV:0<(volume (ball y s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne
  have hInt:ε*(volume (ball y s)).toReal<∫v in ball y s,b v:=by
    have H':ε<ballAvg (fun v=>g v-m) y s:=by
      rw [ballAvg_sub_const hg y hs m]
      linarith
    unfold ballAvg at H'
    have H:ε*(volume (ball y s)).toReal<∫v in ball y s,g v-m:=(lt_div_iff₀ hV).mp H'
    refine H.trans_le ?_
    apply setIntegral_mono_on (localIntegrable_ball (datum_sub_const_locallyIntegrable hg m) y s) hb.integrableOn measurableSet_ball
    intro v hv
    unfold whitneyError
    rw [indicator_of_mem (hSub hv)]
    exact le_abs_self _
  intro x' hx'
  have hB:ball y s⊆ball x' (D*s):=by
    intro v hv
    have h1:dist v y<s:=hv
    have h2:dist y x≤α*s:=by
      rw [dist_eq_norm,show y-x=(α*s) • z by unfold y;abel,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)
    have h3:dist x' x<L*s:=hx'
    have H1:=dist_triangle v y x
    have H2:=dist_triangle v x x'
    rw [dist_comm x x'] at H2
    change dist v x'<D*s
    unfold D
    nlinarith
  have hI:ε*(volume (ball y s)).toReal<∫v in ball x' (D*s),b v:=
    hInt.trans_le (setIntegral_mono_set hb.integrableOn (Eventually.of_forall hbn) (Eventually.of_forall hB))
  have hω:0<(volume (ball (0:X d) 1)).toReal:=unitVolume_real_pos d
  have hVeq: (ε/D^d)*(volume (ball x' (D*s))).toReal=ε*(volume (ball y s)).toReal:=by
    rw [volume_ball_scale x' (mul_pos hD hs),volume_ball_scale y hs,unitVolume,
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (by positivity) _),
      ENNReal.toReal_ofReal (pow_nonneg hs.le _),mul_pow]
    field_simp [hD.ne']
    <;> ring <;> simp
  have hV':0<(volume (ball x' (D*s))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (mul_pos hD hs)).ne' measure_ball_lt_top.ne
  have Havg:ε/D^d<ballAvg b x' (D*s):=by
    unfold ballAvg
    apply (lt_div_iff₀ hV').mpr
    rwa [hVeq]
  have Hpos:ENNReal.ofReal (ε/D^d)<R136.posBallAvg (fun y=>ENNReal.ofReal (b y)) x' (D*s):=by
    rw [←actual_ballAvg_ofReal hb hbn x' (mul_pos hD hs)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (div_pos hε (pow_pos hD _)) Havg)).mpr Havg
  exact Hpos.trans_le (R136.posAvg_le_max (mul_pos hD hs) (by simp:dist x' x'≤0*(D*s)))

end
end R17

end
