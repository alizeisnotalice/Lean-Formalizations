module

public import R17.SectionEnergy
public import R17.ActualForwardWeights
public import R17.MaximalOscillation
public import R17.PrefixMarkBudget
public import R17.BVCompactSmoothApprox
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! ## R17.OscillationMoment -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def maximalStrongConstant (d:ℕ) (α p:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))

theorem actual_maximal_LpNorm {f:X d→ℝ} (hf:Measurable f)
    (hfi:Integrable f volume) (hfn:∀x,0≤ f x) {α p:ℝ} (hα:0≤α) (hp:1< p):
    realMomentNorm volume p (maxReal α f)≤
      (maximalStrongConstant d α p)^(1/p)*realMomentNorm volume p f := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans hp
  unfold realMomentNorm maximalStrongConstant
  have hm0:∀x,0≤ maxReal α f x:=fun _=>ENNReal.toReal_nonneg
  simp_rw [abs_of_nonneg (hfn _),abs_of_nonneg (hm0 _)]
  have h:=ENNReal.rpow_le_rpow (actual_maximal_strong_rpow hf hfi hfn hα hp) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity)] at h
  exact h

lemma localHolder_norm {Q:Set (X d)} {f:X d→ℝ} (hf:Measurable f) (hfn:∀x,0≤ f x)
    {p:ℝ} (hp:1< p):
    (∫⁻ x in Q,ENNReal.ofReal (f x) ∂volume)≤
      volume Q^((p-1)/p)*realMomentNorm (volume.restrict Q) p f := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans hp
  have h:=finite_measure_moment_holder (volume.restrict Q) hf.ennreal_ofReal.aemeasurable hp
  rw [Measure.restrict_apply_univ] at h
  have H:=ENNReal.rpow_le_rpow h (show 0≤1/p by positivity)
  rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show (p-1)*(1/p)=(p-1)/p by ring] at H
  unfold realMomentNorm
  simp_rw [abs_of_nonneg (hfn _),←ENNReal.ofReal_rpow_of_nonneg (hfn _) hp0.le]
  exact H

/-- Local oscillation budget from the actual positive aperture maximal
operator. v need only be a true pointwise oscillation envelope on Q;
the right side keeps the actual finite-volume Holder factor. -/
theorem maximal_local_oscillation_bound {Q:Set (X d)} (hQ:MeasurableSet Q)
    {f v:X d→ℝ} (hf:Measurable f) (hfi:Integrable f volume) (hfn:∀x,0≤ f x)
    {α p A:ℝ} (hα:0≤α) (hp:1< p) (hA:0≤ A)
    (hv:∀x∈Q,v x≤ A*maxReal α f x) :
    (∫⁻ x in Q,ENNReal.ofReal (v x) ∂volume)≤
      ENNReal.ofReal A*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*realMomentNorm volume p f := by
  have hm:Measurable (maxReal α f):=(R136.posMax_measurable hα _).ennreal_toReal
  have H := lintegral_mono_ae (((ae_restrict_iff' hQ).mpr
    (Eventually.of_forall fun x hx=>(ENNReal.ofReal_le_ofReal (hv x hx)).trans_eq
      (ENNReal.ofReal_mul hA))):∀ᵐ x∂(volume:Measure (X d)).restrict Q,
        ENNReal.ofReal (v x)≤ ENNReal.ofReal A*ENNReal.ofReal (maxReal α f x))
  rw [lintegral_const_mul _ hm.ennreal_ofReal] at H
  have H1:=localHolder_norm hm (fun _=>ENNReal.toReal_nonneg) (Q:=Q) hp
  have H2:realMomentNorm (volume.restrict Q) p (maxReal α f)≤ realMomentNorm volume p (maxReal α f):=
    ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))
      (show 0≤1/p from div_nonneg zero_le_one (by linarith))
  have H3:=actual_maximal_LpNorm hf hfi hfn hα hp
  refine H.trans (mul_le_mul_right (H1.trans (mul_le_mul_right (H2.trans H3) _)) _ |>.trans_eq ?_)
  ac_rfl

lemma indicator_abs_norm_eq {U:Set (X d)} (hU:MeasurableSet U) (g:X d→ℝ) (c:ℝ)
    {p:ℝ} (hp:0< p):
    realMomentNorm volume p (U.indicator (fun y=>|g y-c|))=
      realMomentNorm (volume.restrict U) p (fun y=>g y-c) := by
  unfold realMomentNorm
  congr 1
  rw [←lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx:x∈U
  · rw [indicator_of_mem hx,indicator_of_mem hx,abs_abs]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,abs_zero,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]

/-- Localized maximal oscillation sends the exact potential norm
estimate directly into the source's L1 oscillation budget. -/
theorem potential_to_maximal_oscillation {Q U:Set (X d)} (hQ:MeasurableSet Q) (hU:MeasurableSet U)
    {g v:X d→ℝ} (hg:Measurable g) (c:ℝ)
    (hI:Integrable (U.indicator (fun x=>|g x-c|)) volume)
    {α p A:ℝ} (hα:0≤α) (hp:1< p) (hA:0≤ A)
    (hv:∀x∈Q,v x≤ A*maxReal α (U.indicator (fun y=>|g y-c|)) x)
    (E:ℝ≥0∞) (hE:realMomentNorm (volume.restrict U) p (fun x=>g x-c)≤ E) :
    (∫⁻ x in Q,ENNReal.ofReal (v x) ∂volume)≤
      ENNReal.ofReal A*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*E := by
  have H:=maximal_local_oscillation_bound hQ ((hg.sub measurable_const).abs.indicator hU) hI
    (fun x=>indicator_nonneg (fun _ _=>abs_nonneg _) x) hα hp hA hv
  have he : (fun x=>|(g - (fun _ : X d=>c)) x|) = (fun x=>|g x-c|) := by funext x; simp only [Pi.sub_apply]
  rw [he,indicator_abs_norm_eq hU g c (by linarith:0< p)] at H
  exact H.trans (mul_le_mul_right hE _)

end
end R17

end

/-! ## R17.OscillationSamples -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Fixed probability bump average in an actual ball, with density
bounded by C times normalized Lebesgue. Its centered/subtracted value
is controlled by the same local maximal operator as the signed bands. -/
theorem weightedSample_local_abs_le_max {g q:X d→ℝ} (hg:Continuous g)
    (hq:Measurable q) (hqi:Integrable q volume)
    (hqn:∀z,0≤ q z) (hqm:∫z,q z ∂volume=1)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B C:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    (hC:0≤ C) {α r:ℝ} {x y:X d} (hr:0< r) (hxy:dist y x≤α*r)
    (hball:ball y r⊆U) (hqS:Function.support q⊆ball y r)
    (hqb:∀z,q z≤ C/(volume (ball y r)).toReal):
    |(∫z,q z*g z ∂volume)-c₀|≤ C*maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  let f:=U.indicator fun z=>|g z-c₀|
  have hf0:∀z,0≤ f z:=fun z=>indicator_nonneg (fun _ _=>abs_nonneg _) z
  have hfb:∀z,f z≤ B:=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB
  have htop:(R136.posMax α (fun z=>ENNReal.ofReal (f z)) x)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hfb α x)
  have hV:0<(volume (ball y r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have hI:Integrable (fun z=>q z*(g z-c₀)) volume:=by
    apply (hqi.const_mul B).mono' (hq.mul (hg.measurable.sub measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    simp only [Pi.mul_apply,Pi.sub_apply]
    by_cases hz:q z=0
    · simp [hz]
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hqn z)]
      exact (mul_le_mul_of_nonneg_left (hb z (hball (hqS hz))) (hqn z)).trans_eq (mul_comm _ _)
  have hqg:Integrable (fun z=>q z*g z) volume:=by
    convert hI.add (hqi.mul_const c₀) using 1
    funext z
    change q z*g z=q z*(g z-c₀)+q z*c₀
    ring
  have he:(∫z,q z*(g z-c₀) ∂volume)=(∫z,q z*g z ∂volume)-c₀:=by
    simp_rw [mul_sub]
    rw [integral_sub hqg (hqi.mul_const _),integral_mul_const,hqm,one_mul]
  rw [←he]
  have hIball:IntegrableOn (fun z=>|g z-c₀|) (ball y r) volume :=
    (hg.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall y r) |>.mono_set ball_subset_closedBall
  have hdom:∀z,‖q z*(g z-c₀)‖≤(ball y r).indicator (fun z=>C/(volume (ball y r)).toReal*|g z-c₀|) z:=by
    intro z
    by_cases hz:z∈ball y r
    · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hqn z)]
      exact mul_le_mul_of_nonneg_right (hqb z) (abs_nonneg _)
    · have hq0:q z=0:=by
        exact not_not.mp (fun hne=>hz (hqS hne))
      simp [hq0,indicator_of_notMem hz]
  have hII:Integrable ((ball y r).indicator (fun z=>C/(volume (ball y r)).toReal*|g z-c₀|)) volume:=by
    rw [integrable_indicator_iff measurableSet_ball]
    exact hIball.const_mul _
  have H:|(∫z,q z*(g z-c₀) ∂volume)|≤
      C*((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal):=by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hII hdom).trans_eq ?_)
    rw [integral_indicator measurableSet_ball,integral_const_mul]
    ring
  refine H.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have H2 : ∫⁻z in ball y r,ENNReal.ofReal (f z) ∂volume=
      ENNReal.ofReal (∫z in ball y r,|g z-c₀| ∂volume):=by
    rw [ofReal_integral_eq_lintegral_ofReal hIball (Eventually.of_forall fun _=>abs_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [show f z=|g z-c₀| from indicator_of_mem (hball hz) _]
  have H3 : ENNReal.ofReal ((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal)≤
      R136.posMax α (fun z=>ENNReal.ofReal (f z)) x:=by
    refine (le_of_eq ?_).trans (R136.posAvg_le_max hr hxy)
    unfold R136.posBallAvg
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,H2]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp H3

variable {I:Type*} [Fintype I] [Nonempty I]

/-- Diameter of a literal finite sample family (all pairs of actual
values); this is the source v_k after taking all finer G,H,W values. -/
def finiteSampleDiameter (F:I→X d→ℝ) (x:X d):ℝ :=
    sSup (Set.range fun p:I×I=>|F p.1 x-F p.2 x|)

lemma finiteSampleDiameter_le {F:I→X d→ℝ} {x:X d} {c M:ℝ}
    (h:∀i,|F i x-c|≤ M):
    finiteSampleDiameter F x≤2*M := by
  unfold finiteSampleDiameter
  apply csSup_le (Set.range_nonempty _)
  rintro t ⟨p,rfl⟩
  have H := abs_sub (F p.1 x-c) (F p.2 x-c)
  rw [sub_sub_sub_cancel_right] at H
  linarith [h p.1,h p.2]

theorem finiteSampleDiameter_integral_bound {F:I→X d→ℝ} {Q U:Set (X d)}
    (hQ:MeasurableSet Q) (hU:MeasurableSet U)
    {g:X d→ℝ} (hg:Measurable g) (c:ℝ)
    (hI:Integrable (U.indicator (fun x=>|g x-c|)) volume)
    {α p A:ℝ} (hα:0≤α) (hp:1< p) (hA:0≤ A)
    (hv:∀x∈Q,∀i,|F i x-c|≤ A*maxReal α (U.indicator (fun y=>|g y-c|)) x)
    (E:ℝ≥0∞) (hE:realMomentNorm (volume.restrict U) p (fun x=>g x-c)≤ E) :
    (∫⁻ x in Q,ENNReal.ofReal (finiteSampleDiameter F x) ∂volume)≤
      ENNReal.ofReal (2*A)*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*E := by
  apply potential_to_maximal_oscillation hQ hU hg c hI hα hp (by positivity:0≤2*A) _ E hE
  intro x hx
  exact (finiteSampleDiameter_le (hv x hx)).trans_eq (by ring)

end
end R17

end

/-! ## R17.ActualOscillationSamples -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {d:ℕ} [Nonempty (Fin d)]

lemma unitAvg_shiftedInput (c y:X d) (g:X d→ℝ) (r:ℝ) :
    unitAvg (shiftedInput c g) y r=unitAvg g (c+y) r:=by
  unfold unitAvg R136.ballAvg shiftedInput
  simp only [add_assoc]

lemma signedBand_shiftedInput (c x:X d) (g:X d→ℝ) (J:Set ℝ) (α:ℝ):
    signedBand J α (shiftedInput c g) x=signedBand J α g (c+x):=by
  unfold signedBand
  congr 1
  ext a
  have H:∀p:ℝ×X d,bandValue (shiftedInput c g) x p=bandValue g (c+x) p:=by
    intro p
    unfold bandValue
    rw [unitAvg_shiftedInput]
    congr 1
    abel
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(H p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,H p⟩

lemma signedBand_normalizedInput (c x:X d) (g:X d→ℝ) (J:Set ℝ) (α:ℝ) {s:ℝ} (hs:0< s):
    signedBand ((fun r:ℝ=>s⁻¹*r) '' J) α (normalizedInput c s g) x=
      signedBand J α g (c+s • x):=by
  unfold normalizedInput
  rw [signedBand_dilate,signedBand_shiftedInput]
  have H:((fun r:ℝ=>s*r) '' ((fun r:ℝ=>s⁻¹*r) '' J))=J:=by
    rw [image_image]
    have he:(fun r:ℝ=>s*(s⁻¹*r))=id:=by funext r;simp [←mul_assoc,hs.ne']
    rw [he,image_id]
  rw [H]

lemma bumpAverage_normalizedInput (c x:X d) (g:X d→ℝ) (r:ℝ) {s:ℝ} (hs:0< s):
    bumpAverage (s⁻¹*r) (normalizedInput c s g) x=bumpAverage r g (c+s • x):=by
  unfold bumpAverage
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change g (c+s • (x-(s⁻¹*r) • z))=g (c+s • x-r • z)
  rw [smul_sub,smul_smul,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  congr 1
  abel

def bumpBallRatio (d:ℕ):ℝ:=bumpNormConstant d 1*(volume (ball (0:X d) 1)).toReal

lemma bumpBallRatio_nonneg (d:ℕ):0≤ bumpBallRatio d:=mul_nonneg
  (inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num:(0:ℝ)<1)).le) ENNReal.toReal_nonneg

/-- Each actual convolution sample is bounded by the same actual
localized aperture maximal function, with radius-independent constant.
This uses the literal normalized kernel and the actual ball Haar volume. -/
theorem bumpAverage_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    {α r:ℝ} (hα:0≤α) {x:X d} (hr:0< r) (hball:ball x r⊆U):
    |bumpAverage r g x-c₀|≤ bumpBallRatio d*maxReal α (U.indicator (fun z=>|g z-c₀|)) x:=by
  let ψ:=normalizedBump (d:=d) 1
  let q:=fun y:X d=>dilatedKernel ψ r x y
  have hp:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hψ:=normalizedBump_uniform_lipschitz (d:=d) (by norm_num:(0:ℝ)<1)
  have hq:Measurable q:=by
    unfold q dilatedKernel
    exact measurable_const.mul (hψ.continuous.measurable.comp ((measurable_id.const_sub x).const_smul r⁻¹))
  have hqi:Integrable q volume:=by
    let F:=fun z:X d=>ψ (-z)
    have H:=scaled_translate_integrable F (hp.2.1.comp_neg) hr x
    convert H using 1
    funext y
    unfold q dilatedKernel F
    rw [←smul_neg,neg_sub]
  have hqn:∀z,0≤ q z:=fun z=>mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hp.1 _)
  have hqm:(∫z,q z ∂volume)=1:=by
    have H:=bumpAverage_density hr (fun _:X d=>(1:ℝ)) x
    letI:IsProbabilityMeasure (bumpLaw d 1):=bumpLaw_probability (by norm_num)
    simpa [bumpAverage,q,ψ] using H.symm
  have hqs:Function.support q⊆ball x r:=by
    intro y hy
    have hψnz:ψ (r⁻¹ • (x-y))≠0:=by intro H;exact hy (by simp [q,dilatedKernel,H])
    have hu:=hp.2.2.2.2.1 hψnz
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hu
    rw [mem_ball,dist_eq_norm,norm_sub_rev]
    rw [←div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at hu
    exact hu
  have hv:0<(volume (ball (0:X d) 1)).toReal:=ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hqb:∀z,q z≤ bumpBallRatio d/(volume (ball x r)).toReal:=by
    intro z
    have H:=Measure.addHaar_ball_of_pos (volume:Measure (X d)) x hr
    rw [finrank_euclideanSpace_fin] at H
    rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have he:bumpBallRatio d/(r^d*(volume (ball (0:X d) 1)).toReal)=(r^d)⁻¹*bumpNormConstant d 1:=by
      unfold bumpBallRatio
      field_simp [pow_ne_zero _ hr.ne',hv.ne'] <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hr.le _))
    have hh:=normalizedBump_uniform_bound (d:=d) (by norm_num:(0:ℝ)<1) (r⁻¹ • (x-z))
    simpa [ψ,Real.norm_of_nonneg (hp.1 _)] using hh
  rw [bumpAverage_density hr]
  exact weightedSample_local_abs_le_max hg hq hqi hqn hqm hUm c₀ hB hb
    (bumpBallRatio_nonneg d) hr (by rw [dist_self];positivity) hball hqs hqb

/-- Compact bounded-radius sample geometry inside the fixed receiver:
all balls with normalized radius r≤2/L and aperture at most A lie
inside B(0,3) for each receiver point in closed B(0,1). -/
theorem normalized_sample_ball {A α L r:ℝ} (hα:0≤α) (ha:α≤ A) (hL:2*A+4≤ L)
    (hLp:0< L) (hr:0< r) (hru:r≤2/L) {x y:X d}
    (hx:x∈closedBall 0 1) (hy:dist y x≤α*r):
    ball y r⊆closedBall (0:X d) 3:=by
  intro z hz
  have H1:=dist_triangle z y x
  have H2:=dist_triangle z x (0:X d)
  rw [mem_ball] at hz
  rw [mem_closedBall] at hx ⊢
  have hR:(α+1)*r≤1:=by
    calc
      (α+1)*r≤(A+1)*(2/L):=mul_le_mul (by linarith) hru hr.le (by linarith)
      _≤1:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;linarith
  linarith only [H1,H2,hz,hx,hy,hR]

lemma normalized_bump_ball {r:ℝ} (hr:r≤1) {x:X d} (hx:x∈closedBall 0 1):
    ball x r⊆closedBall (0:X d) 3:=by
  intro z hz
  have H:=dist_triangle z x (0:X d)
  rw [mem_ball] at hz
  rw [mem_closedBall] at hx ⊢
  linarith

end
end R17

end

/-! ## R17.AffineLIntegral -/

@[expose] public section

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Exact affine Jacobian for the actual Euclidean Haar measure. -/
lemma affineMap_volume (c:X d) {s:ℝ} (hs:0< s):
    Measure.map (fun x:X d=>c+s • x) volume=
      ENNReal.ofReal ((s^d)⁻¹) • volume:=by
  have hm:Measurable (fun x:X d=>s • x):=measurable_id.const_smul s
  have ha:Measurable (fun x:X d=>c+x):=measurable_const.add measurable_id
  change Measure.map ((fun x:X d=>c+x) ∘ fun x:X d=>s • x) volume=_
  rw [←Measure.map_map ha hm,Measure.map_addHaar_smul volume hs.ne',
    finrank_euclideanSpace_fin,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)),
    Measure.map_smul _ ha.aemeasurable, (measurePreserving_add_left (volume:Measure (X d)) c).map_eq]

lemma affine_closedBall_preimage (c:X d) {s:ℝ} (hs:0< s) :
    (fun x:X d=>c+s • x) ⁻¹' closedBall c s=closedBall 0 1:=by
  ext x
  change c+s • x∈closedBall c s ↔ x∈closedBall 0 1
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_zero_right,
    add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
  constructor
  · intro H;exact (mul_le_mul_iff_of_pos_left hs).mp (by simpa only [mul_one] using H)
  · intro H;simpa only [mul_one] using mul_le_mul_of_nonneg_left H hs.le

/-- True restricted affine substitution, normalized exactly by s^d. -/
theorem affineLIntegral_closedBall (c:X d) {s:ℝ} (hs:0< s)
    {F:X d→ℝ≥0∞} (hm:Measurable F):
    (∫⁻x in closedBall c s,F x ∂volume)=ENNReal.ofReal (s^d)*
      ∫⁻x in closedBall (0:X d) 1,F (c+s • x) ∂volume:=by
  have H:=setLIntegral_map (μ:=(volume:Measure (X d))) (g:=fun x:X d=>c+s • x) (s:=closedBall c s)
    measurableSet_closedBall hm ((measurable_id.const_smul s).const_add c)
  rw [affineMap_volume c hs,Measure.restrict_smul,lintegral_smul_measure,
    affine_closedBall_preimage c hs] at H
  rw [←H,smul_eq_mul,←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hs.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),ENNReal.ofReal_one,one_mul]

end
end R17

end

/-! ## R17.ActualGridOscillation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

def coordinatePacketCost {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑i:Fin d,∑j:GridPacketIndex d M k,errorCost (localErrorWitness
    (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
    (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j)

lemma coordinatePacketCost_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ coordinatePacketCost hg hgc hs M k S:=by
  unfold coordinatePacketCost
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)

lemma maxReal_mono_aperture_bounded {f:X d→ℝ} {A α B:ℝ} (hA:α ≤ A)
    (hB:0 ≤ B) (hf:∀z,f z ≤ B) (x:X d):
    maxReal α f x ≤ maxReal A f x:=by
  unfold maxReal
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hf A x))
    (R136.posMax_mono_alpha hA _ x)

def gridOscillationConstant (d:ℕ) (A H:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (2*max 1 (bumpBallRatio d)) *
    volume (closedBall (0:X d) 1)^((potentialExponent d-1)/potentialExponent d) *
    (maximalStrongConstant d A (potentialExponent d))^(1/potentialExponent d) *
    gridPotentialConstant d H

lemma gridOscillationConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1 ≤ d) (A H:ℝ):
    gridOscillationConstant d A H<⊤:=by
  have hp:=potentialExponent_gt_one hd
  unfold gridOscillationConstant
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith)) measure_closedBall_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith)) ENNReal.ofReal_ne_top))
    (potentialPacketConstant_finite d hd _ _ _ _)

variable {I:Type*} [Fintype I] [Nonempty I]

lemma sampleDiameter_measurable {F:I→X d→ℝ} (hF:∀i,Measurable (F i)):
    Measurable (finiteSampleDiameter F):=by
  unfold finiteSampleDiameter
  exact Measurable.iSup fun p:I×I=>(hF p.1).sub (hF p.2) |>.abs

lemma finiteSampleDiameter_nonneg (F:I→X d→ℝ) (x:X d):
    0 ≤ finiteSampleDiameter F x:=by
  let i:I:=Classical.choice (inferInstance:Nonempty I)
  have H:|F i x-F i x| ≤ finiteSampleDiameter F x:=
    le_csSup (Set.finite_range _).bddAbove ⟨(i,i),rfl⟩
  simpa only [sub_self,abs_zero] using H

lemma sampleDiameter_pair_le (F:I→X d→ℝ) (x:X d) (i j:I):
    |F i x-F j x| ≤ finiteSampleDiameter F x:=
  le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

/-- True local oscillation estimate for any finite family of actual
finer band maxima and convolution samples. Every local radius bound,
partition and affine Jacobian appears as a literal geometric premise.
In particular no assumed oscillation or kernel comparison is used. -/
theorem actualGrid_localOscillation {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y ≠ 0→∀i,|y i| ≤ s₀*(M:ℝ))
    (c:X d) {H A α L:ℝ} (hH:0 ≤ H) (hd:1 ≤ d)
    (hα:0 ≤ α) (ha:α ≤ A) (hLp:0 < L) (hL:2*A+4 ≤ L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i| ≤ H*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (F:I→X d→ℝ) (hF:∀i,Measurable (F i))
    (hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0 < r ∧ r ≤ 2*physicalScale s₀ k/L) ∧ F i=signedBand J α g) ∨
      (∃r:ℝ,0 < r ∧ r ≤ physicalScale s₀ k ∧ F i=bumpAverage r g)):
    let s:=physicalScale s₀ k
    (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ gridOscillationConstant d A H*ENNReal.ofReal (coordinatePacketCost hg hgc hs M k S):=by
  let s:=physicalScale s₀ k
  have hs':0 < s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let C:=∫z,normalizedBump 1 z*G z ∂volume
  let U:=closedBall (0:X d) 3
  let Q:=closedBall (0:X d) 1
  let F':I→X d→ℝ:=fun i x=>F i (c+s • x)
  let T:=max 1 (bumpBallRatio d)
  have hGc:=normalizedInput_compact hgc c hs'
  have hG:= (normalizedInput_contDiff hg c s).continuous
  obtain ⟨B,hB⟩:=hGc.exists_bound_of_continuous hG
  let B':ℝ:=max B 0+|C|
  have hB':0 ≤ B':=add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hb:∀z∈U,|G z-C| ≤ B':=by
    intro z _
    exact (abs_sub (G z) C).trans (add_le_add_left ((by simpa [Real.norm_eq_abs] using hB z : |G z| ≤ B).trans (le_max_left _ _)) _)
  have hfb:∀z,U.indicator (fun z=>|G z-C|) z ≤ B':=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB'
  have hfI:Integrable (U.indicator (fun z=>|G z-C|)) volume:=by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hG.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hT:0 ≤ T:=(by norm_num:(0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hv:∀x∈Q,∀i,|F' i x-C| ≤ T*maxReal A (U.indicator (fun z=>|G z-C|)) x:=by
    intro x hx i
    have Hmono:=maxReal_mono_aperture_bounded ha hB' hfb x
    have hMA:0 ≤ maxReal A (U.indicator (fun z=>|G z-C|)) x:=ENNReal.toReal_nonneg
    rcases hFam i with ⟨J,hJ,hJn,hJr,he⟩|⟨r,hr,hru,he⟩
    · let J':Set ℝ:=(fun r:ℝ=>s⁻¹*r) '' J
      have hJ':IsCompact J':=hJ.image (by fun_prop)
      have hJn':J'.Nonempty:=hJn.image _
      have hJr':∀r∈J',0 < r∧r ≤ 2/L:=by
        rintro t ⟨r,hr,rfl⟩
        refine ⟨mul_pos (inv_pos.mpr hs') (hJr r hr).1,?_⟩
        have H:=(hJr r hr).2
        apply (le_div_iff₀ hLp).mpr
        apply (mul_le_mul_iff_of_pos_left hs').mp
        have heq:s*(s⁻¹*r*L)=r*L:=by rw [←mul_assoc s (s⁻¹*r),←mul_assoc s s⁻¹,mul_inv_cancel₀ hs'.ne',one_mul]
        rw [heq]
        exact (le_div_iff₀ hLp).mp (by simpa [s,mul_comm] using H)
      have he':F' i x=signedBand J' α G x:=by
        change F i (c+s • x)=_
        rw [he,←signedBand_normalizedInput c x g J α hs']
      rw [he']
      refine (signedBand_local_abs_le_max hG measurableSet_closedBall C hB' hb hα hJ' hJn'
        (fun r hr=>(hJr' r hr).1) x (fun r hr y hy=>
          normalized_sample_ball hα ha hL hLp (hJr' r hr).1 (hJr' r hr).2 hx hy)).trans ?_
      exact Hmono.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (bumpBallRatio d)) hMA)
    · have he':F' i x=bumpAverage (s⁻¹*r) G x:=by
        change F i (c+s • x)=_
        rw [he,←bumpAverage_normalizedInput c x g r hs']
      rw [he']
      have hr':0 < s⁻¹*r:=mul_pos (inv_pos.mpr hs') hr
      have hru':s⁻¹*r ≤ 1:=by
        have H:=mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hs'.le)
        change s⁻¹*r ≤ s⁻¹*s at H
        simpa [hs'.ne'] using H
      refine (bumpAverage_local_abs_le_max hG measurableSet_closedBall C hB' hb hα hr' (normalized_bump_ball hru' hx)).trans ?_
      exact mul_le_mul (le_max_right _ _) Hmono ENNReal.toReal_nonneg (bumpBallRatio_nonneg d |>.trans (le_max_right _ _))
  have hPot:=actualGrid_normalizedPotential hg hgc hs M k S hbox c hH hd hS hpart
  let D:=coordinatePacketCost hg hgc hs M k S
  have hpot':realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>G x-C) ≤ gridPotentialConstant d H*ENNReal.ofReal ((s*(s^d)⁻¹)*D):=hPot
  have Hosc:=finiteSampleDiameter_integral_bound (F:=F') (Q:=Q) (U:=U)
    measurableSet_closedBall measurableSet_closedBall hG.measurable C hfI (hα.trans ha)
    (potentialExponent_gt_one hd) hT hv _ hpot'
  have hm:Measurable (fun x=>ENNReal.ofReal (finiteSampleDiameter F x/s)):=
    ((sampleDiameter_measurable hF).div_const s).ennreal_ofReal
  have hEq:∀x,finiteSampleDiameter F' x=finiteSampleDiameter F (c+s • x):=fun _=>rfl
  change (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ _
  rw [affineLIntegral_closedBall c hs' hm]
  have he:∀x,ENNReal.ofReal (finiteSampleDiameter F (c+s • x)/s)=
      ENNReal.ofReal s⁻¹*ENNReal.ofReal (finiteSampleDiameter F' x):=by
    intro x
    rw [hEq,←ENNReal.ofReal_mul (inv_nonneg.mpr hs'.le)]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right Hosc _) _).trans_eq ?_
  have hD:0 ≤ D:=coordinatePacketCost_nonneg hg hgc hs M k S
  rw [ENNReal.ofReal_mul (mul_nonneg hs'.le (inv_nonneg.mpr (pow_nonneg hs'.le _))),ENNReal.ofReal_mul hs'.le]
  unfold gridOscillationConstant
  have hscale:ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹)=1:=by
    rw [←ENNReal.ofReal_mul (pow_nonneg hs'.le _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)),
      ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)) hs'.le)]
    have he:s^d*s⁻¹*s*(s^d)⁻¹=1:=by field_simp [hs'.ne']
    rw [he,ENNReal.ofReal_one]
  change _=ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
    maximalStrongConstant d A (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D
  calc
    _=(ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹))*
      (ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
        maximalStrongConstant d A (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D):=by ac_rfl
    _=_:=by rw [hscale,one_mul]

end
end R17

end

/-! ## R17.DyadicSamples -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Probability averaging of the actual compact input preserves its
global Lipschitz constant. -/
theorem bumpAverage_lipschitz (r:ℝ) {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (hS:HasCompactSupport g):
    LipschitzWith K (bumpAverage r g):=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hg.continuous
  have hI:∀x:X d,Integrable (fun z=>g (x-r • z)) μ:=by
    intro x
    exact (integrable_const B).mono' (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hB _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫z,g (x-r • z) ∂μ)-(∫z,g (y-r • z) ∂μ)|≤_
  rw [←integral_sub (hI x) (hI y),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:=integral_mono ((hI x).sub (hI y)).norm (integrable_const ((K:ℝ)*dist x y))
    (fun z=>by simpa [Real.dist_eq,Real.norm_eq_abs,dist_sub_right] using hg.dist_le_mul (x-r • z) (y-r • z))
  simpa using H

lemma bumpAverage_compact (r:ℝ) {g:X d→ℝ} (hS:HasCompactSupport g):
    HasCompactSupport (bumpAverage r g):=by
  obtain ⟨R,hR⟩:= (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) (R+|r|))
  intro x hx
  by_contra hbad
  have H:R+|r| < ‖x‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using hbad
  have hz:∀ᵐz ∂bumpLaw d 1,g (x-r • z)=0:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) (by norm_num:(0:ℝ)<1)] with z hz
    by_contra hn
    have hY:‖x-r • z‖≤ R:=by simpa using hR (subset_tsupport _ hn)
    have Htri:=norm_add_le (x-r • z) (r • z)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at Htri
    have HZ:‖z‖<1:=by simpa using hz
    linarith [mul_le_mul_of_nonneg_left HZ.le (abs_nonneg r)]
  exact hx (integral_eq_zero_of_ae hz)

/-- Use full dyadic radius bands. This avoids endpoint clipping and is
sufficient for an increasing all-radii BV exhaustion. -/
def dyadicRadius (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):ℝ:=forwardScale s₀ N k/L

def dyadicBand (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):Set ℝ:=
  Set.Icc (dyadicRadius s₀ N L k) (2*dyadicRadius s₀ N L k)

lemma dyadicRadius_pos {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N k:ℕ):0< dyadicRadius s₀ N L k:=
  div_pos (forwardScale_pos hs N k) hL

lemma dyadicRadius_half (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):
    dyadicRadius s₀ N L (k+1)=dyadicRadius s₀ N L k/2:=by
  unfold dyadicRadius
  rw [forwardScale_half]
  ring

lemma dyadicBand_nonempty {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N k:ℕ):
    (dyadicBand s₀ N L k).Nonempty:=⟨_,le_rfl,by linarith [dyadicRadius_pos hs hL N k]⟩

lemma dyadicRadius_mono {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N:ℕ) {k l:ℕ} (hkl:k≤ l):
    dyadicRadius s₀ N L l ≤ dyadicRadius s₀ N L k:=
  halvingScale_mono (dyadicRadius s₀ N L) (dyadicRadius_pos hs hL N) (dyadicRadius_half s₀ N L) hkl

lemma dyadicBand_cover {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N:ℕ):
    ∀k:ℕ,⋃j∈(Finset.range (k+1):Set ℕ),dyadicBand s₀ N L j=
      Set.Icc (dyadicRadius s₀ N L k) (2*dyadicRadius s₀ N L 0):=by
  intro k
  induction k with
  | zero=>ext t;simp [dyadicBand]
  | succ k ih=>
    rw [Finset.range_add_one,Finset.coe_insert,Set.biUnion_insert,ih]
    let r:=dyadicRadius s₀ N L
    have hp:∀j,0< r j:=dyadicRadius_pos hs hL N
    have hhalf:r (k+1)=r k/2:=dyadicRadius_half s₀ N L k
    have hm:=dyadicRadius_mono hs hL N (Nat.zero_le k)
    ext t
    simp only [dyadicBand,Set.mem_union,Set.mem_Icc]
    change (r (k+1)≤ t∧t≤2*r (k+1)) ∨ (r k≤ t∧t≤2*r 0) ↔ r (k+1)≤ t∧t≤2*r 0
    rw [hhalf]
    constructor
    · rintro (h|h) <;> constructor <;> linarith [hp k,hp 0]
    · intro h
      by_cases hk':t≤ r k
      · left;constructor <;> linarith [h.1,h.2,hk']
      · right;constructor <;> linarith [h.1,h.2]

lemma signedBand_mono_radius {g:X d→ℝ} (hg:Continuous g) {α:ℝ} (hα:0≤α)
    {J J':Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (hJ':IsCompact J')
    (hsub:J⊆J') (x:X d):signedBand J α g x ≤ signedBand J' α g x:=by
  obtain ⟨p,hp,h⟩:=band_exists_maximizer g hg hJ hJn hα x
  rw [h]
  exact band_ge_value g hg hJ' α x ⟨hsub hp.1,hp.2⟩

def dyadicG (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  signedBand (dyadicBand s₀ N L k) α g

def dyadicH (s₀:ℝ) (N:ℕ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  bumpAverage (forwardScale s₀ N k) g

def dyadicW (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  signedBand ({2*dyadicRadius s₀ N L k}:Set ℝ) α g

lemma dyadicW_current {s₀ L α:ℝ} (hs:0< s₀) (hL:0< L) (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N k:ℕ) (x:X d):
    dyadicW s₀ N L α g k x ≤ dyadicG s₀ N L α g k x:=by
  apply signedBand_mono_radius hg hα isCompact_singleton (singleton_nonempty _) isCompact_Icc
  intro r hr
  rcases Set.mem_singleton_iff.mp hr with rfl
  exact ⟨by linarith [dyadicRadius_pos hs hL N k],le_rfl⟩

lemma dyadicW_previous {s₀ L α:ℝ} (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N k:ℕ) (x:X d) (hk:0< k)
    (hs:0< s₀) (hL:0< L):
    dyadicW s₀ N L α g k x ≤ dyadicG s₀ N L α g (k-1) x:=by
  apply signedBand_mono_radius hg hα isCompact_singleton (singleton_nonempty _) isCompact_Icc
  intro r hr
  rcases Set.mem_singleton_iff.mp hr with rfl
  have H:=dyadicRadius_half s₀ N L (k-1)
  rw [show k-1+1=k by omega] at H
  exact ⟨by linarith [H],by linarith [H,dyadicRadius_pos hs hL N (k-1)]⟩

/-- True full dyadic band maximum equals the actual signed aperture
supremum over the entire compact radius interval. -/
theorem dyadicG_fullBand {s₀ L α:ℝ} (hs:0< s₀) (hL:0< L) (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N:ℕ):
    blockMaximum (dyadicG s₀ N L α g) 0 N=
      signedBand (Set.Icc (dyadicRadius s₀ N L N) (2*dyadicRadius s₀ N L 0)) α g:=by
  funext x
  let J:=Set.Icc (dyadicRadius s₀ N L N) (2*dyadicRadius s₀ N L 0)
  have hJn:J.Nonempty:=⟨_,le_rfl,by linarith [dyadicRadius_mono hs hL N (Nat.zero_le N),dyadicRadius_pos hs hL N 0]⟩
  have H:(⋃j∈(Finset.range (N+1):Set ℕ),dyadicBand s₀ N L j)=J:=dyadicBand_cover hs hL N N
  apply le_antisymm
  · obtain ⟨k,hk,h⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) (dyadicG s₀ N L α g) x
    change blockMaximum (dyadicG s₀ N L α g) 0 N x=dyadicG s₀ N L α g k x at h
    rw [h]
    apply signedBand_mono_radius hg hα isCompact_Icc (dyadicBand_nonempty hs hL N k) isCompact_Icc
    intro r hr
    change r∈J
    rw [←H]
    exact Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2),hr⟩
  · obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg (J:=J) isCompact_Icc hJn hα x
    have hr:p.1∈J:=hp.1
    rw [←H] at hr
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr
    change signedBand J α g x≤_
    rw [he]
    exact (band_ge_value g hg (J:=dyadicBand s₀ N L k) isCompact_Icc α x ⟨hr',hp.2⟩).trans
      (blockMaximum_ge (dyadicG s₀ N L α g) (i:=0) (k:=N) (j:=k) (Nat.zero_le k) (by have H:=mem_range.mp hk;omega) x)

def finerSample (G H W:ℕ→X d→ℝ) (N k:ℕ) (i:Fin (N+1-k)×Fin 3):X d→ℝ:=
  if i.2=0 then G (k+i.1.val) else if i.2=1 then H (k+i.1.val) else W (k+i.1.val)

def finerDiameter (G H W:ℕ→X d→ℝ) (N k:ℕ):X d→ℝ:=
  finiteSampleDiameter (finerSample G H W N k)

lemma finerDiameter_bound_current (G H W:ℕ→X d→ℝ) (N k:ℕ) (hk:k≤ N) (x:X d):
    |G k x-H k x| ≤ finerDiameter G H W N k x ∧ |G k x-W k x| ≤ finerDiameter G H W N k x:=by
  letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
  let i:Fin (N+1-k):=⟨0,by omega⟩
  constructor
  · simpa [finerDiameter,finerSample,i] using sampleDiameter_pair_le (finerSample G H W N k) x (i,0) (i,1)
  · simpa [finerDiameter,finerSample,i] using sampleDiameter_pair_le (finerSample G H W N k) x (i,0) (i,2)

lemma finiteSampleDiameter_integrable {I:Type*} [Fintype I] [Nonempty I] {F:I→X d→ℝ}
    (hm:∀i,Measurable (F i)) (hI:∀i,Integrable (F i) volume):
    Integrable (finiteSampleDiameter F) volume:=by
  have H:Integrable (fun x=>2*∑i,|F i x|) volume:=
    (integrable_finsetSum _ (fun i _=>(hI i).abs)).const_mul 2
  apply H.mono' (sampleDiameter_measurable hm).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (finiteSampleDiameter_nonneg F x)]
  exact finiteSampleDiameter_le (F:=F) (x:=x) (c:=0) (M:=∑i,|F i x|)
    (fun i=>by simpa only [sub_zero] using single_le_sum (f:=fun j=>|F j x|) (fun j _=>abs_nonneg _) (mem_univ i))

end
end R17

end

/-! ## R17.ActualTotalErrorCharge -/

@[expose] public section

namespace R17
open MeasureTheory Real Finset
open scoped ENNReal NNReal Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def directionalLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
    composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc w hs M l z

lemma directionalLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ directionalLocalCharge hg hgc w hs M k S:=
  sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (by positivity)
    (sum_nonneg fun _ _=>mul_nonneg
      (composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _)
      (directionalFineErrorNorm_nonneg hg hgc w hs M _ _))

lemma directionalLocalCharge_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M:ℕ) (hM:0 < M) (N L:ℕ):
    (∑k∈range (N+1),∑p:LatticeIndex d M,directionalLocalCharge hg hgc w hs M k (gridNeighborhood L p)) ≤ 4*((2*(L:ℝ)+1)^d)*‖w‖*(∫y,‖gradient g y‖ ∂volume):=by
  let W:=fun (_:ℕ) (p q:LatticeIndex d M)=>if q∈gridNeighborhood L p then (1:ℝ) else 0
  have hW:∀k p q,0 ≤ W k p q:=by intro k p q;unfold W;split_ifs <;>norm_num
  have hcol:∀k q,∑p,W k p q ≤ (2*(L:ℝ)+1)^d:=by
    intro k q
    have he:∀p:LatticeIndex d M,W k p q=if p∈gridNeighborhood L q then 1 else 0:=by
      intro p
      unfold W
      by_cases h:q∈gridNeighborhood L p
      · simp [h,(gridNeighborhood_symm L p q).mp h]
      · have hn:p∉gridNeighborhood L q:=fun H=>h ((gridNeighborhood_symm L p q).mpr H)
        simp [h,hn]
    simp_rw [he,←sum_filter]
    rw [sum_const, nsmul_eq_mul,mul_one]
    have HH:univ.filter (fun p:LatticeIndex d M=>p∈gridNeighborhood L q)=gridNeighborhood L q:=by ext p;simp
    rw [HH]
    exact_mod_cast gridNeighborhood_card L q
  let E:=directionalFineErrorNorm hg hgc w hs M
  have H:=finiteErrorCharge_total (r:=(3/4:ℝ)) (by norm_num) (by norm_num)
    (C:=(2*(L:ℝ)+1)^d) (by positivity) W (actualGridWeight s₀ M) E hW hcol
    (fun _ _ _=>interpolationCoeff_nonneg _ _ _) (actualGridWeight_columns hs hM)
    (fun k q=>directionalFineErrorNorm_nonneg hg hgc w hs M k q) N
  have he:∀k p,finiteErrorCharge (3/4) W (actualGridWeight s₀ M) E k p=
      directionalLocalCharge hg hgc w hs M k (gridNeighborhood L p):=by
    intro k p
    unfold finiteErrorCharge directionalLocalCharge W E
    simp_rw [ite_mul,one_mul,zero_mul,←sum_filter]
    have HH:univ.filter (fun q:LatticeIndex d M=>q∈gridNeighborhood L p)=gridNeighborhood L p:=by ext q;simp
    rw [HH]
  simp_rw [he] at H
  refine H.trans ?_
  have hN:=directionalFineErrorNorm_total hg hgc w hs M hM N
  have H1:=mul_le_mul_of_nonneg_left hN (show 0 ≤ (2*(L:ℝ)+1)^d*(1-(3/4:ℝ))⁻¹ by positivity)
  refine H1.trans_eq ?_
  norm_num
  ring

/-- Total D_p for the actual finite family of coordinate and cone
directions. The finite family, the scalar cancellation packets, all
composed refinement weights and the receiver neighborhood are literal. -/
theorem actualLocalCharge_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M:ℕ) (hM:0 < M) (N L:ℕ)
    {J:Type*} [Fintype J] (v:J→X d):
    (∑k∈range (N+1),∑p:LatticeIndex d M,∑j:J,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p)) ≤ 4*((2*(L:ℝ)+1)^d)*(∑j,‖v j‖)*(∫y,‖gradient g y‖ ∂volume):=by
  rw [sum_comm]
  -- Move the direction index past both finite level and receiver sums.
  have he:(∑p:LatticeIndex d M,∑k∈range (N+1),∑j:J,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p))=
      ∑j:J,∑k∈range (N+1),∑p:LatticeIndex d M,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p):=by
    calc
      _=∑p:LatticeIndex d M,∑j:J,∑k∈range (N+1),directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p):=by
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
      _=_:=by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
  rw [he]
  refine (sum_le_sum fun j _=>directionalLocalCharge_total hg hgc (v j) hs M hM N L).trans_eq ?_
  rw [←sum_mul,←mul_sum]

end
end R17

end

/-! ## R17.ActualGridMeshReverse -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000

/-- Mesh enlargement for arbitrary compact aperture ranges. A small
receiver ball has physical radius s, while maximizing radii are in
[s/L,2s/L]. The local partition is required only in B(a,2s). -/
theorem grid_reverse_mesh_bound {n:ℕ} (hd:2≤ n+1) {amin A L:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hL:1≤ L) (hL':2*A+4≤ L) :
    ∃C:ℝ,0≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤ A)
      (g:X (n+1)→ℝ) (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M k:ℕ)
      (_:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty)
      (_:J⊆Icc (physicalScale s₀ k/L) (2*(physicalScale s₀ k/L)))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1)) (S:Finset (LatticeIndex (n+1) M))
      (_:∀x∈closedBall a (2*physicalScale s₀ k),
        ∑q∈S,tensorHat (physicalScale s₀ k) q.1 x=1),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) (physicalScale s₀ k) (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
      C*directionalErrorCost hg hgc hs M k S e i0 := by
  obtain ⟨C,hC,H⟩:=actual_singleScale_reverse_all_scales hd hamin hA (R:=L) (by linarith)
    (D:=L*((n+1:ℕ):ℝ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc K hLip s₀ hs M k hbox J hJ hJn hJsub e i0 a S hpart
  let s:=physicalScale s₀ k
  let r:=s/L
  have hLp:0< L:=by linarith
  have hR:0< r:=div_pos (physicalScale_pos hs k) hLp
  let f:=fun j:ConeIndex (n+1)=>fun y=>fderiv ℝ g y (coneVec e i0 j)
  have hm:∀j,Measurable (f j):=fun j=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hI:∀j,Integrable (f j) volume:=fun j=>scalar_directional_integrable hg hgc (coneVec e i0 j)
  let good:LatticeIndex (n+1) M→Bool:=goodGridLabel e i0 s g
  let σ:=fun j=>localPositiveDensity (hm j) (hI j) hs M k S good
  let β:=fun j=>localErrorPacket (hm j) (hI j) hs M k S good
  let E:∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (s*((n+1:ℕ):ℝ)):=
    fun j i=>localErrorWitness (hm j) (hI j) hs M k S good i
  have hσn:∀j x,0≤σ j x:=by
    intro j
    apply localPositive_nonneg
    intro q hq hgood
    have hθ:‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4:=by
      simpa [good,goodGridLabel] using hgood
    exact directional_residual_nonnegative hg hgc hs M hbox (e i0) (coneVec e i0 j) k q
      (coneVec_close_nonneg e i0 _ hθ j)
  have hσI:∀j,Integrable (σ j) volume:=fun j=>localPositive_integrable (hm j) (hI j) hs M k S good
  have hdec:∀j,∀x∈closedBall a (r*(L+2*A+4)),
      fderiv ℝ g x (coneVec e i0 j)=σ j x+∑i,β j i x:=by
    intro j x hx
    exact localGrid_packet_identity (hm j) (hI j) hs M k S good
      (scalar_directional_box hbox (coneVec e i0 j)) x (hpart x (closedBall_subset_closedBall (by
        change r*(L+2*A+4)≤2*s
        have H:r*L=s:=div_mul_cancel₀ _ hLp.ne'
        nlinarith [mul_le_mul_of_nonneg_left hL' hR.le]) hx))
  have hD:r*(L*((n+1:ℕ):ℝ))=s*((n+1:ℕ):ℝ):=by unfold r;field_simp [hLp.ne']
  let E':∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (r*(L*((n+1:ℕ):ℝ))):=
    fun j i=>⟨(E j i).integrable,(E j i).scale,(E j i).scale_pos,(E j i).scale_le,(E j i).anchor,
      (fun x hx=>by rw [hD];exact (E j i).support_diameter x hx),(E j i).zero_mass⟩
  have hcost:∀j i,errorCost (E' j i)=errorCost (E j i):=by
    intro j i
    rfl
  have H0:=H α hαmin hαA r hR g hg hgc hLip J hJ hJn hJsub e i0 a σ β E' hσn hσI hdec
  simp_rw [hcost] at H0
  have heq:r*L=s:=div_mul_cancel₀ _ hLp.ne'
  rw [heq] at H0
  exact H0


end
end R17

end

/-! ## R17.ActualLocalCosts -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

def coordinateLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑i:Fin d,directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S

lemma coordinateLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ coordinateLocalCharge hg hgc hs M k S:=
  sum_nonneg fun i _=>directionalLocalCharge_nonneg hg hgc _ hs M k S

theorem coordinatePacketCost_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ)):
    coordinatePacketCost hg hgc hs M k S ≤
      (d:ℝ)*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+
        coordinateLocalCharge hg hgc hs M k S:=by
  unfold coordinatePacketCost coordinateLocalCharge
  let A:=∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g)
  let C:=fun i:Fin d=>directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S
  change _≤(d:ℝ)*A+∑i,C i
  have H:∀i:Fin d,(∑j:GridPacketIndex d M k,errorCost (localErrorWitness
      (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
      (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j))≤ A+C i:=by
    intro i
    refine (localPacketCost_sum (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)
      (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false)).trans ?_
    have he:S.filter (fun q=>(fun _:LatticeIndex d M=>false) q=false)=S:=by ext q;simp
    rw [he]
    apply add_le_add_left
    unfold A
    apply sum_le_sum
    intro q _
    have H:=directionalResidual_norm_bound hg hgc (EuclideanSpace.single i 1) hs M k q hbox
    simpa [EuclideanSpace.single, PiLp.norm_single] using H
  refine (sum_le_sum fun i _=>H i).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma coordinate_gradient_eq (g:X d→ℝ) (x:X d) (i:Fin d):
    gradient g x i=fderiv ℝ g x (EuclideanSpace.single i 1):=by
  rw [←gradient_directional_inner,InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_left]
  simp

/-- Actual full gradient L1 convolution estimate in the true local
receiver, after summing its coordinate directional cancellation. -/
theorem grid_bump_gradient_L1 {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hpart:∀y∈U,∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (hball:∀x∈Q,ball x (physicalScale s₀ k)⊆U):
    (∫⁻x in Q,ENNReal.ofReal ‖gradient (bumpAverage (physicalScale s₀ k) g) x‖ ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*
      ((d:ℝ)*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+coordinateLocalCharge hg hgc hs M k S)):=by
  let F:=bumpAverage (physicalScale s₀ k) g
  let a:=∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g)
  let D:=fun i:Fin d=>directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S
  have ha:0 ≤ a:=sum_nonneg fun q _=>gridMass_nonneg _ _ _
  have hD:∀i,0 ≤ D i:=fun i=>directionalLocalCharge_nonneg hg hgc _ hs M k S
  have H:∀x,ENNReal.ofReal ‖gradient F x‖≤∑i:Fin d,ENNReal.ofReal |fderiv ℝ F x (EuclideanSpace.single i 1)|:=by
    intro x
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (euclidean_norm_le_coord_sum _).trans_eq ?_
    simp_rw [coordinate_gradient_eq]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_finsetSum univ (fun i _=>(measurable_fderiv_apply_const ℝ F (EuclideanSpace.single i 1)).abs.ennreal_ofReal)]
  have H1:∀i:Fin d,(∫⁻x in Q,ENNReal.ofReal |fderiv ℝ F x (EuclideanSpace.single i 1)| ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*(a+D i)):=by
    intro i
    simpa [F,a,D,directionalLocalCharge,EuclideanSpace.single, PiLp.norm_single] using
      grid_bump_directional_L1 hg hgc (EuclideanSpace.single i 1) hs M k S hbox hQ hpart hball
  refine (sum_le_sum fun i _=>H1 i).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (actualBumpCostConstant_nonneg d) (add_nonneg ha (hD i))),←mul_sum]
  congr 2
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end
end R17

end

/-! ## R17.ActualSpatialWeights -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma spatialMarginals_measurable (P:ℕ→I→I→X d→ℝ) (u:I→ℝ)
    (hm:∀l i j,Measurable (P l i j)):∀k i,Measurable (fun x=>marginals (fun l a b=>P l a b x) u k i):=by
  intro k
  induction k with
  | zero=>intro i;exact measurable_const
  | succ k ih=>
    intro i
    change Measurable (fun x=>∑j,marginals (fun l a b=>P l a b x) u k j*P k j i x)
    exact Finset.measurable_sum _ (fun j _=>(ih j).mul (hm k j i))

lemma gridLabelMarginal_measurable (s:ℕ→ℝ) (hs:∀k,0< s k) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (n:I):Measurable (gridLabelMarginal s τ z₀ lab Θ ν u k n):=by
  apply spatialMarginals_measurable
  intro l i j
  obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
  exact hK.continuous.measurable

lemma gridMixedRate_measurable (s:ℝ) (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:LatticeIndex d M→X d) (k:ℕ) (i:I):
    Measurable (fun x=>gridMixedRate s τ z₀ lab Θ k x i):=by
  unfold gridMixedRate
  split_ifs
  · exact measurable_const
  · unfold gridReplacementRate replacementRate
    apply Finset.measurable_sum
    intro q _
    obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ q
    exact hK.continuous.measurable.mul measurable_const

lemma gridExpectedCost_measurable (s:ℕ→ℝ) (hs:∀k,0< s k) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (k:ℕ):
    Measurable (gridExpectedCost s τ z₀ lab Θ ν u k):=by
  unfold gridExpectedCost gridMixedCost
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · apply spatialMarginals_measurable
    intro l i j
    obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
    exact hK.continuous.measurable
  · apply (gridMixedRate_measurable (s k) (hs k) τ z₀ lab (Θ k) k i).add
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun j _=>(measurable_fderiv ℝ _).norm)

def gridSpatialWeight (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (x:X d):ℝ:=
  pastDecay (fun l=>gridExpectedCost s τ z₀ lab Θ ν u l x) (k+1)

lemma gridSpatialWeight_measurable (s:ℕ→ℝ) (hs:∀k,0< s k) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (k:ℕ):
    Measurable (gridSpatialWeight s τ z₀ lab Θ ν u k):=by
  unfold gridSpatialWeight
  simp_rw [pastDecay_sum_formula]
  exact Finset.measurable_sum _ (fun l _=>measurable_const.mul (gridExpectedCost_measurable s hs τ z₀ lab Θ ν u l))

lemma gridSpatialWeight_nonneg (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤ u i) (k:ℕ) (x:X d):
    0 ≤ gridSpatialWeight s τ z₀ lab Θ ν u k x:=
  pastDecay_nonneg _ (fun l=>gridExpectedCost_nonneg s hs hτ z₀ lab Θ ν u hu l x) _

lemma gridReceiverSup_nonneg (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ):
    0 ≤ gridReceiverSup s τ z₀ lab Θ ν u N k q j:=by
  unfold gridReceiverSup
  apply le_csSup
  · refine ⟨rowCap d,?_⟩
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|⟨y,hy,rfl⟩
    · unfold rowCap;positivity
    · exact min_le_left _ _
  · exact Set.mem_insert _ _

lemma spatialReceiverCharge_nonneg (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M):
    0 ≤ spatialReceiverCharge s τ z₀ lab Θ ν u N k q:=
  pastDecay_nonneg _ (gridReceiverSup_nonneg s τ z₀ lab Θ ν u N k q) _

/-- The actual geometric derivative/start weight is controlled on each
valid mesh receiver simultaneously by the uniform cap and by each true
neighboring receiver sup, with the correct a.e. differentiability guard. -/
theorem gridSpatialWeight_local (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (N k:ℕ) (hk:k≤ N) {B:ℝ} (hd:0< d) (hpad:B+4*s k< s k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (s k) B) (j:Subcell d):
    ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
      gridSpatialWeight s τ z₀ lab Θ ν u k x≤2*rowCap d ∧
        ∀q∈gridNeighborhood 5 p,gridSpatialWeight s τ z₀ lab Θ ν u k x ≤ spatialReceiverCharge s τ z₀ lab Θ ν u N k q:=by
  have Hgood:=gridGoodPoint_ae s hs z₀ N
  filter_upwards [ae_restrict_of_ae Hgood,ae_restrict_mem measurableSet_closedBall] with x hdiff hx
  have hxin:∀l≤ k,∀i,|x i| < s l*(M:ℝ):=by
    intro l hl i
    have h1:=meshBall_coordinate_near (hs k) hd p j hx i
    have hp':gridCenter (s k) p.1∈coordinateBox d (B+2*s k):=(mem_filter.mp hp).2
    have h2:=abs_sub_le (x i) (gridCenter (s k) p.1 i) 0
    rw [sub_zero,sub_zero] at h2
    have H:|x i|< s k*(M:ℝ):=by linarith only [h1,h2,hp' i,hpad]
    exact H.trans_le (mul_le_mul_of_nonneg_right (halvingScale_mono s hs hhalf hl) (Nat.cast_nonneg _))
  have hcap:∀l≤ k,gridExpectedCost s τ z₀ lab Θ ν u l x ≤ rowCap d:=fun l hl=>
    gridExpectedCost_cap s hs hτ z₀ lab Θ ν u hu hum l x (hxin l hl) (hdiff l (hl.trans hk))
  constructor
  · let c:=fun l=>if l≤ k then gridExpectedCost s τ z₀ lab Θ ν u l x else 0
    have hc:∀l,c l ≤ rowCap d:=by
      intro l
      unfold c
      split_ifs with h
      · exact hcap l h
      · unfold rowCap;positivity
    have H:=pastDecay_le c (by unfold rowCap;positivity) hc (k+1)
    unfold gridSpatialWeight
    rw [pastDecay_sum_formula] at H ⊢
    refine H.trans' (le_of_eq ?_)
    apply sum_congr rfl
    intro l hl
    have h:l≤ k:=by have H:=mem_range.mp hl;omega
    simp [c,h]
  · intro q hq
    unfold gridSpatialWeight spatialReceiverCharge
    rw [pastDecay_sum_formula,pastDecay_sum_formula]
    apply sum_le_sum
    intro l hl
    have hh:l≤ k:=by have H:=mem_range.mp hl;omega
    exact mul_le_mul_of_nonneg_left
      (gridReceiverSup_ge s τ z₀ lab Θ ν u N k q l (validMesh_receiverCube (hs k) hd hq j hx) hdiff (hcap l hh))
      (by positivity)

end
end R17

end

/-! ## R17.ActualDyadicLocalOscillation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)]

lemma finerSample_measurable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l)):
    ∀i,Measurable (finerSample G H W N k i):=by
  intro i
  unfold finerSample
  split_ifs <;> first | exact hG _ | exact hH _ | exact hW _

lemma finerSample_integrable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Integrable (G l) volume) (hH:∀l,Integrable (H l) volume) (hW:∀l,Integrable (W l) volume):
    ∀i,Integrable (finerSample G H W N k i) volume:=by
  intro i
  unfold finerSample
  split_ifs <;> first | exact hG _ | exact hH _ | exact hW _

lemma finerDiameter_empty (G H W:ℕ→X d→ℝ) {N k:ℕ} (hk:N< k):
    finerDiameter G H W N k=0:=by
  have he:N+1-k=0:=by omega
  unfold finerDiameter finiteSampleDiameter
  funext x
  letI:IsEmpty (Fin (N+1-k)):=⟨fun i=>by have H:=i.isLt;omega⟩
  rw [Set.range_eq_empty]
  simp

lemma finerDiameter_measurable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l)):
    Measurable (finerDiameter G H W N k):=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact sampleDiameter_measurable (finerSample_measurable G H W N k hG hH hW)
  · rw [finerDiameter_empty G H W (by omega)]
    exact measurable_const

lemma finerDiameter_nonneg (G H W:ℕ→X d→ℝ) (N k:ℕ) (x:X d):
    0 ≤ finerDiameter G H W N k x:=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact finiteSampleDiameter_nonneg _ x
  · rw [finerDiameter_empty G H W (by omega)]
    rfl

lemma finerDiameter_integrable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l))
    (hGi:∀l,Integrable (G l) volume) (hHi:∀l,Integrable (H l) volume) (hWi:∀l,Integrable (W l) volume):
    Integrable (finerDiameter G H W N k) volume:=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact finiteSampleDiameter_integrable (finerSample_measurable G H W N k hG hH hW)
      (finerSample_integrable G H W N k hGi hHi hWi)
  · rw [finerDiameter_empty G H W (by omega)]
    exact integrable_zero _ _ _

/-- If every actual finer sample is zero at x the diameter is exactly
zero, not merely an upper bound involving the number of samples. -/
lemma finerDiameter_eq_zero (G H W:ℕ→X d→ℝ) (N k:ℕ) (x:X d)
    (h:∀l,k≤ l→l≤ N→G l x=0∧H l x=0∧W l x=0):
    finerDiameter G H W N k x=0:=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    apply le_antisymm _ (finerDiameter_nonneg _ _ _ _ _ _)
    refine (finiteSampleDiameter_le (c:=0) (M:=0) (x:=x) ?_).trans_eq (by norm_num)
    intro i
    have hi:k+i.1.val≤ N:=by have H:=i.1.isLt;omega
    have H:=h (k+i.1.val) (by omega) hi
    unfold finerSample
    split_ifs <;> simp_all
  · rw [finerDiameter_empty G H W (by omega)]
    rfl

def dyadicOscillationDensity (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ) (x:X d):ℝ:=
  ‖gradient (dyadicH s₀ N g k) x‖+
    finerDiameter (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k x/(forwardScale s₀ N k)

lemma dyadicOscillationDensity_nonneg {s₀:ℝ} (hs:0< s₀) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ) (x:X d):
    0 ≤ dyadicOscillationDensity s₀ N L α g k x:=
  add_nonneg (norm_nonneg _) (div_nonneg (finerDiameter_nonneg _ _ _ _ _ _) (forwardScale_pos hs N k).le)

lemma dyadicOscillationDensity_measurable {s₀ L α:ℝ} (hs:0< s₀) (hLp:0< L) (hα:0≤α)
    (N:ℕ) {g:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K g) (hgc:HasCompactSupport g) (k:ℕ):
    Measurable (dyadicOscillationDensity s₀ N L α g k):=by
  unfold dyadicOscillationDensity
  apply Measurable.add
  · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  · apply Measurable.div_const
    exact finerDiameter_measurable _ _ _ _ _
      (fun l=>(signedBand_lipschitz hG isCompact_Icc (dyadicBand_nonempty hs hLp N l) hα).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hG hgc).continuous.measurable)
      (fun l=>(signedBand_lipschitz hG isCompact_singleton (singleton_nonempty _) hα).continuous.measurable)

/-- All finer actual sampled balls and bump supports stay inside the
same physical padded receiver envelope. -/
lemma dyadicOscillationDensity_support {s₀ L A α:ℝ} (hs:0< s₀) (hLp:0< L)
    (hL:2*A+4≤ L) (hα:0≤α) (ha:α≤ A)
    (N:ℕ) {g:X d→ℝ} (hg:Continuous g) {B:ℝ} (hS:Function.support g⊆coordinateBox d B)
    (k:ℕ):
    Function.support (dyadicOscillationDensity s₀ N L α g k)⊆coordinateBox d (B+forwardScale s₀ N k):=by
  intro x hx
  by_contra hbad
  have hH:gradient (dyadicH s₀ N g k) x=0:=by
    by_contra hn
    exact hbad (coordinateBox_bound_gradient (bumpAverage_coordinate_support
      (r:=forwardScale s₀ N k) (s:=forwardScale s₀ N k) hS (forwardScale_pos hs N k).le le_rfl) hn)
  have hD:finerDiameter (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k x=0:=by
    apply finerDiameter_eq_zero
    intro l hkl hlN
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) hkl
    have H:∀r∈dyadicBand s₀ N L l,0< r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      refine ⟨(dyadicRadius_pos hs hLp N l).trans_le hr.1,hr.2.trans ?_⟩
      change 2*(forwardScale s₀ N l/L)≤2*forwardScale s₀ N k/L
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    have H':∀r∈({2*dyadicRadius s₀ N L l}:Set ℝ),0< r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      apply H
      exact ⟨by linarith [dyadicRadius_pos hs hLp N l],le_rfl⟩
    refine ⟨?_,?_,?_⟩
    · apply not_not.mp
      intro hn
      exact hbad (signedBand_coordinate_support hg hS hα ha hLp hL (forwardScale_pos hs N k) isCompact_Icc
        (dyadicBand_nonempty hs hLp N l) H hn)
    · apply not_not.mp
      intro hn
      exact hbad (bumpAverage_coordinate_support hS (forwardScale_pos hs N l).le hm hn)
    · apply not_not.mp
      intro hn
      exact hbad (signedBand_coordinate_support hg hS hα ha hLp hL (forwardScale_pos hs N k) isCompact_singleton
        (singleton_nonempty _) H' hn)
  exact hx (by simp [dyadicOscillationDensity,hH,hD])

def localOscillationRealConstant (d:ℕ) (A:ℝ):ℝ:=
  actualBumpCostConstant d+(gridOscillationConstant d A 6).toReal

lemma localOscillationRealConstant_nonneg (d:ℕ) (A:ℝ):
    0 ≤ localOscillationRealConstant d A:=add_nonneg (actualBumpCostConstant_nonneg d) ENNReal.toReal_nonneg

/-- Complete actual source (5.5), both gradient H and oscillation v,
on every valid physical mesh subcell, uniformly over the aperture. -/
theorem dyadicOscillation_local_cost {s₀ L A α:ℝ} (hs:0< s₀) (hLp:0< L)
    (hL:2*A+4≤ L) (hα:0≤α) (ha:α≤ A) (hd:0< d) (N k:ℕ) (hk:k≤ N)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ)) {B:ℝ}
    (hpad:B+8*forwardScale s₀ N k< forwardScale s₀ N k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell d):
    let s:=forwardScale s₀ N k
    let l:=N-k
    let S:=gridNeighborhood 5 p
    (∫⁻x in closedBall (subcellCenter s p j) s,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤
       ENNReal.ofReal (localOscillationRealConstant d A*
         (coordinateLocalCharge hg hgc hs M l S+(d:ℝ)*∑q∈S,forwardMass s₀ N (gradient g) k q)):=by
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let Q:=closedBall c s
  let U:=closedBall c (3*s)
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hs':0< s:=forwardScale_pos hs N k
  have hpart:∀x∈U,∑q∈S,tensorHat s q.1 x=1:=validMesh_local_partition hs' hd hpad hp j
  have hball:∀x∈Q,ball x s⊆U:=by
    intro x hx z hz
    have H:=dist_triangle z x c
    change dist x c≤ s at hx
    change dist z x< s at hz
    change dist z c≤3*s
    linarith
  have hcenter:∀q∈S,∀i,|gridCenter s q.1 i-c i|≤6*s:=fun q hq=>validMesh_neighborhood_center hs' hd hq j
  let D:=coordinateLocalCharge hg hgc hs M l S
  let m:=∑q∈S,forwardMass s₀ N (gradient g) k q
  have hD:0≤ D:=coordinateLocalCharge_nonneg hg hgc hs M l S
  have hm:0 ≤ m:=sum_nonneg fun q _=>gridMass_nonneg _ _ _
  have H1:=grid_bump_gradient_L1 hg hgc hs M l S hbox (Q:=Q) (U:=U)
      measurableSet_closedBall (by simpa only [←hscale] using hpart) (by simpa only [←hscale] using hball)
  have H1':(∫⁻x in Q,ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖ ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*(D+(d:ℝ)*m)):=by
    rw [dyadicH,forwardScale_physical s₀ hk]
    simpa [D,m,forwardMass,l,add_comm] using H1
  letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
  let F:=finerSample (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k
  have hFm:∀i,Measurable (F i):=finerSample_measurable _ _ _ _ _
      (fun l=>(signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N l) hα).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hLip hgc).continuous.measurable)
      (fun l=>(signedBand_lipschitz hLip isCompact_singleton (singleton_nonempty _) hα).continuous.measurable)
  have hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0< r ∧ r≤2*physicalScale s₀ l/L) ∧ F i=signedBand J α g) ∨
      (∃r:ℝ,0< r ∧ r≤ physicalScale s₀ l ∧ F i=bumpAverage r g):=by
    intro i
    let t:=k+i.1.val
    have ht:k≤ t:=by dsimp [t];omega
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) ht
    have H:∀r∈dyadicBand s₀ N L t,0< r∧r≤2*physicalScale s₀ l/L:=by
      intro r hr
      refine ⟨(dyadicRadius_pos hs hLp N t).trans_le hr.1,hr.2.trans ?_⟩
      change 2*(forwardScale s₀ N t/L)≤2*physicalScale s₀ l/L
      rw [←hscale]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    unfold F finerSample
    split_ifs with h0 h1
    · left
      exact ⟨_,isCompact_Icc,dyadicBand_nonempty hs hLp N t,H,rfl⟩
    · right
      exact ⟨_,forwardScale_pos hs N t,hm.trans_eq hscale,rfl⟩
    · left
      refine ⟨_,isCompact_singleton,singleton_nonempty _,?_,rfl⟩
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact H _ ⟨by linarith [dyadicRadius_pos hs hLp N t],le_rfl⟩
  have HO:=actualGrid_localOscillation hg hgc hs M l S hbox c (H:=6) (by norm_num) hd hα ha hLp hL
    (by simpa only [←hscale] using hcenter) (by simpa only [←hscale] using hpart) F hFm hFam
  have hd1:1≤ d:=hd
  have hCfinite:=gridOscillationConstant_finite d hd1 A 6
  have hcost:=coordinatePacketCost_bound hg hgc hs M l S hbox
  have H2:(∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
      ENNReal.ofReal ((gridOscillationConstant d A 6).toReal*(D+(d:ℝ)*m)):=by
    refine (by simpa only [←hscale] using HO :
      (∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
        gridOscillationConstant d A 6*ENNReal.ofReal (coordinatePacketCost hg hgc hs M l S)).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hCfinite.ne]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa [D,m,forwardMass,add_comm] using hcost)) _
  change (∫⁻x in Q,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤_
  have he:∀x,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x)=
      ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖+ENNReal.ofReal (finiteSampleDiameter F x/s):=by
    intro x
    unfold dyadicOscillationDensity
    exact ENNReal.ofReal_add (norm_nonneg _) (div_nonneg (finiteSampleDiameter_nonneg F x) hs'.le)
  simp_rw [he]
  have hA:Measurable (fun x=>ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖):=
    ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ (dyadicH s₀ N g k))).norm.ennreal_ofReal
  rw [lintegral_add_left hA]
  refine (add_le_add H1' H2).trans_eq ?_
  rw [←ENNReal.ofReal_add (mul_nonneg (actualBumpCostConstant_nonneg d) (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hm)))
    (mul_nonneg ENNReal.toReal_nonneg (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hm))),←add_mul]
  rfl

end
end R17

end

/-! ## R17.ActualBadLocalCost -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)]

lemma reverseConeError_measurable (G:X d→ℝ) (n:X d) (γ:ℝ):
    Measurable (fun x=>reverseConeError n (gradient G x) γ):=by
  have hm:Measurable (gradient G):=
    (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ G)
  unfold reverseConeError
  exact Measurable.ite (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hm)
      (measurable_const.mul hm.norm)) hm.norm measurable_const

lemma reverseConeError_support {G:X d→ℝ} {n:X d} {γ R:ℝ}
    (hS:Function.support G⊆coordinateBox d R):
    Function.support (fun x=>reverseConeError n (gradient G x) γ)⊆coordinateBox d R:=by
  intro x hx
  apply coordinateBox_bound_gradient hS
  intro H
  exact hx (by simp [reverseConeError,H])

def coneLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):ℝ:=
  ∑j:ConeIndex d,directionalLocalCharge hg hgc (coneVec e i0 j) hs M k S

lemma coneLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):
    0 ≤ coneLocalCharge hg hgc hs M k S e i0:=
  sum_nonneg fun j _=>directionalLocalCharge_nonneg hg hgc _ hs M k S

def badGridMass (s:ℝ) (g:X d→ℝ) (n e₀:X d) (q:LatticeIndex d M):ℝ:=
  if 1/4<‖n-gridDirection e₀ s q.1 (gradient g)‖ then gridMass s q.1 (gradient g) else 0

lemma badGridMass_nonneg (s:ℝ) (g:X d→ℝ) (n e₀:X d) (q:LatticeIndex d M):
    0 ≤ badGridMass s g n e₀ q:=by
  unfold badGridMass
  split_ifs <;> first | exact gridMass_nonneg _ _ _ | exact le_rfl

/-- Changing the direction used at zero vector mass cannot artificially
charge a bad cell. At nonzero mass both actual direction definitions
coincide; this is the exact receiver for the global angular budget. -/
lemma goodLabel_badMass_eq (s:ℝ) (g:X d→ℝ) (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (e₀:X d) (S:Finset (LatticeIndex d M)):
    (∑q∈S.filter (fun q=>goodGridLabel e i0 s g q=false),gridMass s q.1 (gradient g))=
      ∑q∈S,badGridMass s g (e i0) e₀ q:=by
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  unfold goodGridLabel badGridMass
  by_cases h:gridMass s q.1 (gradient g)=0
  · simp [h]
  · have he:gridDirection (e i0) s q.1 (gradient g)=gridDirection e₀ s q.1 (gradient g):=by simp [gridDirection,h]
    rw [he,norm_sub_rev]
    by_cases hu:‖e i0-gridDirection e₀ s q.1 (gradient g)‖≤1/4
    · simp [hu,not_lt_of_ge hu]
    · have HH:1/4<‖e i0-gridDirection e₀ s q.1 (gradient g)‖:=lt_of_not_ge hu
      simp [hu,HH]

lemma reverseConeError_lintegral (n:ℕ) {G:X (n+1)→ℝ} {K:ℝ≥0}
    (hG:LipschitzWith K G) (hGC:HasCompactSupport G) (c w:X (n+1)) (s γ:ℝ):
    (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError w (gradient G x) γ) ∂volume)=
      ENNReal.ofReal (∫x in reverseConeSet G c w s γ,‖gradient G x‖ ∂volume):=by
  let Q:=closedBall c s
  let E:=reverseConeSet G c w s γ
  have hE:MeasurableSet E:=reverseConeSet_measurable G c w s γ
  have hQ:MeasurableSet Q:=measurableSet_closedBall
  rw [←lintegral_indicator hQ,ofReal_integral_eq_lintegral_ofReal
      ((lipschitz_compact_gradient_norm_integrable hG hGC).integrableOn)
      (Eventually.of_forall fun _=>norm_nonneg _),←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈Q
  · rw [indicator_of_mem hx]
    by_cases h:@inner ℝ _ _ w (gradient G x)≤γ*‖gradient G x‖
    · have hx':x∈E:=⟨hx,h⟩
      rw [indicator_of_mem hx',reverseConeError,if_pos h]
    · have hx':x∉E:=fun H=>h H.2
      rw [indicator_of_notMem hx',reverseConeError,if_neg h,ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x∉E from fun H=>hx H.1)]

/-- Complete actual source cone-error local charge. All possible
input directions are literal finite cone vectors, and zero-mass
directions are removed exactly rather than compared by an arbitrary
fallback normalization. -/
theorem dyadicBadError_local_cost (n:ℕ) (hd:2≤ n+1) {amin A L:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hL:1≤ L) (hL':2*A+4≤ L):
    ∃C:ℝ,0 ≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤ A)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M N k:ℕ) (_:k≤ N)
      (_:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (e₀:X (n+1))
      {B:ℝ} (_:B+8*forwardScale s₀ N k< forwardScale s₀ N k*(M:ℝ))
      (p:LatticeIndex (n+1) M) (_:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell (n+1)),
      let s:=forwardScale s₀ N k
      let l:=N-k
      let S:=gridNeighborhood 5 p
      (∫⁻x in closedBall (subcellCenter s p j) s,
        ENNReal.ofReal (reverseConeError (e i0) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma (n+1))) ∂volume)≤
        ENNReal.ofReal (C*(coneLocalCharge hg hgc hs M l S e i0+∑q∈S,badGridMass s g (e i0) e₀ q)):=by
  obtain ⟨C,hC,H⟩:=grid_reverse_mesh_bound (n:=n) hd hamin hA hL hL'
  let C':ℝ:=C*(2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)
  have hC':0 ≤ C':=mul_nonneg hC (by positivity)
  refine ⟨C',hC',?_⟩
  intro α hamin' hαA g hg hgc K hLip s₀ hs M N k hk hbox e i0 e₀ B hpad p hp j
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let G:=dyadicG s₀ N L α g k
  have hs':0< s:=forwardScale_pos hs N k
  have hLp:0< L:=by linarith
  have hα:0 ≤ α:=hamin.le.trans hamin'
  have hd0:0< n+1:=by omega
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hpart:∀x∈closedBall c (2*physicalScale s₀ l),∑q∈S,tensorHat (physicalScale s₀ l) q.1 x=1:=by
    intro x hx
    rw [←hscale]
    apply validMesh_local_partition hs' hd0 hpad hp j x
    exact (show closedBall c (2*s)⊆closedBall c (3*s) from closedBall_subset_closedBall (by linarith only [hs'])) (by simpa only [←hscale] using hx)
  have hBand:dyadicBand s₀ N L k⊆Set.Icc (physicalScale s₀ l/L) (2*(physicalScale s₀ l/L)):=by
    rw [←hscale]
    exact subset_rfl
  have H1:=H α hamin' hαA g hg hgc hLip hs M l hbox (dyadicBand s₀ N L k) isCompact_Icc
    (dyadicBand_nonempty hs hLp N k) hBand e i0 c S hpart
  have hGL:LipschitzWith K G:=signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N k) hα
  have hGC:HasCompactSupport G:=signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k) hLip.continuous hgc (dyadicBand_nonempty hs hLp N k) hα
    (by linarith [dyadicRadius_pos hs hLp N k]) (by intro r hr;exact ⟨(dyadicRadius_pos hs hLp N k).le.trans hr.1,hr.2⟩)
  change (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError (e i0) (gradient G x) (apertureConeGamma (n+1))) ∂volume)≤_
  rw [reverseConeError_lintegral n hGL hGC c (e i0) s _]
  apply ENNReal.ofReal_le_ofReal
  refine (by simpa only [←hscale, G, dyadicG] using H1 : (∫x in reverseConeSet G c (e i0) s (apertureConeGamma (n+1)),
    ‖gradient G x‖ ∂volume)≤ C*directionalErrorCost hg hgc hs M l S e i0).trans ?_
  have H2:=directionalErrorCost_bound hg hgc hs M l S e i0 hbox
  rw [goodLabel_badMass_eq _ g e i0 e₀ S] at H2
  let D:=coneLocalCharge hg hgc hs M l S e i0
  let A':ℝ:=∑q∈S,badGridMass s g (e i0) e₀ q
  have hD:0 ≤ D:=coneLocalCharge_nonneg hg hgc hs M l S e i0
  have hA':0 ≤ A':=sum_nonneg fun q _=>badGridMass_nonneg _ _ _ _ _
  have h2:directionalErrorCost hg hgc hs M l S e i0≤2*(Fintype.card (ConeIndex (n+1)):ℝ)*A'+D:=by
    simpa [D,A',hscale,coneLocalCharge,directionalLocalCharge] using H2
  refine (mul_le_mul_of_nonneg_left h2 hC).trans ?_
  change _≤ C'*(D+A')
  unfold C'
  calc
    _≤ C*((2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)*(D+A')):=mul_le_mul_of_nonneg_left (by
      nlinarith [mul_nonneg hD (show 0≤2*(Fintype.card (ConeIndex (n+1)):ℝ) by positivity)]) hC
    _=_:=by ring

end
end R17

end

/-! ## R17.WeightedLocalReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Finset
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {E:Type*} [MeasurableSpace E] (μ:Measure E)

/-- A single honest receiver can charge the unweighted cancellation
budget at the capped weight, but charge each neighboring mass at its
own local supremum. The infimum is just a common bound on the receiver,
not an additional selection hypothesis. -/
theorem weightedLocalReceiver {I:Type*} {S:Finset I} {Q:Set E} (hQ:MeasurableSet Q)
    {U w:E→ℝ≥0∞} {C D B:ℝ≥0∞} (hB:B ≠ ⊤)
    (a ψ:I→ℝ≥0∞)
    (hcost:(∫⁻x in Q,U x ∂μ) ≤ C*(D+∑q∈S,a q))
    (hw:∀ᵐx∂μ.restrict Q,w x ≤ B ∧ ∀q∈S,w x ≤ ψ q):
    (∫⁻x in Q,w x*U x ∂μ) ≤ C*(B*D+∑q∈S,ψ q*a q):=by
  let T:=min B (sInf (ψ '' (S:Set I)))
  have hTB:T ≤ B:=min_le_left _ _
  have hT:T ≠ ⊤:=ne_top_of_le_ne_top hB hTB
  have hTq:∀q∈S,T ≤ ψ q:=fun q hq=>(min_le_right _ _).trans (sInf_le ⟨q,hq,rfl⟩)
  have HW:∀ᵐx∂μ.restrict Q,w x ≤ T:=hw.mono (fun x hx=>le_min hx.1
    (le_sInf (by rintro _ ⟨q,hq,rfl⟩;exact hx.2 q hq)))
  calc
    _ ≤ ∫⁻x in Q,T*U x ∂μ:=lintegral_mono_ae (HW.mono (fun x hx=>mul_le_mul_left hx _))
    _=T*(∫⁻x in Q,U x ∂μ):=lintegral_const_mul' T U hT
    _ ≤ T*(C*(D+∑q∈S,a q)):=mul_le_mul_right hcost _
    _=C*(T*D+∑q∈S,T*a q):=by rw [←mul_sum,←mul_add];ac_rfl
    _ ≤ _:=mul_le_mul_right (add_le_add (mul_le_mul_left hTB _)
      (sum_le_sum fun q hq=>mul_le_mul_left (hTq q hq) _)) _

/-- Exact finite measurable cover integration with no disjointness
assumption. The integrand need only vanish off the actual cover a.e. -/
theorem lintegral_finiteCover {I:Type*} (S:Finset I) (Q:I→Set E)
    (hQ:∀i∈S,MeasurableSet (Q i)) {f:E→ℝ≥0∞} (hf:Measurable f)
    (hcov:∀ᵐx∂μ,f x ≠ 0→∃i∈S,x∈Q i):
    (∫⁻x,f x ∂μ) ≤ ∑i∈S,∫⁻x in Q i,f x ∂μ:=by
  have H:∀ᵐx∂μ,f x ≤ ∑i∈S,(Q i).indicator f x:=hcov.mono (fun x hx=>by
    by_cases h:f x=0
    · simp [h]
    · obtain ⟨i,hi,hx'⟩:=hx h
      exact (le_of_eq (indicator_of_mem hx' f).symm).trans (single_le_sum (f:=fun j=>(Q j).indicator f x) (fun _ _=>zero_le) hi))
  refine (lintegral_mono_ae H).trans_eq ?_
  rw [lintegral_finsetSum _ (fun i hi=>hf.indicator (hQ i hi))]
  apply sum_congr rfl
  intro i hi
  exact lintegral_indicator (hQ i hi) f

variable {d M:ℕ}

/-- Every source neighbor charge is counted at most the exact finite
integer-grid overlap, independently of the padded box size. -/
theorem gridNeighborhood_mass_sum (L:ℕ) (a:LatticeIndex d M→ℝ≥0∞):
    (∑p:LatticeIndex d M,∑q∈gridNeighborhood L p,a q) ≤ ((2*L+1)^d:ℕ)*(∑q,a q):=by
  have he0:∀p:LatticeIndex d M,(∑q∈gridNeighborhood L p,a q)=
      ∑q:LatticeIndex d M,if q∈gridNeighborhood L p then a q else 0:=by
    intro p
    rw [←sum_filter]
    have HH:univ.filter (fun q:LatticeIndex d M=>q∈gridNeighborhood L p)=gridNeighborhood L p:=by ext q;simp
    rw [HH]
  simp_rw [he0]
  rw [sum_comm]
  have H:∀q:LatticeIndex d M,(∑p:LatticeIndex d M,if q∈gridNeighborhood L p then a q else 0)=
      (gridNeighborhood L q).card*a q:=by
    intro q
    have he:∀p:LatticeIndex d M,(if q∈gridNeighborhood L p then a q else 0)=
        if p∈gridNeighborhood L q then a q else 0:=by
      intro p
      by_cases h:q∈gridNeighborhood L p
      · simp [h,(gridNeighborhood_symm L p q).mp h]
      · have hn:p∉gridNeighborhood L q:=fun H=>h ((gridNeighborhood_symm L p q).mpr H)
        simp [h,hn]
    simp_rw [he]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have HH:univ.filter (fun p:LatticeIndex d M=>p∈gridNeighborhood L q)=gridNeighborhood L q:=by ext p;simp
    rw [HH]
  simp_rw [H]
  refine (sum_le_sum fun q _=>mul_le_mul_left (show ((gridNeighborhood L q).card:ℝ≥0∞) ≤ ((2*L+1)^d:ℕ) by exact_mod_cast gridNeighborhood_card L q) _).trans_eq ?_
  rw [mul_sum]

end
end R17

end

/-! ## R17.ActualMeshWeightedCover -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- All local inequalities on the true finite subcell covering assemble
to one weighted physical integral, with a dimension-only overlap
factor. Both cancellation and bad-cell/receiver masses are paid in
their separate correct quantities. -/
theorem actualMeshWeightedCover {s B:ℝ} (hs:0< s) (hd:0< d) (hpad:B+4*s< s*(M:ℝ))
    {F w:X d→ℝ≥0∞} (hF:Measurable F) (hw:Measurable w)
    (hS:Function.support F⊆coordinateBox d (B+s))
    {C R:ℝ≥0∞} (hR:R ≠ ⊤) (D a ψ:LatticeIndex d M→ℝ≥0∞)
    (hcost:∀p∈validMeshCells (d:=d) (M:=M) s B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter s p j) s,F x ∂volume)≤
        C*(D p+∑q∈gridNeighborhood 5 p,a q))
    (hweight:∀p∈validMeshCells (d:=d) (M:=M) s B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter s p j) s),
        w x ≤ R∧∀q∈gridNeighborhood 5 p,w x ≤ ψ q):
    (∫⁻x,w x*F x ∂volume)≤
      C*((d+1)^d:ℕ)*(R*(∑p,D p)+(11^d:ℕ)*∑q,ψ q*a q):=by
  let S:=validMeshCells (d:=d) (M:=M) s B
  let Q:=fun a:LatticeIndex d M×Subcell d=>closedBall (subcellCenter s a.1 a.2) s
  have hcov:∀ᵐx∂(volume:Measure (X d)),w x*F x≠0→∃a∈S×ˢ(Finset.univ:Finset (Subcell d)),x∈Q a:=by
    apply Eventually.of_forall
    intro x hx
    have hF':F x≠0:=fun H=>hx (by rw [H,mul_zero])
    obtain ⟨p,hp,j,hj⟩:=validMesh_cover hs hd hpad (hS hF')
    exact ⟨(p,j),Finset.mem_product.mpr ⟨hp,mem_univ _⟩,hj⟩
  have H:=lintegral_finiteCover volume (S×ˢ(Finset.univ:Finset (Subcell d))) Q (fun _ _=>measurableSet_closedBall) (hw.mul hF) hcov
  rw [Finset.sum_product] at H
  refine H.trans ?_
  refine (sum_le_sum fun p hp=>sum_le_sum fun j _=>weightedLocalReceiver volume
    (S:=gridNeighborhood 5 p) measurableSet_closedBall hR a ψ (hcost p hp j) (hweight p hp j)).trans ?_
  simp_rw [sum_const,nsmul_eq_mul,Finset.card_univ]
  have hN:Fintype.card (Subcell d)=(d+1)^d:=by simp [Subcell]
  -- The exact subcell number is independent of the cell and the scale.
  simp only [hN]
  have Hsum:(∑p∈S,((d+1)^d:ℕ)*(C*(R*D p+∑q∈gridNeighborhood 5 p,ψ q*a q)))≤
      ((d+1)^d:ℕ)*(C*(R*(∑p,D p)+(11^d:ℕ)*∑q,ψ q*a q)):=by
    simp_rw [←mul_sum]
    apply mul_le_mul_right
    apply mul_le_mul_right
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add
      (mul_le_mul_right (sum_le_sum_of_subset (subset_univ S)) _)
      ((sum_le_sum_of_subset (f:=fun p:LatticeIndex d M=>∑q∈gridNeighborhood 5 p,ψ q*a q) (subset_univ S)).trans
        (gridNeighborhood_mass_sum 5 (fun q=>ψ q*a q)))
  exact Hsum.trans_eq (by ac_rfl)

end
end R17

end

/-! ## R17.ActualWeightedLevelSum -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- Sum the exact physical weighted-cover estimates over all finite
levels. The constants are independent of the number of levels. -/
theorem actualWeightedLevelSum (s:ℕ→ℝ) (hs:∀k,0< s k) (hd:0< d) (N:ℕ) {B:ℝ}
    (hpad:∀k≤ N,B+4*s k< s k*(M:ℝ))
    (F w:ℕ→X d→ℝ≥0∞) (hF:∀k,Measurable (F k)) (hw:∀k,Measurable (w k))
    (hS:∀k≤ N,Function.support (F k)⊆coordinateBox d (B+s k))
    {C R:ℝ≥0∞} (hR:R≠⊤) (D a ψ:ℕ→LatticeIndex d M→ℝ≥0∞)
    (hcost:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),F k x ∂volume)≤
        C*(D k p+∑q∈gridNeighborhood 5 p,a k q))
    (hweight:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        w k x ≤ R∧∀q∈gridNeighborhood 5 p,w k x ≤ ψ k q):
    (∑k∈range (N+1),∫⁻x,w k x*F k x ∂volume)≤
      C*((d+1)^d:ℕ)*(R*(∑k∈range (N+1),∑p,D k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ k q*a k q)):=by
  refine (sum_le_sum fun k hk=>actualMeshWeightedCover (hs k) hd (hpad k (by have H:=mem_range.mp hk;omega))
    (hF k) (hw k) (hS k (by have H:=mem_range.mp hk;omega)) hR (D k) (a k) (ψ k)
    (hcost k (by have H:=mem_range.mp hk;omega)) (hweight k (by have H:=mem_range.mp hk;omega))).trans_eq ?_
  simp_rw [←mul_sum,sum_add_distrib]
  rw [←mul_sum,←mul_sum]

end
end R17

end

/-! ## R17.RealWeightedLevelSum -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- Real-valued specialization retaining the exact finite budget
constants, without requiring any measure-theoretic dominated convergence
of the finite histories. -/
theorem realWeightedLevelSum (s:ℕ→ℝ) (hs:∀k,0< s k) (hd:0< d) (N:ℕ) {B:ℝ}
    (hpad:∀k≤ N,B+4*s k< s k*(M:ℝ))
    (F w:ℕ→X d→ℝ) (hF:∀k,Measurable (F k)) (hw:∀k,Measurable (w k))
    (hFn:∀k x,0 ≤ F k x) (hwn:∀k x,0 ≤ w k x)
    (hS:∀k≤ N,Function.support (F k)⊆coordinateBox d (B+s k))
    {C R:ℝ} (hC:0≤ C) (hR:0≤ R) (D a ψ:ℕ→LatticeIndex d M→ℝ)
    (hD:∀k p,0 ≤ D k p) (ha:∀k q,0 ≤ a k q) (hψ:∀k q,0 ≤ ψ k q)
    (hcost:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),ENNReal.ofReal (F k x) ∂volume)≤
        ENNReal.ofReal (C*(D k p+∑q∈gridNeighborhood 5 p,a k q)))
    (hweight:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        w k x ≤ R∧∀q∈gridNeighborhood 5 p,w k x ≤ ψ k q):
    (∑k∈range (N+1),∫⁻x,ENNReal.ofReal (w k x*F k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*(R*(∑k∈range (N+1),∑p,D k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ k q*a k q))):=by
  let D':=fun k p=>ENNReal.ofReal (D k p)
  let a':=fun k q=>ENNReal.ofReal (a k q)
  let ψ':=fun k q=>ENNReal.ofReal (ψ k q)
  have hS':∀k≤ N,Function.support (fun x=>ENNReal.ofReal (F k x))⊆coordinateBox d (B+s k):=by
    intro k hk x hx
    apply hS k hk
    intro H
    exact hx (by change ENNReal.ofReal (F k x)=0;rw [H,ENNReal.ofReal_zero])
  have hcost':∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),ENNReal.ofReal (F k x) ∂volume)≤
        ENNReal.ofReal C*(D' k p+∑q∈gridNeighborhood 5 p,a' k q):=by
    intro k hk p hp j
    refine (hcost k hk p hp j).trans_eq ?_
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add (hD _ _) (sum_nonneg fun q _=>ha _ q),
      ENNReal.ofReal_sum_of_nonneg (fun q _=>ha _ q)]
  have hweight':∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        ENNReal.ofReal (w k x)≤ ENNReal.ofReal R∧∀q∈gridNeighborhood 5 p,ENNReal.ofReal (w k x)≤ψ' k q:=by
    intro k hk p hp j
    exact (hweight k hk p hp j).mono (fun x hx=>⟨ENNReal.ofReal_le_ofReal hx.1,fun q hq=>ENNReal.ofReal_le_ofReal (hx.2 q hq)⟩)
  have HH:=actualWeightedLevelSum s hs hd N hpad (fun k x=>ENNReal.ofReal (F k x)) (fun k x=>ENNReal.ofReal (w k x))
    (fun k=>(hF k).ennreal_ofReal) (fun k=>(hw k).ennreal_ofReal) hS' ENNReal.ofReal_ne_top D' a' ψ' hcost' hweight'
  simp_rw [←ENNReal.ofReal_mul (hwn _ _)] at HH
  refine HH.trans_eq ?_
  have hDt:(∑k∈range (N+1),∑p,D' k p)=ENNReal.ofReal (∑k∈range (N+1),∑p,D k p):=by
    unfold D'
    simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun p _=>hD _ p)]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun p _=>hD k p)).symm
  have hAt:(∑k∈range (N+1),∑q,ψ' k q*a' k q)=ENNReal.ofReal (∑k∈range (N+1),∑q,ψ k q*a k q):=by
    unfold ψ' a'
    simp_rw [←ENNReal.ofReal_mul (hψ _ _),←ENNReal.ofReal_sum_of_nonneg (fun q _=>mul_nonneg (hψ _ q) (ha _ q))]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ k q) (ha k q))).symm
  rw [hDt,hAt]
  have hDsum:0≤(∑k∈range (N+1),∑p,D k p):=sum_nonneg fun k _=>sum_nonneg fun p _=>hD k p
  have hAsum:0≤(∑k∈range (N+1),∑q,ψ k q*a k q):=sum_nonneg fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ k q) (ha k q)
  rw [←ENNReal.ofReal_natCast ((d+1)^d),←ENNReal.ofReal_natCast (11^d),
    ←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hR,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_add (mul_nonneg hR hDsum) (mul_nonneg (Nat.cast_nonneg _) hAsum),
    ←ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg _))]

end
end R17

end

/-! ## R17.ActualDyadicSpatialBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma forward_mesh_padding {s₀:ℝ} (hs:0< s₀) {B N:ℕ}
    (hM:(B:ℝ)+30*(2:ℝ)^N< M) {k:ℕ} (hk:k≤ N):
    s₀*(B:ℝ)+8*forwardScale s₀ N k < forwardScale s₀ N k*(M:ℝ):=by
  let s:=forwardScale s₀ N k
  have hs':0< s:=forwardScale_pos hs N k
  have hlow:s₀≤ s:=by
    change s₀≤ forwardScale s₀ N k
    rw [forwardScale_physical s₀ hk]
    unfold physicalScale
    exact (le_mul_iff_one_le_right hs).mpr (one_le_pow₀ (by norm_num))
  have hupper:s≤ s₀*(2:ℝ)^N:=by
    have H:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
    simpa [forwardScale, s] using H
  have HH:=mul_lt_mul_of_pos_left hM hs
  have H1:=mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg M)
  have H2:=mul_le_mul_of_nonneg_left hupper (by norm_num:(0:ℝ)≤8)
  nlinarith [hs',H1,H2,show 0≤ s₀*(2:ℝ)^N by positivity]

def spatialBudgetConstant (d:ℕ) (A τ:ℝ):ℝ:=
  localOscillationRealConstant d A*((d+1)^d:ℕ)*
    ((2*rowCap d)*(4*(11:ℝ)^d*(d:ℝ))+(11^d:ℕ)*(d:ℝ)*historyGridConstant d τ)

lemma spatialBudgetConstant_nonneg (d:ℕ) (A τ:ℝ):
    0 ≤ spatialBudgetConstant d A τ:=by
  unfold spatialBudgetConstant historyGridConstant rowCap
  have h0:=localOscillationRealConstant_nonneg d A
  have h1:=rowCompareConstant_nonneg d τ
  have h2:=angularGridConstant_nonneg d
  positivity

/-- Complete actual source (5.7) spatial receiver bound, including both
the baseline gradient and all finer oscillations. The weight is the true
past-decay row-cost weight, not a freely assumed scalar majorant. -/
theorem actualDyadicSpatialBudget {s₀ L A α:ℝ} (hs:0< s₀) (hLp:0< L)
    (hL:2*A+4≤ L) (hα:0≤α) (ha:α≤ A) (hd:0< d)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (N B:ℕ) (hS:Function.support g⊆coordinateBox d (s₀*(B:ℝ)))
    (hM:(B:ℝ)+30*(2:ℝ)^N< M)
    (e₀:X d) (he₀:‖e₀‖=1)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N (gradient g) k)
      (forwardDirection e₀ s₀ N (gradient g) k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=forwardMass (M:=M) s₀ N (gradient g)
    let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∫⁻x,ENNReal.ofReal (gridSpatialWeight s τ z₀ lab Θ ν u k x*
        dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤
      ENNReal.ofReal (spatialBudgetConstant d A τ*(∫x,‖gradient g x‖ ∂volume)):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let D:=fun k (p:LatticeIndex d M)=>coordinateLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p)
  let V:=∫x,‖gradient g x‖ ∂volume
  let W:=gridSpatialWeight s τ z₀ lab Θ ν u
  let F:=dyadicOscillationDensity s₀ N L α g
  have hV:0 ≤ V:=integral_nonneg (fun _=>norm_nonneg _)
  have hD:∀k p,0 ≤ D k p:=fun k p=>coordinateLocalCharge_nonneg hg hgc hs M (N-k) _
  have ha0:∀k q,0 ≤ a k q:=fun k q=>gridMass_nonneg _ _ _
  have hψ:∀k q,0 ≤ ψ k q:=fun k q=>spatialReceiverCharge_nonneg s τ z₀ lab Θ ν u N k q
  have hm:0< M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤ N,s₀*(B:ℝ)+8*s k< s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤ N,s₀*(B:ℝ)+4*s k< s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have H:=realWeightedLevelSum s (forwardScale_pos hs N) hd N hpad' F W
    (dyadicOscillationDensity_measurable hs hLp hα N hLip hgc)
    (gridSpatialWeight_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u)
    (dyadicOscillationDensity_nonneg hs N L α g)
    (gridSpatialWeight_nonneg s (forwardScale_pos hs N) hτ z₀ lab Θ ν u hu)
    (fun k _=>dyadicOscillationDensity_support hs hLp hL hα ha N hg.continuous hS k)
    (C:=localOscillationRealConstant d A) (R:=2*rowCap d)
    (localOscillationRealConstant_nonneg d A) (by unfold rowCap;positivity)
    D (fun k q=>(d:ℝ)*a k q) ψ hD (fun k q=>mul_nonneg (Nat.cast_nonneg _) (ha0 k q)) hψ
    (by
      intro k hk p hp j
      have HH:=dyadicOscillation_local_cost hs hLp hL hα ha hd N k hk hg hgc hLip hbox (hpad k hk) hp j
      simpa only [←mul_sum] using HH)
    (fun k hk p hp j=>gridSpatialWeight_local s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab Θ ν u hu hum N k hk hd
      (hpad' k hk) hp j)
  have hDtot:(∑k∈range (N+1),∑p,D k p)≤4*(11:ℝ)^d*(d:ℝ)*V:=by
    unfold D coordinateLocalCharge
    rw [sum_reverse_levels (fun k=>∑p:LatticeIndex d M,∑i:Fin d,directionalLocalCharge hg hgc
      (EuclideanSpace.single i 1) hs M k (gridNeighborhood 5 p)) N]
    have HH:=actualLocalCharge_total hg hgc hs M hm N 5 (fun i:Fin d=>EuclideanSpace.single i 1)
    norm_num [V,EuclideanSpace.single, PiLp.norm_single,nsmul_eq_mul] at HH ⊢
    exact HH
  have Hforward:=actualForward_weights (actualGradient_integrable hg hgc) e₀ he₀ hs N B hboxB hM hτ hτmax z₀ lab u hu hum ν hν
  have hA:(∑k∈range (N+1),∑q,a k q*ψ k q)≤ historyGridConstant d τ*V:=Hforward.1
  have hA':(∑k∈range (N+1),∑q,ψ k q*((d:ℝ)*a k q))≤(d:ℝ)*(historyGridConstant d τ*V):=by
    have he:∀k q,ψ k q*((d:ℝ)*a k q)=(d:ℝ)*(a k q*ψ k q):=by intro k q;ring
    simp_rw [he,←mul_sum]
    exact mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  refine H.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hC:=localOscillationRealConstant_nonneg d A
  have hR:0 ≤ 2*rowCap d:=by unfold rowCap;positivity
  have hh:=add_le_add (mul_le_mul_of_nonneg_left hDtot hR)
    (mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold spatialBudgetConstant
  ring

end
end R17

end

/-! ## R17.ActualDyadicBadBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2800000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Complete actual source (5.6), uniform in all grid sizes and
levels. The finite direction-family cardinality is fixed before g. -/
theorem actualDyadicBadBudget (n:ℕ) (hd:2≤ n+1) {amin A L:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hL:1≤ L) (hL':2*A+4≤ L)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40):
    ∃Cbad:ℝ,0 ≤ Cbad ∧ ∀(α:ℝ) (_:amin≤α) (_:α≤ A)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M N B:ℕ) (_:Function.support g⊆coordinateBox (n+1) (s₀*(B:ℝ)))
      (_:(B:ℝ)+30*(2:ℝ)^N< M)
      (e₀:X (n+1)) (_:‖e₀‖=1) (z₀:LatticeIndex (n+1) M)
      (lab:I→X (n+1)) (u:I→ℝ) (_:∀i,0≤ u i) (_:∑i,u i=1)
      (ν:ℕ→LatticeIndex (n+1) M→I)
      (_:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N (gradient g) k)
        (forwardDirection e₀ s₀ N (gradient g) k) z‖≤τ/16)
      (e:I→OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (_:∀i,e i i0=lab i),
      let s:=forwardScale s₀ N
      let a:=forwardMass (M:=M) s₀ N (gradient g)
      let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
      let Θ:=fun k=>preferredDirection (a k) (θ k)
      (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal
        (gridLabelMarginal s τ z₀ lab Θ ν u k i x*
         reverseConeError (lab i) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma (n+1))) ∂volume)≤
         ENNReal.ofReal (Cbad*(∫x,‖gradient g x‖ ∂volume)):=by
  obtain ⟨C,hC,H⟩:=dyadicBadError_local_cost n hd hamin hA hL hL'
  let d:=n+1
  let Cd:ℝ:=4*(11:ℝ)^d*(2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ))
  let Ca:ℝ:=(Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d
  let Cbad:=C*((d+1)^d:ℕ)*(Cd+(11^d:ℕ)*Ca)
  have hCd:0 ≤ Cd:=by unfold Cd;positivity
  have hCa:0 ≤ Ca:=mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (angularGridConstant_nonneg d)
  have hCbad:0 ≤ Cbad:=mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (add_nonneg hCd (mul_nonneg (Nat.cast_nonneg _) hCa))
  refine ⟨Cbad,hCbad,?_⟩
  intro α hαmin hαA g hg hgc K hLip s₀ hs M N B hS hM e₀ he₀ z₀ lab u hu hum ν hν e i0 he
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun (i:I) k q=>gridBadLabelSup s τ z₀ lab Θ ν u k q i
  let D:=fun (i:I) k (p:LatticeIndex d M)=>coneLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p) (e i) i0
  let A':=fun (i:I) k (q:LatticeIndex d M)=>badGridMass (s k) g (lab i) e₀ q
  let V:=∫x,‖gradient g x‖ ∂volume
  let E:=fun (i:I) k (x:X d)=>reverseConeError (lab i) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma d)
  let W:=fun (i:I) k=>gridLabelMarginal s τ z₀ lab Θ ν u k i
  have hd0:0< d:=by dsimp [d];omega
  have hLp:0< L:=by linarith
  have hα:0 ≤ α:=hamin.le.trans hαmin
  have hD:∀i k p,0 ≤ D i k p:=fun i k p=>coneLocalCharge_nonneg hg hgc hs M (N-k) _ (e i) i0
  have hA':∀i k q,0 ≤ A' i k q:=fun i k q=>badGridMass_nonneg _ _ _ _ _
  have hψ:∀i k q,0 ≤ ψ i k q:=by
    intro i k q
    let x:=gridCenter (s k) q.1
    have hx:x∈receiverCube (s k) q:=by intro j;change |x j-gridCenter (s k) q.1 j|≤24*s k;simp only [x,sub_self,abs_zero];exact mul_nonneg (by norm_num) (forwardScale_pos hs N k).le
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1.trans
      (gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i hx)
  have hM0:0< M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤ N,s₀*(B:ℝ)+8*s k< s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤ N,s₀*(B:ℝ)+4*s k< s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have hEs:∀i k,Function.support (E i k)⊆coordinateBox d (s₀*(B:ℝ)+s k):=by
    intro i k
    apply reverseConeError_support
    exact signedBand_coordinate_support hg.continuous hS hα hαA hLp hL' (forwardScale_pos hs N k)
      isCompact_Icc (dyadicBand_nonempty hs hLp N k)
      (fun r hr=>⟨(dyadicRadius_pos hs hLp N k).trans_le hr.1,hr.2.trans_eq (by unfold dyadicRadius;ring)⟩)
  have Hloc:∀i:I,(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*((∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q))) :=by
    intro i
    have HH:=realWeightedLevelSum s (forwardScale_pos hs N) hd0 N hpad' (E i) (W i)
      (fun k=>reverseConeError_measurable _ _ _) (fun k=>gridLabelMarginal_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u k i)
      (fun k x=>reverseConeError_nonneg _ _ _) (fun k x=>(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1)
      (fun k _=>hEs i k) (C:=C) (R:=1) hC zero_le_one (D i) (A' i) (ψ i) (hD i) (hA' i) (hψ i)
      (by
        intro k hk p hp j
        have Hloc:=H α hαmin hαA hg hgc hLip hs M N k hk hbox (e i) i0 e₀ (hpad k hk) p hp j
        simpa only [he i] using Hloc)
      (by
        intro k hk p hp j
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact ⟨(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).2,
          fun q hq=>gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i (validMesh_receiverCube (forwardScale_pos hs N k) hd0 hq j hx)⟩)
    simpa only [one_mul] using HH
  have HDtot:(∑i:I,∑k∈range (N+1),∑p,D i k p)≤ Cd*V:=by
    unfold D coneLocalCharge
    have Hrev:∀i:I,(∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
        directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M (N-k) (gridNeighborhood 5 p))=
        ∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
          directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p):=fun i=>
      sum_reverse_levels (fun k=>∑p:LatticeIndex d M,∑j:ConeIndex d,directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p)) N
    refine (le_of_eq (sum_congr rfl (fun i _=>Hrev i))).trans ?_
    have Hsum:(∑i:I,∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
      directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p))=
      ∑k∈range (N+1),∑p:LatticeIndex d M,∑ij:I×ConeIndex d,
        directionalLocalCharge hg hgc (coneVec (e ij.1) i0 ij.2) hs M k (gridNeighborhood 5 p):=by
      rw [sum_comm]
      apply sum_congr rfl;intro k _
      rw [sum_comm]
      apply sum_congr rfl;intro p _
      rw [Fintype.sum_prod_type]
    rw [Hsum]
    have Htot:=actualLocalCharge_total hg hgc hs M hM0 N 5 (fun ij:I×ConeIndex d=>coneVec (e ij.1) i0 ij.2)
    refine Htot.trans ?_
    have Hv:(∑ij:I×ConeIndex d,‖coneVec (e ij.1) i0 ij.2‖)≤2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ):=by
      calc
        _≤∑ij:I×ConeIndex d,(2:ℝ):=sum_le_sum fun ij _=>coneVec_norm_le_two _ _ _
        _=_:=by rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul];ring
    have H3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hv (show 0≤(4:ℝ)*(2*5+1)^d by positivity))
      (show 0 ≤ V from integral_nonneg fun _=>norm_nonneg _)
    norm_num [V,Cd,d] at H3 ⊢
    exact H3
  have Hforward:=actualForward_weights (actualGradient_integrable hg hgc) e₀ he₀ hs N B hboxB hM hτ hτmax z₀ lab u hu hum ν hν
  have HAtot:(∑i:I,∑k∈range (N+1),∑q,ψ i k q*A' i k q)≤ Ca*V:=by
    rw [sum_comm]
    have Hsum:∀k∈range (N+1),(∑i:I,∑q,ψ i k q*A' i k q)=
        ∑q,a k q*(∑i∈univ.filter (fun i=>1/4<‖lab i-θ k q‖),ψ i k q):=by
      intro k hk
      have hk':k≤ N:=by have H:=mem_range.mp hk;omega
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      have H:∀i,ψ i k q*A' i k q=if 1/4<‖lab i-θ k q‖ then a k q*ψ i k q else 0:=by
        intro i
        unfold A' badGridMass a θ forwardMass forwardDirection s
        rw [forwardScale_physical s₀ hk']
        split_ifs <;> simp [mul_comm]
      calc
        _=∑i:I,if 1/4<‖lab i-θ k q‖ then a k q*ψ i k q else 0:=sum_congr rfl (fun i _=>H i)
        _=∑i∈univ.filter (fun i=>1/4<‖lab i-θ k q‖),a k q*ψ i k q:=by rw [sum_filter]
        _=_:=by rw [←mul_sum]
    rw [sum_congr rfl Hsum]
    exact Hforward.2
  change (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤_
  rw [sum_comm]
  refine (sum_le_sum fun i _=>Hloc i).trans ?_
  have hInner:∀i,0 ≤ (∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q):=fun i=>
    add_nonneg (sum_nonneg fun k _=>sum_nonneg fun p _=>hD i k p)
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ i k q) (hA' i k q)))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (hInner i)),←mul_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [sum_add_distrib,←mul_sum]
  have HH:=add_le_add HDtot (mul_le_mul_of_nonneg_left HAtot (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left HH (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold Cbad
  ring

end
end R17

end
