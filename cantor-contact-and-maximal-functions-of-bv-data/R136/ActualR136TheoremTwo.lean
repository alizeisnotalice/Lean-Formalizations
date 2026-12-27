module

public import R136.BVLipschitzCutoff
public import R136.BVActualW11
public import R136.BVStepDensityUpgrade
public import R136.BVFullLocality
public import R136.DensityEndpoint

/-! ## R136.ActualApproxUpperStep -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- The upper approximate trace of an actual strong step is its high
trace, including the constant case. -/
theorem actualApproxUpper_eq_step_upper {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤ b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    actualApproxUpperRep u x=(b:EReal):=by
  classical
  have hAbove(t:ℝ)(ht:b< t):strongApproxValue (superlevelIndicator u t) x 0:=by
    let C:ℝ:=1/(t-b)
    have hC:0≤ C:=one_div_nonneg.mpr (sub_nonneg.mpr ht.le)
    have HT:Tendsto (fun r=>ENNReal.ofReal C*posBallAvg (stepError u a b x e) x r)
        (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hE)
    unfold strongApproxValue
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le)
    intro r
    change posBallAvg (fun y=>ENNReal.ofReal |superlevelIndicator u t y-0|) x r≤ ENNReal.ofReal C*posBallAvg (stepError u a b x e) x r
    rw [←posAvg_mul_const (stepError_measurable hm a b x e).aemeasurable]
    unfold posBallAvg
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro y
    change ENNReal.ofReal |superlevelIndicator u t y-0|≤ ENNReal.ofReal C*stepError u a b x e y
    unfold stepError
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    unfold superlevelIndicator
    by_cases hy:t< u y
    · simp only [hy,if_true,_root_.sub_zero,abs_one]
      have H:(if y∈highHalf x e then b else a)≤ b:=by split <;> first | exact le_rfl | exact hab
      unfold C
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (sub_pos.mpr ht),one_mul]
      exact (show t-b≤ u y-(if y∈highHalf x e then b else a) by linarith).trans (le_abs_self _)
    · simp [hy,mul_nonneg hC (abs_nonneg _)]
  have hBelow(t:ℝ)(ht:t< b):¬strongApproxValue (superlevelIndicator u t) x 0:=by
    intro hzero
    let δ:ℝ:=b-t
    have hδ:0<δ:=by unfold δ;linarith
    let A:=fun r=>stepTail u x e a b δ r
    let B:=fun r:ℝ=>{y:BVSpace d|y∈ball x r ∧ t< u y}
    let C:=ENNReal.ofReal ((1/4:ℝ)^d)
    have hC:0< C:=ENNReal.ofReal_pos.mpr (by positivity)
    have HT:Tendsto (fun r:ℝ=>volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r))
        (𝓝[>] 0) (𝓝 0):=by
      simpa only [add_zero] using ((stepTail_tends_zero hm x e a b hδ hE).add (strong_superlevelZero_density hm hzero))
    have H:∀ᶠ r:ℝ in 𝓝[>] 0,C≤ volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let Q:=ball (x+(r/2)•e) (r/4)
      have hQV:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have hSub:Q⊆A r∪B r:=by
        intro y hy
        have hY:=high_subball x e he hr hy
        by_cases h:t< u y
        · exact Or.inr ⟨hY.1,h⟩
        · refine Or.inl ⟨hY.1,?_⟩
          rw [if_pos hY.2]
          unfold δ
          exact (show b-t≤-(u y-b) by linarith).trans (neg_le_abs _)
      rw [←hQV,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    exact (not_le_of_gt hC) (ge_of_tendsto HT H)
  unfold actualApproxUpperRep
  apply le_antisymm
  · apply le_of_not_gt
    intro HH
    obtain ⟨t,hBt,hh⟩:=EReal.exists_between_coe_real HH
    have hT:b< t:=EReal.coe_lt_coe_iff.mp hBt
    exact (not_lt_of_ge (sInf_le (show (t:EReal)∈{z:EReal|∃ v:ℝ,z=(v:EReal) ∧ strongApproxValue (superlevelIndicator u v) x 0}
      from ⟨t,rfl,hAbove t hT⟩))) hh
  · apply le_sInf
    rintro _ ⟨t,rfl,hzero⟩
    rw [EReal.coe_le_coe_iff]
    exact le_of_not_gt (fun ht=>hBelow t ht hzero)

end
end R136

end

/-! ## R136.BVJumpSingular -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma volume_null_of_finite_surface {n:ℕ} {S:Set (BVSpace (n+1))}
    (hS:surfaceMeasure n S<⊤):volume S=0:=by
  have hH:μH[(n:ℝ)] S≠⊤:=by
    intro h
    unfold surfaceMeasure at hS
    rw [Measure.smul_apply,smul_eq_mul,h,ENNReal.mul_top (surfaceFactor_pos n).ne'] at hS
    exact lt_irrefl _ hS
  have H:μH[((n+1:ℕ):ℝ)] S=0:=
    (hausdorffMeasure_zero_or_top (by exact_mod_cast Nat.lt_succ_self n) S).resolve_right hH
  rw [←normalized_hausdorff_volume (n+1),Measure.smul_apply,smul_eq_mul,H,mul_zero]

theorem actualJumpSet_volume_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume):volume (actualJumpSet u)=0:=by
  obtain ⟨B,f,hf,hCover⟩:=actualJumpSet_small_graph_cover hu (κ:=1/4) (by norm_num) (by norm_num)
  let C:=fun j:JumpGraphIndex=>range (graphChart (B j) 0 (f j))
  have hNull(j:JumpGraphIndex)(m:ℕ):volume (C j∩closedBall 0 m)=0:=
    volume_null_of_finite_surface (graph_surface_bounded_finite (B j) 0 (hf j) inter_subset_left inter_subset_right)
  have hC(j:JumpGraphIndex):volume (C j)=0:=by
    apply measure_mono_null (t:=⋃m:ℕ,C j∩closedBall 0 m) ?_ (measure_iUnion_null (hNull j))
    intro x hx
    obtain ⟨m,hm⟩:=exists_nat_gt (‖x‖)
    refine mem_iUnion.mpr ⟨m,hx,?_⟩
    rw [mem_closedBall,dist_zero_right];exact hm.le 
  exact measure_mono_null hCover (measure_iUnion_null hC)

theorem actualJumpCore_volume_null {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤ u y) (G:PolarGradient univ u):
    volume (actualJumpCore u)=0:=by
  have H:=actualJumpSet_eq_continuity_complement_ae hn hm hu hN G
  have hVolAC:(volume:Measure (BVSpace (n+1)))≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=by
    intro S hS
    apply volume_null_of_finite_surface
    rw [(surfaceMeasure_null_iff S).mpr hS]
    exact ENNReal.zero_lt_top
  have hAe:actualJumpSet u =ᵐ[volume] actualJumpCore u:=by
    filter_upwards [hVolAC.ae_le H] with x hx
    exact hx
  rw [←measure_congr hAe]
  exact actualJumpSet_volume_null hu

/-- Once the canonical Cantor variation is zero, the actual singular
part is precisely restriction of the variation to its jump set. -/
theorem actualSingular_mass_of_noCantor {n:ℕ} (hn:1≤ n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤ u y) (K:PolarGradient univ u)
    (hCant:letI:IsFiniteMeasure K.mass:=⟨K.finite⟩;actualCantorMass K.mass n=0):
    K.mass.singularPart volume=K.mass.restrict (actualJumpCore u):=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let μ:=K.mass.singularPart volume
  letI:IsFiniteMeasure μ:=⟨((K.mass.singularPart_le volume) univ).trans_lt K.finite⟩
  let A:=HcorePieces μ n
  let J:=actualJumpCore u
  have hJ:MeasurableSet J:=(strongContinuityLocus_local_measurable hu).compl
  have hz(j:ℕ):μ (A j∩Jᶜ)=0:=by
    let S:=A j∩Jᶜ
    have hH:μH[(n:ℝ)] S<⊤:=(measure_mono inter_subset_left).trans_lt ((HcorePieces_spec μ n).1 j).2
    have hSub:S⊆strongContinuityLocus u:=by simpa only [S,J,actualJumpCore,compl_compl] using (inter_subset_right: A j∩strongContinuityLocus u⊆strongContinuityLocus u)
    have H:=actualBV_continuity_finite_hausdorff_null hu K hH hSub
    exact le_antisymm (((K.mass.singularPart_le volume) S).trans_eq H) (zero_le)
  have hCore:μ (Hcore μ n∩Jᶜ)=0:=by
    rw [Hcore,iUnion_inter]
    exact measure_iUnion_null hz
  change μ.restrict (Hcore μ n)ᶜ=0 at hCant
  have hComp:μ (Hcore μ n)ᶜ=0:=Measure.restrict_eq_zero.mp hCant
  have hJz:μ Jᶜ=0:=by
    apply measure_mono_null (t:=(Hcore μ n∩Jᶜ)∪(Hcore μ n)ᶜ) ?_ (measure_union_null hCore hComp)
    intro x hx
    by_cases hh:x∈Hcore μ n
    · exact Or.inl ⟨hh,hx⟩
    · exact Or.inr hh
  have hRestr:μ.restrict J=μ:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];exact hJz)
  have hAC:actualACMass K.mass J=0:=actualACMass_ac K.mass (actualJumpCore_volume_null hn hm hu hN K)
  have he:=K.mass.rnDeriv_add_singularPart volume
  change actualACMass K.mass+μ=K.mass at he
  have Hd:=congrArg (fun ρ:Measure (BVSpace (n+1))=>ρ.restrict J) he
  change (actualACMass K.mass+μ).restrict J=K.mass.restrict J at Hd
  rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hAC,zero_add,hRestr] at Hd
  exact Hd

end
end R136

end

/-! ## R136.ActualMaxJumpAE -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- The actual upper approximate value and the two actual jump traces
identify the maximal jump completely at codimension-one almost every point. -/
theorem actualMax_jump_ae {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀ y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let U:=actualMaxReal α g
    ∀ᵐ x ∂surfaceMeasure n,
      ((actualJumpCore U).indicator (BVJumpHeight K.mass) x=
        (actualJumpCore g).indicator (fun y=>ENNReal.ofReal (max ((actualApproxUpperRep g y).toReal-U y) 0)) x) ∧
      (x∈actualJumpCore U→K.polar x=G.polar x):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  have hUm:Measurable U:=actualMaxReal_measurable hα.le g
  have hUN:∀y,0≤ U y:=fun _=>ENNReal.toReal_nonneg
  have hS:=surfaceMeasure_ac_hausdorff n
  filter_upwards [hS.ae_le (actualBV_nonnegative_step_ae hn hm hg hN G),
    hS.ae_le (actualBV_nonnegative_local_step_ae hn hUm hUloc hUN K),
    hS.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G),
    hS.ae_le (actualJumpSet_eq_continuity_complement_ae hn hUm hUloc hUN K),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hg.locallyIntegrable G),
    hS.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hUm hUloc K)] with x hx hxU hJ hJU hD hDU
  obtain ⟨a,b,e,he,hab,hE⟩:=hx
  obtain ⟨c,D,f,hf,hcd,hF⟩:=hxU
  let p:=U x
  let q:=max p b
  have hpq:p≤ q:=le_max_left _ _
  have hStep:Tendsto (fun r:ℝ=>posBallAvg (stepError U p q x e) x r) (𝓝[>] 0) (𝓝 0):=
    upgrade_step_density_to_strong hUm hUloc x f e c D p q hF
      (fun δ hδ=>actualMax_step_trace_density hα hm hg hN x e he hab hE hδ)
  have hJg:(x∈actualJumpCore g)↔a< b:=by
    constructor
    · intro hx
      by_contra! h
      have hEq:a=b:=le_antisymm hab h
      rw [←hEq] at hE
      have heq:stepError g a a x e=(fun y=>ENNReal.ofReal |g y-a|):=by funext y;simp [stepError]
      rw [heq] at hE
      exact hx ⟨a,hE⟩
    · intro h
      exact hJ.mp ⟨a,b,e,he,h,hE⟩
  have hJu:(x∈actualJumpCore U)↔p< q:=by
    constructor
    · intro hx
      by_contra! h
      have hEq:p=q:=le_antisymm hpq h
      rw [←hEq] at hStep
      have heq:stepError U p p x e=(fun y=>ENNReal.ofReal |U y-p|):=by funext y;simp [stepError]
      rw [heq] at hStep
      exact hx ⟨p,hStep⟩
    · intro h
      exact hJU.mp ⟨p,q,e,he,h,hStep⟩
  have hUp:=actualApproxUpper_eq_step_upper hm x e he hab hE
  have hA:=step_trace_nonneg hm hN x e he hab hE
  have hb:0≤ b:=hA.trans hab
  have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    step_model_finite_value hα.le hA hab hm hg hN x e hE
  have hpa:a≤ p:=by
    have H:ENNReal.ofReal a≤ posMax α (fun y=>ENNReal.ofReal (g y)) x:=
      (le_add_of_nonneg_right (zero_le)).trans (step_model_contact_lower hα.le hA hab hm hN x e he hE)
    have HH:ENNReal.ofReal a≤ ENNReal.ofReal p:=by
      change ENNReal.ofReal a≤ ENNReal.ofReal ((posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal)
      rw [ENNReal.ofReal_toReal hFin]
      exact H
    exact (ENNReal.ofReal_le_ofReal_iff (hUN x)).mp HH
  by_cases h:b≤ p
  · have hQ:q=p:=max_eq_left h
    have hNot:x∉actualJumpCore U:=fun hx=>lt_irrefl p (by simpa only [hQ] using hJu.mp hx)
    refine ⟨?_,fun hx=>(hNot hx).elim⟩
    rw [Set.indicator_of_notMem hNot]
    by_cases hX:x∈actualJumpCore g
    · rw [Set.indicator_of_mem hX,hUp,EReal.toReal_coe,max_eq_right (sub_nonpos.mpr h),ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hX]
  · have hbp:p< b:=lt_of_not_ge h
    have hQ:q=b:=max_eq_right hbp.le
    have hX:x∈actualJumpCore g:=hJg.mpr (hpa.trans_lt hbp)
    have hpq':p< q:=by rwa [hQ]
    have hY:x∈actualJumpCore U:=hJu.mpr hpq'
    have H:=hD a b e he (hJg.mp hX) hE
    have HH:=hDU p q e he hpq' hStep
    have hHeight:=BVJumpHeight_eq_of_density K.mass x (sub_nonneg.mpr hpq) HH.2
    refine ⟨?_,fun _=>HH.1.trans H.1.symm⟩
    rw [Set.indicator_of_mem hY,Set.indicator_of_mem hX,hHeight,hUp,EReal.toReal_coe,max_eq_left (sub_nonneg.mpr hbp.le),hQ]
end
end R136

end

/-! ## R136.ActualMaxJumpFormula -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact positive weight on the genuine approximate jump set, using
the actual approximate upper limit rather than an abstract trace. -/
def maximalJumpWeight {n:ℕ} (α:ℝ) (g:BVSpace (n+1)→ℝ):BVSpace (n+1)→ℝ≥0∞:=
  fun x=>ENNReal.ofReal (max ((actualApproxUpperRep g x).toReal-actualMaxReal α g x) 0)

/-- Theorem 1.2's vector measure formula whenever the actual output
has its finite BV certificate: the separate endpoint paper supplies
the latter. The normalized H^(d-1) jump weight and the polar orientation
are both actual, and yield every component on every measurable set. -/
theorem actual_maximal_jump_formula_measurable {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀ y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let U:=actualMaxReal α g
    let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
    K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  let σ:=K.mass.singularPart volume
  let surf:=surfaceMeasure n
  let ν:=(surf.restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
  have hUm:Measurable U:=actualMaxReal_measurable hα.le g
  have hUN:∀y,0≤ U y:=fun _=>ENNReal.toReal_nonneg
  have hJU:MeasurableSet (actualJumpCore U):=(strongContinuityLocus_local_measurable hUloc).compl
  have hJG:MeasurableSet (actualJumpCore g):=(strongContinuityLocus_local_measurable hg.locallyIntegrable).compl
  have hCant:=actual_maximal_no_Cantor hα hg hN G hUloc K
  have hCore:=actualSingular_mass_of_noCantor hn hUm hUloc hUN K hCant
  have hJump:=actual_jump_measure_exact hn hUm hUloc hUN K
  have hAE:=actualMax_jump_ae hn hα hm hg hN G hUloc K
  have hCoreEq:σ=(surf.restrict (actualJumpCore U)).withDensity (BVJumpHeight K.mass):=hCore.trans hJump
  have hAeJ:(actualJumpSet g) =ᵐ[surf] (actualJumpCore g):=
    (surfaceMeasure_ac_hausdorff n).ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G)
  have hνJ:ν=(surf.restrict (actualJumpCore g)).withDensity (maximalJumpWeight α g):=by
    unfold ν
    rw [Measure.restrict_congr_set hAeJ]
  have hMeasures:σ=ν:=by
    rw [hCoreEq,hνJ,←withDensity_indicator hJU,←withDensity_indicator hJG]
    apply withDensity_congr_ae
    filter_upwards [hAE] with x hx
    exact hx.1
  refine ⟨hMeasures,?_⟩
  have hσSurf:σ≪surf:=by
    rw [hCoreEq]
    exact (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hσJ:∀ᵐ x ∂σ,x∈actualJumpCore U:=by
    change ∀ᵐ x ∂(K.mass.singularPart volume),x∈actualJumpCore U
    rw [hCore]
    exact ae_restrict_mem hJU
  have hEq:∀ᵐ x ∂σ,K.polar x=G.polar x:=by
    filter_upwards [hσSurf.ae_le hAE,hσJ] with x hx hy
    exact hx.2 hy
  intro v S
  change (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂σ)=∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν
  rw [←hMeasures]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with x hx
  rw [hx]

lemma actualApproxUpperRep_ae_eq {d:ℕ} {u w:BVSpace d→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w):actualApproxUpperRep u=actualApproxUpperRep w:=by
  funext x
  unfold actualApproxUpperRep
  congr 1
  ext z
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,strongApproxValue_ae_congr (h.fun_comp (fun y:ℝ=>if t< y then 1 else 0)) ht⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,strongApproxValue_ae_congr (h.symm.fun_comp (fun y:ℝ=>if t< y then 1 else 0)) ht⟩

lemma actualJumpSet_ae_eq {n:ℕ} {u w:BVSpace (n+1)→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace (n+1)))]w):actualJumpSet u=actualJumpSet w:=by
  have he(a b:ℝ)(x e:BVSpace (n+1))(r:ℝ):
      posBallAvg (stepError u a b x e) x r=posBallAvg (stepError w a b x e) x r:=by
    unfold posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae h] with y hy
    simp [stepError,hy]
  ext x
  constructor <;> rintro ⟨a,b,e,he',hab,hE⟩ <;> refine ⟨a,b,e,he',hab,?_⟩
  · exact hE.congr (he a b x e)
  · exact hE.congr (fun r=>(he a b x e r).symm)

/-- Full nonnegative integrable input scope, with arbitrary a.e.
representatives. Only the genuinely separate global output BV
existence is a hypothesis here. -/
theorem actual_maximal_jump_formula {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hg:Integrable g volume)(hN:∀ y,0≤ g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
    K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν):=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  have hJ:=actualJumpSet_ae_eq he
  have hApprox:=actualApproxUpperRep_ae_eq he
  have hw:maximalJumpWeight α g=maximalJumpWeight α g':=by unfold maximalJumpWeight;rw [hApprox,hU]
  have H:=actual_maximal_jump_formula_measurable hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))
  dsimp [polarGradient_ae_congr] at H
  rw [hJ,hw]
  exact H

end
end R136

end

/-! ## R136.BVAbsoluteValueBudget -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- Genuine absolute-value BV certificate with a dimension-dependent
total variation bound (sufficient for aperture constants); no assumed
BV chain rule. -/
theorem actualBV_absolute_polar_budget {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume)(G:PolarGradient univ u):
    ∃ H:PolarGradient univ (fun x=>|u x|),H.mass univ≤ ENNReal.ofReal (6*(d:ℝ))*G.mass univ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hAbs:LocallyIntegrable (fun x=>|u x|) volume:=by
    simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
  let C:ℝ:=2*(G.mass univ).toReal
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions _ hAbs (fun _=>C) (fun _=>by unfold C;positivity) (by
    intro i φ B hB hb
    let v:=EuclideanSpace.single i (1:ℝ)
    have hv:‖v‖=1:=by simp [v]
    change ‖-(∫ x,|u x| *fderiv ℝ φ.1 x v)‖≤ C*B
    rw [norm_neg,Real.norm_eq_abs]
    have H:=absolute_weighted_action hu G φ.1 φ.2.1 φ.2.2 v
    rw [hv,mul_one] at H
    have hI:(∫ x,|φ.1 x| ∂G.mass)≤ B*(G.mass univ).toReal:=by
      have HH:=integral_mono_of_nonneg (μ:=G.mass) (Eventually.of_forall fun x=>abs_nonneg (φ.1 x))
        (integrable_const B) (Eventually.of_forall hb)
      simpa only [integral_const,smul_eq_mul,Measure.real_def,mul_comm B] using HH
    exact H.trans (by unfold C; linarith))
  refine ⟨H,hH.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C
  rw [show (d:ℝ)*(3*(2*(G.mass univ).toReal))=6*(d:ℝ)*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]

end
end R136

end

/-! ## R136.ActualR136TheoremTwo -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact separate input, Theorem 1.1 of the cited endpoint Sobolev
paper (Hexagon 2612.07139v2): genuine all-radius positive-aperture
maximal output variation. This is a proposition, not an axiom. -/
def PositiveApertureGlobalBV (n:ℕ) (α:ℝ):Prop:=
    ∃ C:ℝ,0< C ∧ ∀g:BVSpace (n+1)→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,(∀x,0≤ g x)→
    LocallyIntegrable (actualMaxReal α g) volume ∧
    ∃ K:PolarGradient univ (actualMaxReal α g),K.mass univ≤ ENNReal.ofReal C*G.mass univ

lemma actualMax_mass_ac_of_variation_ae {n:ℕ} (hn:1≤ n) {α:ℝ} (hα:1≤α)
    {g:BVSpace (n+1)→ℝ} (hg:Integrable g volume) (hN:∀y,0≤ g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):K.mass≪volume:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  exact actualMax_mass_ac_of_variation hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))

/-- Literal vector singular-part formula for every actual signed BV
input, after applying the separately cited global endpoint theorem.
The normal is the genuine polar of |u|, which is proved to be the
higher-trace direction on its actual approximate jump set. -/
theorem actual_R136_theorem_1_2_jump_after_endpoint {n:ℕ} (hn:1≤ n) (α:ℝ) (hα:0<α)
    (hEnd:PositiveApertureGlobalBV n α):
    ∀u:BVSpace (n+1)→ℝ,Integrable u volume→
    ∀G:PolarGradient univ u,
    let g:=fun y=>|u y|
    let U:=actualMaxReal α g
    LocallyIntegrable U volume ∧ ∃ (H:PolarGradient univ g)(K:PolarGradient univ U),
      let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
      K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (H.polar x) v ∂ν):=by
  obtain ⟨C,hC,hB⟩:=hEnd
  intro u hu G
  obtain ⟨H,_⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  obtain ⟨hLoc,K,hBudget⟩:=hB _ hu.abs H (fun _=>abs_nonneg _)
  exact ⟨hLoc,H,K,actual_maximal_jump_formula hn hα hu.abs (fun _=>abs_nonneg _) H hLoc K⟩

/-- The precise threshold for global integrable weak gradient on all
actual signed BV data. The failure branch needs no endpoint theorem.
The positive branch uses exactly the separately cited global BV bound. -/
theorem actual_R136_theorem_1_2_threshold_after_endpoint {n:ℕ} (hn:1≤ n) (α:ℝ) (hα:0<α)
    (hEnd:PositiveApertureGlobalBV n α):
    (∃ C:ℝ,0< C ∧ ∀u:BVSpace (n+1)→ℝ,Integrable u volume→∀G:PolarGradient univ u,
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧
      ∃ F:BVSpace (n+1)→BVSpace (n+1),Integrable F volume ∧
        (∫ x,‖F x‖)≤ C*(G.mass univ).toReal ∧
        ∀ (φ:BVSpace (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
          ∀v:BVSpace (n+1),-(∫ x,U x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v) ↔ 1≤α:=by
  constructor
  · rintro ⟨C,hC,hAll⟩
    by_contra! h
    obtain ⟨g,hg,hN,hBad⟩:=actual_aperture_lt_one_counterexample (n:=n) hα h
    obtain ⟨gi,⟨G⟩⟩:=hg
    obtain ⟨loc,F,hF,hBound,hIBP⟩:=hAll g gi G
    have hEq:(fun x=>|g x|)=g:=funext fun x=>abs_of_nonneg (hN x)
    rw [hEq] at loc hIBP
    exact hBad ⟨loc,F,hF,hIBP⟩
  · intro h1
    obtain ⟨C,hC,hB⟩:=hEnd
    refine ⟨C*(6*((n+1:ℕ):ℝ)),by positivity,?_⟩
    intro u hu G
    obtain ⟨H,hH⟩:=actualBV_absolute_polar_budget hu.locallyIntegrable G
    obtain ⟨hLoc,K,hBudget⟩:=hB _ hu.abs H (fun _=>abs_nonneg _)
    have hAC:=actualMax_mass_ac_of_variation_ae hn h1 hu.abs (fun _=>abs_nonneg _) H hLoc K
    obtain ⟨_,F,hF,hNorm,hIBP⟩:=actualW11_of_ac_polar hLoc K hAC
    refine ⟨hLoc,F,hF,?_,hIBP⟩
    have HBound:K.mass univ≤ ENNReal.ofReal (C*(6*((n+1:ℕ):ℝ)))*G.mass univ:=by
      apply hBudget.trans
      rw [ENNReal.ofReal_mul hC.le,mul_assoc]
      exact mul_le_mul_right hH _
    have hb:ENNReal.ofReal (C*(6*((n+1:ℕ):ℝ)))*G.mass univ≠⊤:=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
    have HH:=ENNReal.toReal_mono hb HBound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←hNorm] at HH
    exact HH

end
end R136

end
