module
public import Gap.Core.Rough.Mass
public import Gap.Recovery.Section10.PhaseTransportGraphValue
public import Gap.Recovery.Section10.PhaseLpLiminfCost
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
set_option maxHeartbeats 2800000 in
theorem actual_M20_weak_primitive_value (hn:0<n){l:ℝ}(hl:0<l){f:Amb n→ℝ}(hf:MemLp f 2 (round n)):
    roundH2Value (roundPrimitiveGraphMap hn hl.le (hf.toLp f))=ᵐ[round n]
      fun x=>integrateHeat l (round n) f x:=by
  let μ:=round n
  let F:=hf.toLp f
  let U:=roundH2Value (roundPrimitiveGraphMap hn hl.le F)
  let a k:=shortDyadicFraction l k
  have ha(k:ℕ):0<a k:=shortDyadicFraction_pos hl k
  have hal(k:ℕ):a k≤l:=shortDyadicFraction_le hl k
  let V k:=roundH2Value (roundPrimitiveGraphMap hn hl.le F-roundPrimitiveGraphMap hn (ha k).le F)
  have hA:Tendsto a atTop (𝓝 0):=shortDyadicFraction_tendsto l
  have hA':Tendsto a atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨hA,Eventually.of_forall ha⟩
  have hGraph:Tendsto (fun k=>roundPrimitiveGraphMap hn (ha k).le F) atTop (𝓝 0):=by
    have hEq:(fun k=>roundPrimitiveGraphMap hn (ha k).le F)=fun k=>roundPrimitiveGraphMap hn (le_max_left 0 (a k)) F:=by
      funext k
      let J:=fun q:NNReal=>roundPrimitiveGraphMap hn q.val_nonneg F
      change J ⟨a k,(ha k).le⟩=J ⟨max 0 (a k),le_max_left _ _⟩
      exact congrArg J (NNReal.eq (max_eq_right (ha k).le).symm)
    rw [hEq]
    exact (roundPrimitiveGraphMap_initial hn F).comp hA'
  have hV:Tendsto V atTop (𝓝 U):=by
    unfold V U
    simp only [map_sub]
    have h:=((roundH2Value (n:=n)).continuous.tendsto 0).comp hGraph
    simpa only [Function.comp_apply,map_zero,sub_zero] using tendsto_const_nhds.sub h
  have hRep(k:ℕ):V k=ᵐ[μ]fun x=>∫t in a k..l,heatApply (kernel n) t f x:=by
    obtain ⟨Z,hZ,hG,hZrep⟩:=phase_primitive_graph_difference_value hn (ha k) (hal k) hf
    unfold V
    change roundH2Value (roundPrimitiveGraphMap hn hl.le (hf.toLp f)-roundPrimitiveGraphMap hn (ha k).le (hf.toLp f))=ᵐ[μ]_
    rw [hG]
    filter_upwards [(memLp_roundSupport (round_support n) hZ.continuous).coeFn_toLp,round_support n] with x hx hxS
    exact hx.trans (hZrep x hxS)
  have hSchur:Schur.Bounds μ μ (primitiveKernel l) (ENNReal.ofReal l) (ENNReal.ofReal l):=by
    refine ⟨primitive_measurable measurable_const measurable_fst measurable_snd,?_,?_⟩
    · filter_upwards [round_support n] with x hx
      simpa only [Real.exp_zero,mul_one] using (row_exact hn hl 0 hx).le
    · filter_upwards [round_support n] with y hy
      simp_rw [fun x=>primitive_symm l x y]
      simpa only [Real.exp_zero,mul_one] using (row_exact hn hl 0 hy).le
  let g:=hf.aestronglyMeasurable.mk f
  have hg:StronglyMeasurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hgEq:f=ᵐ[μ]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hg₂:MemLp g 2 μ:=(memLp_congr_ae hgEq).mp hf
  have hgFin:(∫⁻y,‖g y‖ₑ^2∂μ)≠⊤:=by
    have h:=hg₂.eLpNorm_lt_top.ne
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num: (2:ℝ≥0∞)≠⊤)] at h
    · simpa using h
    · exact hg.aestronglyMeasurable
  have hInt:∀ᵐx∂μ,Integrable (fun t=>heatApply (kernel n) t f x) (volume.restrict (Ioo 0 l)):=by
    filter_upwards [round_support n,hSchur.abs_integrable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hg hgFin] with x hx hfin
    have hI:=heat_integrable hn (round_support n) l hx hg hfin
    have hJ:Integrable (fun t=>∫y,kernel n t x y•g y∂μ) (volume.restrict (Ioo 0 l)):=hI.integral_prod_left
    apply hJ.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [heatApply,ite_eq_right ht.1.ne']
    exact integral_congr_ae (hgEq.mono fun _ h=>by dsimp only;rw [h,smul_eq_mul])
  obtain ⟨k,hk,hPoint⟩:=(tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hReps:∀ᵐx∂μ,∀m,V m x=∫t in a m..l,heatApply (kernel n) t f x:=ae_all_iff.2 hRep
  filter_upwards [hPoint,hInt,hReps] with x hx hI hR
  have hLim:Tendsto (fun m=>∫t in a (k m)..l,heatApply (kernel n) t f x) atTop
      (𝓝 (integrateHeat l μ f x)):=by
    let ν:=volume.restrict (Ioo 0 l)
    let H t:=heatApply (kernel n) t f x
    let W m:= (Ioi (a (k m))).indicator H
    have hE(m:ℕ):(∫t in a (k m)..l,H t)=∫t,W m t∂ν:=by
      rw [intervalIntegral.integral_of_le (hal _),←restrict_Ioo_eq_restrict_Ioc,integral_indicator measurableSet_Ioi]
      congr 1
      rw [Measure.restrict_restrict measurableSet_Ioi]
      apply congrArg (volume.restrict)
      ext t
      constructor
      · rintro ⟨ht,hb⟩;exact ⟨ht,(ha _).trans ht,hb⟩
      · rintro ⟨ht,ht'⟩;exact ⟨ht,ht'.2⟩
    have hJ:Tendsto (fun m=>∫t,W m t∂ν) atTop (𝓝 (∫t,H t∂ν)):=by
      refine tendsto_integral_of_dominated_convergence (fun t=>‖H t‖) (fun m=>hI.aestronglyMeasurable.indicator measurableSet_Ioi) hI.norm ?_ ?_
      · intro m;exact ae_of_all _ fun t=>by unfold W;by_cases ht:t∈Ioi (a (k m)) <;> simp [ht]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hEv:∀ᶠm in atTop,a (k m)<t:=(hA.comp hk.tendsto_atTop).eventually (gt_mem_nhds ht.1)
        apply tendsto_congr' ?_ |>.mpr tendsto_const_nhds
        exact hEv.mono fun m hm=>indicator_of_mem hm _
    change Tendsto (fun m=>∫t in a (k m)..l,H t) atTop _
    simp_rw [hE]
    unfold integrateHeat
    convert hJ using 1
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show H t=heatApply (kernel n) t f x from rfl,heatApply,ite_eq_right ht.1.ne']
    rfl
  have hLim':Tendsto (fun m=>V (k m) x) atTop (𝓝 (integrateHeat l μ f x)):=by simpa only [hR] using hLim
  exact tendsto_nhds_unique hx hLim'
end YauGap.Recovery
