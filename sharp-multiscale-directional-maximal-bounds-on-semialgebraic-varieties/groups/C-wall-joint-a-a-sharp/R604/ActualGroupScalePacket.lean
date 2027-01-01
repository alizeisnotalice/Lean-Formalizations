module
public import R604.ActualGroupScaleSigns

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem packetGroupAverage_eq_positiveBox {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (f:AmbientPacket n) (x:Ambient n):
    ENNReal.ofReal (groupAverage v r f x)=groupPositiveBox v r (fun x=>ENNReal.ofReal ‖f x‖) x:=by
  have hf:Measurable f:=f.continuous.measurable
  let A:Set (Ambient s):={t|∀i:Fin s,t i∈Icc (-1:ℝ) 1}
  let B:Set (Fin s→ℝ):=Set.pi univ (fun _=>Icc (-1:ℝ) 1)
  let e:=MeasurableEquiv.toLp 2 (Fin s→ℝ)
  have hp:=PiLp.volume_preserving_toLp (Fin s)
  have hA:MeasurableSet A:=by
    have hEq:A=⋂i:Fin s,{t:Ambient s|t i∈Icc (-1:ℝ) 1}:=by ext t;simp [A]
    rw [hEq]
    exact MeasurableSet.iInter fun i=>measurableSet_Icc.preimage (by fun_prop)
  have hB:MeasurableSet B:=MeasurableSet.pi countable_univ fun _ _=>measurableSet_Icc
  have hPre:e ⁻¹' A=B:=by
    ext t
    simp only [A,B,mem_preimage,mem_setOf_eq,Set.mem_pi,mem_univ,true_implies]
    rfl
  let g:Ambient s→ℝ:=fun t=>‖f (x-∑i:Fin s,(r i*t i) • v i)‖
  have hg:Measurable g:=(hf.comp (by fun_prop)).norm
  have hInt:(∫⁻t in A,ENNReal.ofReal (g t) ∂volume)=
      ∫⁻t,ENNReal.ofReal (g (e t)) ∂groupBoxMeasure s:=by
    rw [groupBoxMeasure_cube,←lintegral_indicator hA,←hp.lintegral_comp ((hg.ennreal_ofReal).indicator hA),←lintegral_indicator hB]
    apply lintegral_congr
    intro t
    change A.indicator (fun x=>ENNReal.ofReal (g x)) (e t)=B.indicator (fun p=>ENNReal.ofReal (g (e p))) t
    by_cases ht:t∈B
    · have ht':e t∈A:=by rw [←hPre] at ht;exact ht
      rw [indicator_of_mem ht,indicator_of_mem ht']
    · have ht':e t∉A:=by rw [←hPre] at ht;exact ht
      rw [indicator_of_notMem ht,indicator_of_notMem ht']
  have hI:IntegrableOn g A:=by
    have hC:IntegrableOn (fun _:Ambient s=>SchwartzMap.seminorm ℝ 0 0 f) A:=
      integrableOn_const (by change volume (groupRadiusBox (fun _:Fin s=>1))≠⊤;rw [groupRadiusBox_volume];exact groupRadiusVolume_finite _)
    apply hC.mono' hg.aestronglyMeasurable
    filter_upwards [] with t
    change ‖‖f (x-∑i:Fin s,(r i*t i) • v i)‖‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact SchwartzMap.norm_le_seminorm ℝ f _
  have hCompare:ENNReal.ofReal (∫t in A,g t)=∫⁻t in A,ENNReal.ofReal (g t) ∂volume:=by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _=>norm_nonneg _))]
  change ENNReal.ofReal (((2:ℝ)^s)⁻¹*∫t in A,g t)=_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  unfold groupPositiveBox
  rw [ENNReal.div_eq_inv_mul]
  rw [hInt] at hCompare
  rw [hCompare]
  rfl


theorem groupAverage_packet_continuous {n s:ℕ} (v:Fin s→Ambient n) (f:AmbientPacket n)
    (x:Ambient n):Continuous (fun r:Fin s→ℝ=> groupAverage v r f x):=by
  rw [continuous_iff_continuousAt]
  intro r
  unfold ContinuousAt
  let A:=groupRadiusBox (fun _:Fin s=>(1:ℝ))
  let G:=fun (u:Fin s→ℝ) (t:Ambient s)=>‖f (x-∑i:Fin s,(u i*t i) • v i)‖
  have hC:IntegrableOn (fun _:Ambient s=>SchwartzMap.seminorm ℝ 0 0 f) A:=
    integrableOn_const (by dsimp [A];rw [groupRadiusBox_volume];exact groupRadiusVolume_finite _)
  have H:Tendsto (fun u=>∫t in A,G u t) (𝓝 r) (𝓝 (∫t in A,G r t)):=by
    have hMeas:∀ᶠ u in 𝓝 r,AEStronglyMeasurable (G u) (volume.restrict A):=
      Filter.Eventually.of_forall (fun u=>(show Continuous (G u) by dsimp [G];fun_prop).aestronglyMeasurable)
    have hBd:∀ᶠ u in 𝓝 r,∀ᵐ t ∂volume.restrict A,‖G u t‖≤SchwartzMap.seminorm ℝ 0 0 f:=by
      filter_upwards [] with u
      filter_upwards [] with t
      dsimp [G]
      rw [abs_of_nonneg (norm_nonneg _)]
      exact SchwartzMap.norm_le_seminorm ℝ f _
    have hLim:∀ᵐ t ∂volume.restrict A,Tendsto (fun u=>G u t) (𝓝 r) (𝓝 (G r t)):=by
      filter_upwards [] with t
      exact (show Continuous (fun u=>G u t) by dsimp [G];fun_prop).continuousAt
    exact tendsto_integral_filter_of_dominated_convergence (fun _=>SchwartzMap.seminorm ℝ 0 0 f) hMeas hBd hC hLim
  exact Tendsto.const_mul _ H

/-- Exact scaling invariance for the original independent-radius
maximal function on Schwartz functions, including zero coefficients. -/
theorem groupMaximal_packet_scaled_le {n s:ℕ} (v:Fin s→Ambient n) (a:Fin s→ℝ)
    (f:AmbientPacket n) (x:Ambient n):
    groupMaximal ({()}:Finset Unit) (fun _ i=>a i • v i) f x≤
      groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  unfold groupMaximal
  apply iSup_le
  intro z
  apply iSup_le
  intro hz
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  rw [packetGroupAverage_eq_positiveBox,groupPositiveBox_scaled,
    groupPositiveBox_abs_radius _ _ f.continuous.measurable.norm.ennreal_ofReal,←packetGroupAverage_eq_positiveBox]
  let r0:Fin s→ℝ:=fun i=>|a i*r i|
  let R:ℕ→Fin s→ℝ:=fun m i=>r0 i+((m:ℝ)+1)⁻¹
  have hR:∀m i,0<R m i:=by intro m i;dsimp [R,r0];positivity
  have hlim:Tendsto R atTop (𝓝 r0):=by
    apply tendsto_pi_nhds.mpr
    intro i
    have H:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have H':Tendsto (fun m:ℕ=>((m:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp H
    simpa [R] using tendsto_const_nhds.add H'
  have hG:=((groupAverage_packet_continuous v f x).tendsto r0).comp hlim
  have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hG
  apply le_of_tendsto hT
  filter_upwards [] with m
  exact le_iSup_of_le () (le_iSup_of_le (Finset.mem_singleton_self ())
    (le_iSup_of_le (R m) (le_iSup (fun _:∀i,0<R m i=>ENNReal.ofReal (groupAverage v (R m) f x)) (hR m))))

end
end R604
