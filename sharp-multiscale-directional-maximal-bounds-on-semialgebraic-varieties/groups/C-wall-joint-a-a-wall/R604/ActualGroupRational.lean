module
public import R604.ActualGroupLocal

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem groupRadiusBox_mono {s:ℕ} {r r':Fin s→ℝ} (h:∀i,r i≤r' i):
    groupRadiusBox r⊆groupRadiusBox r':=by
  intro t ht i
  have H:=ht i
  exact ⟨by linarith [H.1,h i],by linarith [H.2,h i]⟩

theorem groupRadiusVolume_mono {s:ℕ} {r r':Fin s→ℝ} (h:∀i,r i≤r' i):
    groupRadiusVolume r≤groupRadiusVolume r':=by
  unfold groupRadiusVolume
  exact Finset.prod_le_prod' fun i _=>ENNReal.ofReal_le_ofReal (by linarith [h i])

theorem groupRadiusVolume_scale {s:ℕ} {a:ℝ} (ha:0≤a) (r:Fin s→ℝ):
    groupRadiusVolume (fun i=>a*r i)=(ENNReal.ofReal a)^s*groupRadiusVolume r:=by
  unfold groupRadiusVolume
  simp_rw [show ∀i:Fin s,2*(a*r i)=a*(2*r i) from fun _=>by ring,ENNReal.ofReal_mul ha]
  rw [Finset.prod_mul_distrib]
  simp

theorem groupRadiusAvg_allRadii_rat {n s:ℕ} (v:Fin s→Ambient n) (f:Ambient n→ℂ) (x:Ambient n):
    (⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),groupRadiusAvg v r f x)=
      ⨆q:Fin s→ℚ,⨆(_:∀i,0<q i),groupRadiusAvg v (fun i=>(q i:ℝ)) f x:=by
  apply le_antisymm
  · refine iSup_le fun r=>iSup_le fun hr=>?_
    apply le_of_forall_lt
    intro c hc
    have hcF:c≠⊤:=ne_top_of_lt hc
    let A:=∫⁻t in groupRadiusBox r,ENNReal.ofReal (groupShiftNorm v f x t) ∂volume
    have hCV:c*groupRadiusVolume r<A:=
      (ENNReal.lt_div_iff_mul_lt (Or.inl (groupRadiusVolume_pos hr).ne') (Or.inl (groupRadiusVolume_finite r))).mp hc
    have hCF:c*groupRadiusVolume r≠⊤:=ENNReal.mul_ne_top hcF (groupRadiusVolume_finite r)
    have hCont:Continuous (fun a:ℝ=>(c*groupRadiusVolume r)*ENNReal.ofReal a^s):=
      (ENNReal.continuous_const_mul hCF).comp ((ENNReal.continuous_pow s).comp ENNReal.continuous_ofReal)
    have hEv:∀ᶠ a:ℝ in 𝓝 1,(c*groupRadiusVolume r)*ENNReal.ofReal a^s<A:=
      hCont.continuousAt.eventually (Iio_mem_nhds (show (c*groupRadiusVolume r)*ENNReal.ofReal (1:ℝ)^s<A by simpa using hCV))
    obtain ⟨δ,hδ,hNear⟩:=Metric.eventually_nhds_iff_ball.mp hEv
    let a:ℝ:=1+δ/2
    have ha:1<a:=by unfold a;linarith
    have haB:a∈ball (1:ℝ) δ:=by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith)]
      unfold a;linarith
    have hA:=hNear a haB
    have hQ:∀i:Fin s,∃q:ℚ,r i<(q:ℝ) ∧ (q:ℝ)<a*r i:=fun i=>exists_rat_btwn (by nlinarith [mul_lt_mul_of_pos_right ha (hr i)])
    choose q hq1 hq2 using hQ
    have hqP:∀i:Fin s,0<q i:=fun i=>by exact_mod_cast (hr i).trans (hq1 i)
    have hVq:groupRadiusVolume (fun i=>(q i:ℝ))≤(ENNReal.ofReal a)^s*groupRadiusVolume r:=by
      rw [←groupRadiusVolume_scale (by linarith)]
      exact groupRadiusVolume_mono (fun i=>(hq2 i).le)
    have hSub:groupRadiusBox r⊆groupRadiusBox (fun i=>(q i:ℝ)):=groupRadiusBox_mono (fun i=>(hq1 i).le)
    have hL:c*groupRadiusVolume (fun i=>(q i:ℝ))<
        ∫⁻t in groupRadiusBox (fun i=>(q i:ℝ)),ENNReal.ofReal (groupShiftNorm v f x t) ∂volume:=by
      apply (lt_of_le_of_lt (mul_le_mul' le_rfl hVq) ?_).trans_le (lintegral_mono_set hSub)
      convert hA using 1
      ac_rfl
    have hFinal:c<groupRadiusAvg v (fun i=>(q i:ℝ)) f x:=
      (ENNReal.lt_div_iff_mul_lt (Or.inl (groupRadiusVolume_pos (fun i=>by exact_mod_cast hqP i)).ne')
        (Or.inl (groupRadiusVolume_finite _))).mpr hL
    exact hFinal.trans_le (le_iSup_of_le q (le_iSup_of_le hqP le_rfl))
  · refine iSup_le fun q=>iSup_le fun hq=>?_
    exact le_iSup_of_le (fun i=>(q i:ℝ)) (le_iSup_of_le (show ∀i,0<(q i:ℝ) from fun i=>by exact_mod_cast hq i) le_rfl)

theorem groupMaximal_aemeasurable_measurable {α:Type*} {n s:ℕ} (E:Finset α)
    (V:α→Fin s→Ambient n) (f:Ambient n→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    AEMeasurable (groupMaximal E V f) volume:=by
  let M:Ambient n→ℝ≥0∞:=fun x=>⨆z∈E,⨆q:Fin s→ℚ,⨆(_:∀i,0<q i),groupRadiusAvg (V z) (fun i=>(q i:ℝ)) f x
  have hM:Measurable M:=by
    unfold M
    apply Measurable.biSup (E:Set α) E.finite_toSet.countable
    intro z hz
    apply Measurable.iSup
    intro q
    apply Measurable.iSup
    intro hq
    exact groupRadiusAvg_measurable _ _ hf
  have hAll:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℝ,(∀i,0<r i)→IntegrableOn (groupShiftNorm (V z) f x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>groupLocal_integrable (V z) f hf hFin)
  have hEq:groupMaximal E V f=ᵐ[volume] M:=by
    filter_upwards [hAll] with x hx
    unfold groupMaximal M
    congr 1
    funext z
    congr 1
    funext hz
    rw [←groupRadiusAvg_allRadii_rat]
    congr 1
    funext r
    congr 1
    funext hr
    exact groupAverage_eq_radiusAvg (V z) r hr f hf x (hx z hz r hr)
  exact hM.aemeasurable.congr hEq.symm

theorem groupMaximal_aemeasurable {α:Type*} {n s:ℕ} (E:Finset α) (V:α→Fin s→Ambient n)
    (f:Ambient n→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    AEMeasurable (groupMaximal E V f) volume:=by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have hfg:f=ᵐ[volume]g:=hf.ae_eq_mk
  have hi:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,ENNReal.ofReal (‖g x‖^2) ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  exact (groupMaximal_aemeasurable_measurable E V g hg (hi ▸ hFin)).congr (groupMaximal_ae_eq E V hfg).symm

end
end R604
