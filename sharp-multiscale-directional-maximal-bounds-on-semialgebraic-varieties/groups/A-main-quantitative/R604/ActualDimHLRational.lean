module
public import R604.ActualPlaneSlice

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section

theorem dimCenteredHL_allRadii {d:ℕ} (g:Ambient d→ℝ≥0∞) (x:Ambient d):
    HL.posMax 0 g x=⨆r:ℝ,⨆(_:0<r),HL.posBallAvg g x r:=by
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨r,hr,y,hxy,ha⟩:=HL.posMax_witness hc
    have hy:y=x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    exact ha.trans_le ((le_iSup (fun _ : 0<r=>HL.posBallAvg g x r) hr).trans (le_iSup (fun r:ℝ=>⨆ (_:0<r),HL.posBallAvg g x r) r))
  · exact iSup_le fun r=>iSup_le fun hr=>HL.posAvg_le_max hr (by simp)

theorem dimCenteredHL_rat {d:ℕ} (hd:0<d) (g:Ambient d→ℝ≥0∞) (x:Ambient d):
    HL.posMax 0 g x=⨆q:ℚ,⨆(_:0<q),HL.posBallAvg g x (q:ℝ):=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  rw [dimCenteredHL_allRadii]
  apply le_antisymm
  · refine iSup_le fun r=>iSup_le fun hr=>?_
    apply le_of_forall_lt
    intro c hc
    have hcfin:c≠⊤:=ne_top_of_lt hc
    have hvol:c*volume (ball x r)<∫⁻y in ball x r,g y:=(HL.lt_posBallAvg_iff g x hr).mp hc
    have hC:ContinuousAt (fun s:ℝ=>c*volume (ball x s)) r :=
      (ENNReal.continuous_const_mul hcfin).continuousAt.comp (HL.volume_ball_continuousAt x hr)
    have hev:∀ᶠ s:ℝ in 𝓝 r,c*volume (ball x s)<∫⁻y in ball x r,g y:=hC.eventually (Iio_mem_nhds hvol)
    obtain ⟨δ,hδ,hs⟩:=Metric.eventually_nhds_iff_ball.mp hev
    obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show r<r+δ by linarith)
    have hqr:0<(q:ℝ):=hr.trans hq
    have hqp:0<q:=by exact_mod_cast hqr
    have hdist:(q:ℝ)∈ball r δ:=by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]
      linarith
    have H:=hs (q:ℝ) hdist
    have H':c*volume (ball x (q:ℝ))<∫⁻y in ball x (q:ℝ),g y:=
      H.trans_le (lintegral_mono_set (ball_subset_ball hq.le))
    have hqavg:c<HL.posBallAvg g x (q:ℝ):=(HL.lt_posBallAvg_iff g x hqr).mpr H'
    exact hqavg.trans_le ((le_iSup (fun _ : 0<q=>HL.posBallAvg g x (q:ℝ)) hqp).trans (le_iSup (fun q:ℚ=>⨆ (_:0<q),HL.posBallAvg g x (q:ℝ)) q))
  · exact iSup_le fun q=>iSup_le fun hq=>le_iSup_of_le (q:ℝ) (le_iSup (fun _ : 0<(q:ℝ)=>HL.posBallAvg g x (q:ℝ)) (by exact_mod_cast hq))

def slicedDimHL {d:ℕ} {Y:Type*} (g:Ambient d×Y→ℝ≥0∞) (p:Ambient d×Y):ℝ≥0∞:=
  HL.posMax 0 (fun t=>g (t,p.2)) p.1

theorem slicedDimHL_measurable {d:ℕ} (hd:0<d) {Y:Type*} [MeasurableSpace Y]
    (g:Ambient d×Y→ℝ≥0∞) (hg:Measurable g):
    Measurable (slicedDimHL g):=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hEq:slicedDimHL g=fun p=>⨆q:ℚ,⨆(_:0<q),HL.posBallAvg (fun t=>g (t,p.2)) p.1 (q:ℝ):=by
    funext p
    exact dimCenteredHL_rat hd _ _
  rw [hEq]
  apply Measurable.iSup
  intro q
  apply Measurable.iSup
  intro hq
  unfold HL.posBallAvg
  have hConst:∀p:Ambient d×Y,volume (ball p.1 (q:ℝ))=ENNReal.ofReal ((q:ℝ)^d)*HL.unitVolume d:=
    fun p=>HL.volume_ball_scale p.1 (by exact_mod_cast hq)
  simp_rw [hConst]
  apply Measurable.div_const
  have hM:Measurable (fun s:(Ambient d×Y)×Ambient d=>
      (ball s.1.1 (q:ℝ)).indicator (fun t=>g (t,s.1.2)) s.2):=by
    have hSet:MeasurableSet {s:(Ambient d×Y)×Ambient d|dist s.2 s.1.1<(q:ℝ)}:=
      measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_const
    have hG:Measurable (fun s:(Ambient d×Y)×Ambient d=>g (s.2,s.1.2)):=
      hg.comp (measurable_snd.prodMk measurable_fst.snd)
    exact hG.indicator hSet
  have H:=hM.lintegral_prod_right' (ν:=volume)
  convert H using 1
  funext p
  change (∫⁻y in ball p.1 (q:ℝ),g (y,p.2))=∫⁻y,(ball p.1 (q:ℝ)).indicator (fun t=>g (t,p.2)) y
  rw [lintegral_indicator measurableSet_ball]

end
end R604
