module
public import R604.ActualRealHL
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section

/-- Actual real ball averages, identical to EuclideanSpace 1's
positive ball averages, with literal Lebesgue normalization. -/
def realBallAvg (g:ℝ→ℝ≥0∞) (x r:ℝ):ℝ≥0∞ :=
  (∫⁻y in ball x r,g y)/ENNReal.ofReal (2*r)

theorem realBallAvg_eq (g:ℝ→ℝ≥0∞) (hg:Measurable g) (x:ℝ)
    {r:ℝ} (hr:0<r) :
    realBallAvg g x r =
      HL.posBallAvg (fun z:Ambient 1=>g (realLineIso.symm z)) (realLineIso x) r := by
  let e:=realLineIso
  let G:=fun z:Ambient 1=>g (e.symm z)
  have hG:Measurable G:=hg.comp e.symm.continuous.measurable
  have hBall:e ⁻¹' ball (e x) r=ball x r:=realLineIso_ball_preimage x r
  have hInt:(∫⁻y in ball x r,g y)=∫⁻z in ball (e x) r,G z:=by
    rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball,
      ←e.measurePreserving.lintegral_comp (hG.indicator measurableSet_ball)]
    apply lintegral_congr
    intro y
    change (ball x r).indicator g y=(ball (e x) r).indicator G (e y)
    by_cases h:y∈ball x r
    · have h':e y∈ball (e x) r:=by rw [←hBall] at h;exact h
      rw [indicator_of_mem h,indicator_of_mem h'];simp [G]
    · have h':e y∉ball (e x) r:=by rw [←hBall] at h;exact h
      simp [h,h']
  have hVol:volume (ball (e x) r)=volume (ball x r):=by
    rw [←e.measurePreserving.map_eq,Measure.map_apply e.continuous.measurable measurableSet_ball,hBall]
  unfold realBallAvg HL.posBallAvg
  rw [←hInt,hVol,Real.volume_ball]

theorem realCenteredHL_allRadii (g:ℝ→ℝ≥0∞) (hg:Measurable g) (x:ℝ) :
    realCenteredHL g x=⨆ r:ℝ,⨆ (_:0<r),realBallAvg g x r := by
  apply le_antisymm
  · unfold realCenteredHL
    apply le_of_forall_lt
    intro c hc
    obtain ⟨r,hr,y,hxy,ha⟩:=HL.posMax_witness hc
    have hy:y=realLineIso x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    rw [←realBallAvg_eq g hg x hr] at ha
    exact ha.trans_le ((le_iSup (fun _ : 0<r=>realBallAvg g x r) hr).trans (le_iSup (fun r:ℝ=>⨆ (_:0<r),realBallAvg g x r) r))
  · refine iSup_le fun r=>iSup_le fun hr=>?_
    exact realCenteredHL_ball_average_le g hg x hr

theorem realBallAvg_lt_iff (g:ℝ→ℝ≥0∞) (x:ℝ) {r:ℝ} (hr:0<r) {c:ℝ≥0∞} :
    c<realBallAvg g x r ↔ c*ENNReal.ofReal (2*r)<∫⁻y in ball x r,g y := by
  unfold realBallAvg
  exact ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top)

/-- Rational radii recover the entire original continuum supremum.
No continuity of the integrand or finite-radius replacement is presumed. -/
theorem realCenteredHL_rat (g:ℝ→ℝ≥0∞) (hg:Measurable g) (x:ℝ) :
    realCenteredHL g x=⨆ q:ℚ,⨆ (_:0<q),realBallAvg g x (q:ℝ) := by
  rw [realCenteredHL_allRadii g hg x]
  apply le_antisymm
  · refine iSup_le fun r=>iSup_le fun hr=>?_
    apply le_of_forall_lt
    intro c hc
    have hcfin:c≠⊤:=ne_top_of_lt hc
    have hvol: c*ENNReal.ofReal (2*r)<∫⁻y in ball x r,g y:=(realBallAvg_lt_iff g x hr).mp hc
    have hC:ContinuousAt (fun s:ℝ=>c*ENNReal.ofReal (2*s)) r :=
      (ENNReal.continuous_const_mul hcfin).continuousAt.comp
        (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id))
    have hev:∀ᶠ s:ℝ in 𝓝 r,c*ENNReal.ofReal (2*s)<∫⁻y in ball x r,g y :=
      hC.eventually (Iio_mem_nhds hvol)
    obtain ⟨δ,hδ,hs⟩:=Metric.eventually_nhds_iff_ball.mp hev
    obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show r<r+δ by linarith)
    have hqr:0<(q:ℝ):=hr.trans hq
    have hqp:0<q:=by exact_mod_cast hqr
    have hd:(q:ℝ)∈ball r δ:=by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]
      linarith
    have H:=hs (q:ℝ) hd
    have H':c*ENNReal.ofReal (2*(q:ℝ))<∫⁻y in ball x (q:ℝ),g y:=
      H.trans_le (lintegral_mono_set (ball_subset_ball hq.le))
    have hqavg: c<realBallAvg g x (q:ℝ):=(realBallAvg_lt_iff g x hqr).mpr H'
    exact hqavg.trans_le ((le_iSup (fun _ : 0<q=>realBallAvg g x (q:ℝ)) hqp).trans (le_iSup (fun q:ℚ=>⨆ (_:0<q),realBallAvg g x (q:ℝ)) q))
  · refine iSup_le fun q=>iSup_le fun hq=>?_
    exact le_iSup_of_le (q:ℝ) (le_iSup (fun _ : 0<(q:ℝ)=>realBallAvg g x (q:ℝ)) (by exact_mod_cast hq))

/-- Joint measurability of the true maximal along horizontal real
slices of any measurable nonnegative function on a product. -/
theorem realCenteredHL_joint_measurable {Y:Type*} [MeasurableSpace Y]
    (g:ℝ×Y→ℝ≥0∞) (hg:Measurable g) :
    Measurable (fun p:ℝ×Y=>realCenteredHL (fun t=>g (t,p.2)) p.1) := by
  have hEq:(fun p:ℝ×Y=>realCenteredHL (fun t=>g (t,p.2)) p.1)=
      fun p=>⨆ q:ℚ,⨆ (_:0<q),realBallAvg (fun t=>g (t,p.2)) p.1 (q:ℝ) := by
    funext p
    exact realCenteredHL_rat _ (hg.comp (measurable_id.prodMk measurable_const)) _
  rw [hEq]
  apply Measurable.iSup
  intro q
  apply Measurable.iSup
  intro hq
  unfold realBallAvg
  apply Measurable.div_const
  have hM:Measurable (fun s:(ℝ×Y)×ℝ=>
      (ball s.1.1 (q:ℝ)).indicator (fun t=>g (t,s.1.2)) s.2) := by
    have hSet:MeasurableSet {s:(ℝ×Y)×ℝ|dist s.2 s.1.1<(q:ℝ)}:=
      measurableSet_lt (measurable_snd.dist (measurable_fst.fst)) measurable_const
    have hG:Measurable (fun s:(ℝ×Y)×ℝ=>g (s.2,s.1.2)):=
      hg.comp (measurable_snd.prodMk measurable_fst.snd)
    exact hG.indicator hSet
  have H:=hM.lintegral_prod_right' (ν:=volume)
  convert H using 1
  funext p
  change (∫⁻ y in ball p.1 (q:ℝ),g (y,p.2))=∫⁻ y,(ball p.1 (q:ℝ)).indicator (fun t=>g (t,p.2)) y
  rw [lintegral_indicator measurableSet_ball]

end
end R604
