module
public import R604.ActualLineSliceGeometry

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section

theorem real_sq_integrable_ball (g:ℝ→ℝ) (hg:Measurable g) (hn:∀x,0≤g x)
    (hFin:(∫⁻x,ENNReal.ofReal (g x^2) ∂volume)≠⊤) (x r:ℝ) :
    Integrable g (volume.restrict (ball x r)) := by
  have hs:Integrable (fun t=>g t^2) volume := by
    refine ⟨(hg.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g _))] using hFin.lt_top
  have hs':Integrable (fun t=>g t^2) (volume.restrict (ball x r)) :=
    hs.mono_measure Measure.restrict_le_self
  have hc:Integrable (fun _:ℝ=> (1:ℝ)) (volume.restrict (ball x r)) :=
    integrableOn_const (by finiteness) 
  apply (hc.add hs').mono' hg.aestronglyMeasurable
  filter_upwards [] with t
  change ‖g t‖≤1+g t^2
  rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]
  nlinarith [sq_nonneg (g t-1/2)]

theorem realHardAverage_eq_realBallAvg (g:ℝ→ℝ) (hn:∀x,0≤g x)
    (x:ℝ) {r:ℝ} (hr:0<r) (hi:Integrable g (volume.restrict (ball x r))) :
    ENNReal.ofReal ((2*r)⁻¹ * ∫ t in -r..r,g (x-t)) =
      realBallAvg (fun t=>ENNReal.ofReal (g t)) x r := by
  rw [intervalIntegral.integral_comp_sub_left,show x-(-r)=x+r by ring,
    intervalIntegral.integral_of_le (by linarith)]
  have heq:volume.restrict (Ioc (x-r) (x+r))=volume.restrict (ball x r):=by
    rw [Real.ball_eq_Ioo,restrict_Ioo_eq_restrict_Ioc]
  rw [heq,ENNReal.ofReal_mul (by positivity : 0≤(2*r)⁻¹),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  unfold realBallAvg
  rw [div_eq_mul_inv,←ENNReal.ofReal_inv_of_pos (by positivity:0<2*r),mul_comm]

theorem lineSlice_average (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (p:ℝ×(Fin n→ℝ)) (R:ℝ) :
    lineAverage u R f (directionSliceEquiv n u p)=
      (2*R)⁻¹*∫t in -R..R, ‖f (directionSliceEquiv n u (p.1-t,p.2))‖ := by
  unfold lineAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change ‖f (directionSliceEquiv n u p-t • u)‖=‖f (directionSliceEquiv n u (p.1-t,p.2))‖
  rw [directionSliceEquiv_shift n hu]

theorem lineSlice_maximal_le (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f) (p:ℝ×(Fin n→ℝ)) :
    lineMaximal {u} f (directionSliceEquiv n u p) ≤
      slicedHL (fun q=>ENNReal.ofReal ‖f (directionSliceEquiv n u q)‖) p := by
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  refine iSup_le fun r=>iSup_le fun hr=>?_
  rw [lineSlice_average n hu]
  exact realHardAverage_le_HL _ ((hf.comp ((directionSliceEquiv n u).measurable.comp
    (measurable_id.prodMk measurable_const))).norm) (fun _=>norm_nonneg _) p.1 hr

theorem lineSlice_maximal_eq_good (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f) (p:ℝ×(Fin n→ℝ))
    (hGood:(∫⁻x:ℝ,ENNReal.ofReal (‖f (directionSliceEquiv n u (x,p.2))‖^2))≠⊤) :
    lineMaximal {u} f (directionSliceEquiv n u p) =
      slicedHL (fun q=>ENNReal.ofReal ‖f (directionSliceEquiv n u q)‖) p := by
  let g:ℝ→ℝ:=fun t=>‖f (directionSliceEquiv n u (t,p.2))‖
  have hg:Measurable g := (hf.comp ((directionSliceEquiv n u).measurable.comp
    (measurable_id.prodMk measurable_const))).norm
  unfold lineMaximal slicedHL
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  rw [realCenteredHL_allRadii _ hg.ennreal_ofReal]
  congr 1
  funext r
  congr 1
  funext hr
  rw [lineSlice_average n hu]
  exact realHardAverage_eq_realBallAvg g (fun _=>norm_nonneg _) p.1 hr
    (real_sq_integrable_ball g hg (fun _=>norm_nonneg _) hGood p.1 r)

theorem line_unit_strong_two_measurable (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤) :
    AEMeasurable (lineMaximal {u} f) volume ∧
    (∫⁻x,(lineMaximal {u} f x)^2 ∂volume)≤24*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  let e:=directionSliceEquiv n u
  let g:ℝ×(Fin n→ℝ)→ℝ:=fun p=>‖f (e p)‖
  have hg:Measurable g:=(hf.comp e.measurable).norm
  have hp:=directionSliceEquiv_measurePreserving n u
  have hInt:(∫⁻p,ENNReal.ofReal (g p^2) ∂(volume.prod volume))=
      ∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume:=
    hp.lintegral_comp (hf.norm.pow_const 2).ennreal_ofReal
  have hInner:Measurable (fun z:Fin n→ℝ=>∫⁻a:ℝ,ENNReal.ofReal (g (a,z)^2)):=
    (hg.pow_const 2).ennreal_ofReal.lintegral_prod_left'
  have hF:(∫⁻z:Fin n→ℝ,∫⁻a:ℝ,ENNReal.ofReal (g (a,z)^2))≠⊤ := by
    rw [←lintegral_prod_symm' _ (hg.pow_const 2).ennreal_ofReal,hInt]
    exact hFin
  have hAe:∀ᵐz:Fin n→ℝ ∂volume,(∫⁻a:ℝ,ENNReal.ofReal (g (a,z)^2))≠⊤ :=
    (ae_lt_top hInner hF).mono (fun _ h=>h.ne)
  have hAeP:∀ᵐ p:ℝ×(Fin n→ℝ) ∂volume,(∫⁻a:ℝ,ENNReal.ofReal (g (a,p.2)^2))≠⊤ :=
    Measure.quasiMeasurePreserving_snd.ae hAe
  have hEq:(fun p=>lineMaximal {u} f (e p)) =ᵐ[volume]
      slicedHL (fun p=>ENNReal.ofReal (g p)) := by
    filter_upwards [hAeP] with p hP
    exact lineSlice_maximal_eq_good n hu f hf p hP
  have hm:=slicedHL_measurable hg.ennreal_ofReal
  have hMap:=hp.symm e
  constructor
  · have hEq':lineMaximal {u} f =ᵐ[volume] fun x=>slicedHL (fun p=>ENNReal.ofReal (g p)) (e.symm x):=by
      filter_upwards [hMap.quasiMeasurePreserving.ae_eq_comp hEq] with x hx
      simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hx
    exact (hm.comp e.symm.measurable).aemeasurable.congr hEq'.symm
  · rw [←hp.lintegral_comp_emb e.measurableEmbedding]
    have hh:(∫⁻p,(lineMaximal {u} f (e p))^2)=
        ∫⁻p,(slicedHL (fun p=>ENNReal.ofReal (g p)) p)^2:=by
      apply lintegral_congr_ae
      filter_upwards [hEq] with p he
      rw [he]
    rw [hh,←hInt]
    exact slicedHL_strong_two volume g hg (fun _=>norm_nonneg _) (hInt.symm ▸ hFin)

end
end R604
