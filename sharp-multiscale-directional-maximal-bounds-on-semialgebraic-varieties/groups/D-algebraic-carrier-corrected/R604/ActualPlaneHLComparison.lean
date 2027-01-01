module
public import R604.ActualDimHLSliceProduct

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal
noncomputable section

theorem ambient_sub_left_ball_preimage {d:ℕ} (a:Ambient d) (r:ℝ):
    (fun t:Ambient d=>a-t) ⁻¹' ball a r=ball 0 r:=by
  ext t
  simp only [mem_preimage,mem_ball]
  rw [dist_eq_norm,dist_zero_right,show a-t-a= -t by abel,norm_neg]

theorem planeSlice_ball_integral {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (R:ℝ) (f:Ambient n→ℂ) (a:Ambient d) (z:(planeSubspace P)ᗮ):
    planeAverage d P R f (planeSliceEquiv P hP (a,z))=
    (R^d)⁻¹ * ∫t in ball a R, ‖f (planeSliceEquiv P hP (t,z))‖:=by
  rw [planeAverage_slice P hP]
  have H:=(volume:Measure (Ambient d)).measurePreserving_sub_left a
  have h:=H.setIntegral_preimage_emb (measurableEmbedding_subLeft a)
    (fun t=>‖f (planeSliceEquiv P hP (t,z))‖) (ball a R)
  rw [ambient_sub_left_ball_preimage] at h
  rw [h]

theorem dim_sq_integrable_ball {d:ℕ} (g:Ambient d→ℝ) (hg:Measurable g) (hn:∀x,0≤g x)
    (hFin:(∫⁻x,ENNReal.ofReal (g x^2) ∂volume)≠⊤) (x:Ambient d) (r:ℝ):
    Integrable g (volume.restrict (ball x r)):=by
  have hs:Integrable (fun t=>g t^2) volume:=by
    refine ⟨(hg.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g _))] using hFin.lt_top
  have hs':Integrable (fun t=>g t^2) (volume.restrict (ball x r)):=hs.mono_measure Measure.restrict_le_self
  have hc:Integrable (fun _:Ambient d=>(1:ℝ)) (volume.restrict (ball x r)):=integrableOn_const (by finiteness)
  apply (hc.add hs').mono' hg.aestronglyMeasurable
  filter_upwards [] with t
  change ‖g t‖≤1+g t^2
  rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]
  nlinarith [sq_nonneg (g t-1/2)]

theorem dimHardAverage_eq {d:ℕ} (hd:0<d) (g:Ambient d→ℝ) (hn:∀x,0≤g x)
    (a:Ambient d) {r:ℝ} (hr:0<r) (hi:Integrable g (volume.restrict (ball a r))):
    ENNReal.ofReal ((r^d)⁻¹*∫t in ball a r,g t)=
      HL.unitVolume d*HL.posBallAvg (fun t=>ENNReal.ofReal (g t)) a r:=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hR:0<r^d:=pow_pos hr _
  rw [ENNReal.ofReal_mul (by positivity :0≤(r^d)⁻¹),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    HL.posBallAvg,HL.volume_ball_scale a hr,div_eq_mul_inv,ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hR).ne') (Or.inl ENNReal.ofReal_ne_top)]
  have H:ENNReal.ofReal (r^d)≠0:=(ENNReal.ofReal_pos.mpr hR).ne'
  rw [ENNReal.ofReal_inv_of_pos hR]
  calc
    _=HL.unitVolume d*(HL.unitVolume d)⁻¹*(ENNReal.ofReal (r^d))⁻¹*(∫⁻t in ball a r,ENNReal.ofReal (g t)):=by
      rw [ENNReal.mul_inv_cancel (HL.unitVolume_pos d).ne' (HL.unitVolume_ne_top d),one_mul]
    _=_:=by ac_rfl

theorem planeSlice_maximal_le {n d:ℕ} (hd:0<d) (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (f:Ambient n→ℂ) (p:Ambient d×(planeSubspace P)ᗮ):
    planeMaximal d {P} f (planeSliceEquiv P hP p)≤
      HL.unitVolume d*slicedDimHL (fun q=>ENNReal.ofReal ‖f (planeSliceEquiv P hP q)‖) p:=by
  unfold planeMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  refine iSup_le fun r=>iSup_le fun hr=>?_
  rw [planeSlice_ball_integral P hP]
  let g:=fun t:Ambient d=>‖f (planeSliceEquiv P hP (t,p.2))‖
  by_cases hI:Integrable g (volume.restrict (ball p.1 r))
  · rw [dimHardAverage_eq hd g (fun _=>norm_nonneg _) p.1 hr hI]
    exact mul_le_mul' le_rfl (HL.posAvg_le_max hr (by simp))
  · change ENNReal.ofReal ((r^d)⁻¹*∫ t in ball p.1 r,g t)≤_
    rw [integral_undef hI,mul_zero,ENNReal.ofReal_zero]
    exact zero_le

theorem planeSlice_maximal_eq_good {n d:ℕ} (hd:0<d) (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (f:Ambient n→ℂ) (hf:Measurable f) (p:Ambient d×(planeSubspace P)ᗮ)
    (hGood:(∫⁻x:Ambient d,ENNReal.ofReal (‖f (planeSliceEquiv P hP (x,p.2))‖^2))≠⊤):
    planeMaximal d {P} f (planeSliceEquiv P hP p)=
      HL.unitVolume d*slicedDimHL (fun q=>ENNReal.ofReal ‖f (planeSliceEquiv P hP q)‖) p:=by
  let g:Ambient d→ℝ:=fun t=>‖f (planeSliceEquiv P hP (t,p.2))‖
  have hg:Measurable g:=(hf.comp ((planeSliceEquiv P hP).measurable.comp (measurable_id.prodMk measurable_const))).norm
  unfold planeMaximal slicedDimHL
  simp only [Finset.mem_singleton,iSup_iSup_eq_left,dimCenteredHL_allRadii]
  rw [ENNReal.mul_iSup]
  congr 1
  funext r
  rw [ENNReal.mul_iSup]
  congr 1
  funext hr
  rw [planeSlice_ball_integral P hP]
  exact dimHardAverage_eq hd g (fun _=>norm_nonneg _) p.1 hr
    (dim_sq_integrable_ball g hg (fun _=>norm_nonneg _) hGood p.1 r)

end
end R604
