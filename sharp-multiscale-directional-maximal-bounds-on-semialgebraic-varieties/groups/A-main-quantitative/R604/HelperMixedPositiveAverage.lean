module
public import R604.HelperMixedSliceBudget
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem mixed_norm_lintegral_subadd {X:Type*}[MeasurableSpace X](μ:Measure X)
    (g h:X→ℂ)(hg:Measurable g)(hh:Measurable h)(A:Set X):
    (∫⁻x in A,ENNReal.ofReal ‖(g+h) x‖∂μ)≤
      (∫⁻x in A,ENNReal.ofReal ‖g x‖∂μ)+(∫⁻x in A,ENNReal.ofReal ‖h x‖∂μ):=by
  rw [←lintegral_add_left hg.norm.ennreal_ofReal]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal ‖g x+h x‖≤ENNReal.ofReal ‖g x‖+ENNReal.ofReal ‖h x‖
  rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

theorem helper_lineSlice_maximal_eq_local (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (hf:Measurable f) (p:ℝ×(Fin n→ℝ))
    (hGood:∀a r:ℝ,Integrable (fun t=>‖f (directionSliceEquiv n u (t,p.2))‖) (volume.restrict (ball a r))) :
    lineMaximal {u} f (directionSliceEquiv n u p) =
      slicedHL (fun q=>ENNReal.ofReal ‖f (directionSliceEquiv n u q)‖) p := by
  let g:ℝ→ℝ:=fun t=>‖f (directionSliceEquiv n u (t,p.2))‖
  have hg:Measurable g := (hf.comp ((directionSliceEquiv n u).measurable.comp
    (measurable_id.prodMk measurable_const))).norm
  unfold lineMaximal slicedHL
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  rw [realCenteredHL_allRadii _ hg.ennreal_ofReal]
  congr 1;funext r
  congr 1;funext hr
  rw [lineSlice_average n hu]
  exact realHardAverage_eq_realBallAvg g (fun _=>norm_nonneg _) p.1 hr (hGood p.1 r)

theorem helper_planeSlice_maximal_eq_local {n d:ℕ} (hd:0<d) (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (f:Ambient n→ℂ) (hf:Measurable f) (p:Ambient d×(planeSubspace P)ᗮ)
    (hGood:∀a r,Integrable (fun t:Ambient d=>‖f (planeSliceEquiv P hP (t,p.2))‖) (volume.restrict (ball a r))) :
    planeMaximal d {P} f (planeSliceEquiv P hP p)=
      HL.unitVolume d*slicedDimHL (fun q=>ENNReal.ofReal ‖f (planeSliceEquiv P hP q)‖) p:=by
  let g:Ambient d→ℝ:=fun t=>‖f (planeSliceEquiv P hP (t,p.2))‖
  unfold planeMaximal slicedDimHL
  simp only [Finset.mem_singleton,iSup_iSup_eq_left,dimCenteredHL_allRadii]
  rw [ENNReal.mul_iSup]
  congr 1;funext r
  rw [ENNReal.mul_iSup]
  congr 1;funext hr
  rw [planeSlice_ball_integral P hP]
  exact dimHardAverage_eq hd g (fun _=>norm_nonneg _) p.1 hr (hGood p.1 r)

theorem helper_lineSlice_maximal_subadd_local (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (g h:Ambient (n+1)→ℂ) (hg:Measurable g) (hh:Measurable h) (p:ℝ×(Fin n→ℝ))
    (hG:∀a r:ℝ,Integrable (fun t=>‖g (directionSliceEquiv n u (t,p.2))‖) (volume.restrict (ball a r)))
    (hH:∀a r:ℝ,Integrable (fun t=>‖h (directionSliceEquiv n u (t,p.2))‖) (volume.restrict (ball a r)))
    (hSum:∀a r:ℝ,Integrable (fun t=>‖(g+h) (directionSliceEquiv n u (t,p.2))‖) (volume.restrict (ball a r))):
    lineMaximal {u} (g+h) (directionSliceEquiv n u p) ≤
      lineMaximal {u} g (directionSliceEquiv n u p)+lineMaximal {u} h (directionSliceEquiv n u p):=by
  let G:=fun t:ℝ=>g (directionSliceEquiv n u (t,p.2))
  let H:=fun t:ℝ=>h (directionSliceEquiv n u (t,p.2))
  have hGM:Measurable G:=hg.comp ((directionSliceEquiv n u).measurable.comp (measurable_id.prodMk measurable_const))
  have hHM:Measurable H:=hh.comp ((directionSliceEquiv n u).measurable.comp (measurable_id.prodMk measurable_const))
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  refine iSup_le fun r=>iSup_le fun hr=>?_
  have hR:0<2*r:=by positivity
  have hE:∀f:Ambient (n+1)→ℂ,(∀a r:ℝ,Integrable (fun t=>‖f (directionSliceEquiv n u (t,p.2))‖) (volume.restrict (ball a r)))→
      ENNReal.ofReal (lineAverage u r f (directionSliceEquiv n u p))=realBallAvg (fun t=>ENNReal.ofReal ‖f (directionSliceEquiv n u (t,p.2))‖) p.1 r:=by
    intro f hf
    rw [lineSlice_average n hu]
    exact realHardAverage_eq_realBallAvg _ (fun _=>norm_nonneg _) p.1 hr (hf p.1 r)
  rw [hE (g+h) hSum]
  have hA:realBallAvg (fun t=>ENNReal.ofReal ‖(g+h) (directionSliceEquiv n u (t,p.2))‖) p.1 r≤
    realBallAvg (fun t=>ENNReal.ofReal ‖g (directionSliceEquiv n u (t,p.2))‖) p.1 r+
    realBallAvg (fun t=>ENNReal.ofReal ‖h (directionSliceEquiv n u (t,p.2))‖) p.1 r:=by
    unfold realBallAvg
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,←add_mul]
    exact mul_le_mul' (mixed_norm_lintegral_subadd volume G H hGM hHM (ball p.1 r)) le_rfl
  exact hA.trans (add_le_add (le_iSup_of_le r (le_iSup_of_le hr ((hE g hG).symm.le)))
    (le_iSup_of_le r (le_iSup_of_le hr ((hE h hH).symm.le))))

end
end R604
